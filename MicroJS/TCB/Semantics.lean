/-!
# MicroJS: Trusted Computing Base (TCB) — Target Language, Heap & Cost Semantics

This file is part of the **Trusted Computing Base (TCB)** of `MicroJS`.
An auditor only needs to verify that:
1. `evalExpr`, `evalStmts`, and `evalCall` faithfully reflect strict-mode
   ECMAScript execution for the tiny JavaScript subset defined here.
2. `Cost` accurately accounts for heap allocations (`allocWords`, `allocBytes`)
   and peak JS call-stack depth (`maxStack`).
3. `Print.lean` faithfully prints this AST as valid strict-mode JavaScript.

All syntax macros, resource checkers, and proof helpers live *outside* `TCB/`
and do not need to be audited.
-/

namespace MicroJS

/-- Runtime values in MicroJS.
    - `null`  ↔ JS `null`
    - `bool`  ↔ JS `boolean` (`true` / `false`)
    - `int`   ↔ JS `BigInt` (`0n`, `1n`, `-5n`, ...) — exact arbitrary-precision integers
    - `u32`   ↔ JS `Number` masked with `>>> 0` — unboxed unsigned 32-bit integer (0 heap alloc)
    - `f64`   ↔ JS `Number` — IEEE-754 `binary64` floating-point number (0 heap alloc)
    - `str`   ↔ JS `string` — ordered sequence of UTF-16 code units (ECMA-262 §6.1.4)
    - `arr`   ↔ JS `Array` (`[v0, v1, ...]`) — immutable structs, tuples, tagged ADTs
    - `buf`   ↔ handle to a fixed-size `Uint8Array`, `Uint32Array`, or `Float64Array` in `Heap`
-/
inductive Val where
  | null
  | bool (b : Bool)
  | int (n : Int)
  | u32 (n : UInt32)
  | f64 (f : Float)
  | str (units : List UInt16)
  | arr (elems : List Val)
  | buf (id : Nat)
  deriving BEq, Repr, Inhabited

/-- Encode a Unicode scalar value (`Char`) into 1 or 2 UTF-16 code units. -/
def charToUtf16 (c : Char) : List UInt16 :=
  let cp := c.toNat
  if cp < 0x10000 then
    [UInt16.ofNat cp]
  else
    let u := cp - 0x10000
    [UInt16.ofNat (0xD800 + (u >>> 10)), UInt16.ofNat (0xDC00 + (u &&& 0x3FF))]

/-- Encode a Lean `String` into its exact sequence of UTF-16 code units (ECMA-262 §6.1.4). -/
def strToUtf16 (s : String) : List UInt16 :=
  s.toList.flatMap charToUtf16

/-- Lexicographic `<` on UTF-16 code-unit sequences (matches JS `a < b` on strings). -/
def utf16Lt : List UInt16 → List UInt16 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a < b then true
    else if b < a then false
    else utf16Lt as bs

/-- Lexicographic `<=` on UTF-16 code-unit sequences (matches JS `a <= b` on strings). -/
def utf16Le (a b : List UInt16) : Bool :=
  !(utf16Lt b a)

/-- Fixed-size typed buffers stored on the heap (`Uint8Array`, `Uint32Array`, or `Float64Array`). -/
inductive Buf where
  | u8 (data : List UInt8)
  | u32 (data : List UInt32)
  | f64 (data : List Float)
  deriving BEq, Repr

/-- Heap of allocated fixed-size typed buffers, indexed by buffer ID. -/
abbrev Heap := List Buf

def Heap.alloc (h : Heap) (b : Buf) : Nat × Heap :=
  (h.length, h ++ [b])

def Heap.bufLen (h : Heap) (id : Nat) : Option UInt32 :=
  match h[id]? with
  | some (.u8 data) => some (UInt32.ofNat data.length)
  | some (.u32 data) => some (UInt32.ofNat data.length)
  | some (.f64 data) => some (UInt32.ofNat data.length)
  | none => none

def Heap.get (h : Heap) (id idx : Nat) : Option Val :=
  match h[id]? with
  | some (.u8 data) => (data[idx]?).map (fun b => .u32 b.toUInt32)
  | some (.u32 data) => (data[idx]?).map .u32
  | some (.f64 data) => (data[idx]?).map .f64
  | none => none

def Heap.set (h : Heap) (id idx : Nat) (v : Val) : Option Heap :=
  match h[id]?, v with
  | some (.u8 data), .u32 n =>
    if idx < data.length then
      some (List.set h id (.u8 (data.set idx n.toUInt8)))
    else none
  | some (.u32 data), .u32 n =>
    if idx < data.length then
      some (List.set h id (.u32 (data.set idx n)))
    else none
  | some (.f64 data), .f64 f =>
    if idx < data.length then
      some (List.set h id (.f64 (data.set idx f)))
    else none
  | _, _ => none

/-- Resource accounting for bounded-memory and bounded-stack verification.
    - `allocWords`: JS arrays (1 header + elems), BigInt results, and strings
    - `allocBytes`: TypedArray bytes allocated via `bufAllocU8` / `bufAllocU32` / `bufAllocF64`
    - `maxStack`:   Peak call-stack depth (`while` loops add 0; each call adds 1)
-/
structure Cost where
  allocWords : Nat := 0
  allocBytes : Nat := 0
  maxStack   : Nat := 0
  deriving BEq, DecidableEq, Repr, Inhabited

def Cost.zero : Cost := {}

def Cost.seq (c1 c2 : Cost) : Cost :=
  { allocWords := c1.allocWords + c2.allocWords
    allocBytes := c1.allocBytes + c2.allocBytes
    maxStack   := max c1.maxStack c2.maxStack }

def Cost.addCall (c : Cost) : Cost :=
  { c with maxStack := c.maxStack + 1 }

/-- Binary operators. Strictly typed at runtime (no implicit JS coercions). -/
inductive BinOp where
  -- Arbitrary-precision BigInt ops
  | add        -- BigInt + BigInt
  | sub        -- BigInt - BigInt
  | mul        -- BigInt * BigInt
  | div        -- BigInt / BigInt (truncating toward zero; error on 0n)
  | mod        -- BigInt % BigInt (remainder matching truncating div; error on 0n)
  | lt         -- BigInt < BigInt
  | le         -- BigInt <= BigInt
  -- Unboxed 32-bit unsigned integer ops (0 heap allocation)
  | u32Add     -- ((a + b) >>> 0)
  | u32Sub     -- ((a - b) >>> 0)
  | u32Mul     -- (Math.imul(a, b) >>> 0)
  | u32Div     -- ((a / b) >>> 0)  (error on 0)
  | u32Mod     -- ((a % b) >>> 0)  (error on 0)
  | u32And     -- ((a & b) >>> 0)
  | u32Or      -- ((a | b) >>> 0)
  | u32Xor     -- ((a ^ b) >>> 0)
  | u32Lt      -- (a < b)
  | u32Le      -- (a <= b)
  -- IEEE-754 binary64 floating-point ops (0 heap allocation)
  | f64Add     -- (a + b)
  | f64Sub     -- (a - b)
  | f64Mul     -- (a * b)
  | f64Div     -- (a / b)  (IEEE-754: 1/0 = Infinity, 0/0 = NaN)
  | f64Lt      -- (a < b)
  | f64Le      -- (a <= b)
  -- Primitive equality & UTF-16 string ops
  | eq         -- Primitive === Primitive (disallowed on arrays, buffers, u32/f64 mix)
  | strConcat  -- String + String
  | strLt      -- String < String (UTF-16 code-unit lexicographic order, 0 alloc)
  | strLe      -- String <= String (UTF-16 code-unit lexicographic order, 0 alloc)
  deriving BEq, DecidableEq, Repr

/-- Unary operators. -/
inductive UnOp where
  | neg      -- -BigInt
  | not      -- !Boolean
  | arrLen   -- BigInt(Array.length)
  | strLen      -- (String.length >>> 0) -> u32 (UTF-16 code units, 0 alloc)
  | strFromCode -- String.fromCharCode(u & 65535) -> 1-unit UTF-16 string
  | f64Neg   -- -Number (IEEE-754 sign flip, including -0.0)
  | f64Sqrt  -- Math.sqrt(Number) (IEEE-754 exact sqrt)
  | u32ToF64 -- Exact embedding of UInt32 into IEEE-754 binary64 (JS identity)
  deriving BEq, DecidableEq, Repr

/-- Expressions in MicroJS. -/
inductive Expr where
  | lit (v : Val)
  | var (name : String)
  | array (elems : List Expr)
  | field (arr : Expr) (idx : Nat)          -- arr[idx] with literal non-negative index
  | unOp (op : UnOp) (e : Expr)
  | binOp (op : BinOp) (lhs rhs : Expr)
  | and (lhs rhs : Expr)                    -- short-circuiting &&
  | or (lhs rhs : Expr)                     -- short-circuiting ||
  | ite (cond thn els : Expr)               -- (cond ? thn : els)
  | call (fn : String) (args : List Expr)   -- top-level function call
  | bufAllocU8 (len : Expr)                 -- new Uint8Array(len)
  | bufAllocU32 (len : Expr)                -- new Uint32Array(len)
  | bufAllocF64 (len : Expr)                -- new Float64Array(len)
  | bufGet (buf idx : Expr)                 -- (buf[idx])  -> u32 or f64 (0 alloc)
  | bufLen (buf : Expr)                     -- (buf.length >>> 0) -> u32 (0 alloc)
  | strGet (str idx : Expr)                 -- (str.charCodeAt(idx) >>> 0) -> u32 (0 alloc)
  | strSlice (str lo hi : Expr)             -- str.slice(lo, hi) -> str
  deriving BEq, Repr

/-- Statements in MicroJS. -/
inductive Stmt where
  | constDecl (name : String) (rhs : Expr)              -- const x = rhs;
  | letDecl (name : String) (rhs : Expr)                -- let x = rhs;
  | assign (name : String) (rhs : Expr)                 -- x = rhs;
  | bufSet (buf idx val : Expr)                         -- buf[idx] = val; (0 alloc)
  | ifStmt (cond : Expr) (thn els : List Stmt)          -- if (c) { ... } else { ... }
  | whileStmt (cond : Expr) (body : List Stmt)          -- while (c) { ... }
  | ret (e : Expr)                                      -- return e;
  deriving BEq, Repr

/-- A top-level exported JavaScript function. -/
structure FnDef where
  name : String
  params : List String
  body : List Stmt
  deriving BEq, Repr

/-- A MicroJS ES module is a list of top-level functions. -/
abbrev Program := List FnDef

/-! ### Environments & Evaluation Results -/

abbrev Env := List (String × Val)

def Env.get : Env → String → Option Val
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else Env.get rest x

def Env.set : Env → String → Val → Option Env
  | [], _, _ => none
  | (k, v) :: rest, x, newV =>
    if k == x then some ((k, newV) :: rest)
    else (Env.set rest x newV).map ((k, v) :: ·)

def Env.exitBlock (outerLen : Nat) (inner : Env) : Env :=
  inner.drop (inner.length - outerLen)

inductive EvalResult (α : Type) where
  | ok (a : α)
  | outOfFuel
  | err (msg : String)
  deriving BEq, Repr

inductive StmtOutcome where
  | cont (env : Env)
  | ret (val : Val)
  deriving BEq, Repr

/-! ### Pure Primitive Operations & Allocation Charges -/

/-- Approximate 64-bit heap words for a `BigInt` value (≥ 1 word). -/
def bigintWords (n : Int) : Nat :=
  (n.natAbs.log2 / 64) + 1

/-- `===` in JavaScript is value equality on primitives, and reference equality
    on arrays and typed buffers. We forbid `===` on arrays, buffers, and mixed
    `u32`/`f64` operands so `evalBinOp` never disagrees with JS engines. -/
def evalPrimEq : Val → Val → EvalResult Val
  | .arr _, _ | _, .arr _ => .err "=== on non-primitive array"
  | .buf _, _ | _, .buf _ => .err "=== on non-primitive buffer"
  | .u32 _, .f64 _ | .f64 _, .u32 _ => .err "=== across u32 and f64"
  | .null, .null => .ok (.bool true)
  | .bool a, .bool b => .ok (.bool (a == b))
  | .int a, .int b => .ok (.bool (a == b))
  | .u32 a, .u32 b => .ok (.bool (a == b))
  | .f64 a, .f64 b => .ok (.bool (a == b))
  | .str a, .str b => .ok (.bool (a == b))
  | _, _ => .ok (.bool false)

def evalUnOp (op : UnOp) (v : Val) : EvalResult (Val × Cost) :=
  match op, v with
  | .neg, .int n => .ok (.int (-n), { allocWords := bigintWords (-n) })
  | .not, .bool b => .ok (.bool (!b), Cost.zero)
  | .arrLen, .arr xs =>
    let n := Int.ofNat xs.length
    .ok (.int n, { allocWords := bigintWords n })
  | .strLen, .str us => .ok (.u32 (UInt32.ofNat us.length), Cost.zero)
  | .strFromCode, .u32 n => .ok (.str [UInt16.ofNat n.toNat], { allocWords := 2 })
  | .f64Neg, .f64 a => .ok (.f64 (-a), Cost.zero)
  | .f64Sqrt, .f64 a => .ok (.f64 a.sqrt, Cost.zero)
  | .u32ToF64, .u32 n => .ok (.f64 n.toFloat, Cost.zero)
  | _, _ => .err "type error in unary operator"

def evalBinOp (op : BinOp) (l r : Val) : EvalResult (Val × Cost) :=
  match op, l, r with
  -- BigInt arithmetic (charges BigInt heap words)
  | .add, .int a, .int b => .ok (.int (a + b), { allocWords := bigintWords (a + b) })
  | .sub, .int a, .int b => .ok (.int (a - b), { allocWords := bigintWords (a - b) })
  | .mul, .int a, .int b => .ok (.int (a * b), { allocWords := bigintWords (a * b) })
  | .div, .int a, .int b =>
    if b == 0 then .err "division by zero"
    else
      let q := Int.tdiv a b
      .ok (.int q, { allocWords := bigintWords q })
  | .mod, .int a, .int b =>
    if b == 0 then .err "modulo by zero"
    else
      let m := Int.tmod a b
      .ok (.int m, { allocWords := bigintWords m })
  | .lt, .int a, .int b => .ok (.bool (decide (a < b)), Cost.zero)
  | .le, .int a, .int b => .ok (.bool (decide (a ≤ b)), Cost.zero)
  -- Unboxed UInt32 arithmetic (0 heap allocation)
  | .u32Add, .u32 a, .u32 b => .ok (.u32 (a + b), Cost.zero)
  | .u32Sub, .u32 a, .u32 b => .ok (.u32 (a - b), Cost.zero)
  | .u32Mul, .u32 a, .u32 b => .ok (.u32 (a * b), Cost.zero)
  | .u32Div, .u32 a, .u32 b =>
    if b == 0 then .err "u32 division by zero"
    else .ok (.u32 (a / b), Cost.zero)
  | .u32Mod, .u32 a, .u32 b =>
    if b == 0 then .err "u32 modulo by zero"
    else .ok (.u32 (a % b), Cost.zero)
  | .u32And, .u32 a, .u32 b => .ok (.u32 (a &&& b), Cost.zero)
  | .u32Or, .u32 a, .u32 b => .ok (.u32 (a ||| b), Cost.zero)
  | .u32Xor, .u32 a, .u32 b => .ok (.u32 (a ^^^ b), Cost.zero)
  | .u32Lt, .u32 a, .u32 b => .ok (.bool (decide (a < b)), Cost.zero)
  | .u32Le, .u32 a, .u32 b => .ok (.bool (decide (a ≤ b)), Cost.zero)
  -- IEEE-754 binary64 arithmetic (0 heap allocation)
  | .f64Add, .f64 a, .f64 b => .ok (.f64 (a + b), Cost.zero)
  | .f64Sub, .f64 a, .f64 b => .ok (.f64 (a - b), Cost.zero)
  | .f64Mul, .f64 a, .f64 b => .ok (.f64 (a * b), Cost.zero)
  | .f64Div, .f64 a, .f64 b => .ok (.f64 (a / b), Cost.zero)
  | .f64Lt,  .f64 a, .f64 b => .ok (.bool (decide (a < b)), Cost.zero)
  | .f64Le,  .f64 a, .f64 b => .ok (.bool (decide (a ≤ b)), Cost.zero)
  -- Primitive equality & string concatenation
  | .eq, a, b =>
    match evalPrimEq a b with
    | .ok v => .ok (v, Cost.zero)
    | .outOfFuel => .outOfFuel
    | .err m => .err m
  | .strConcat, .str a, .str b =>
    let s := a ++ b
    .ok (.str s, { allocWords := 1 + s.length })
  | .strLt, .str a, .str b => .ok (.bool (utf16Lt a b), Cost.zero)
  | .strLe, .str a, .str b => .ok (.bool (utf16Le a b), Cost.zero)
  | _, _, _ => .err "type error in binary operator"

def Program.findFn (prog : Program) (name : String) : Option FnDef :=
  prog.find? (fun f => f.name == name)

/-! ### Evaluation Monad (`EvalM`) — Threads `Heap`, `Cost`, Fuel & Errors -/

/-- Evaluation monad: threads mutable `Heap`, accumulates `Cost` via `Cost.seq`,
    and propagates `outOfFuel` / runtime errors. -/
abbrev EvalM (α : Type) := Heap → EvalResult (α × Heap × Cost)

@[inline] def EvalM.pure {α : Type} (a : α) : EvalM α :=
  fun h => .ok (a, h, Cost.zero)

@[inline] def EvalM.bind {α β : Type} (m : EvalM α) (f : α → EvalM β) : EvalM β :=
  fun h => match m h with
  | .ok (a, h1, c1) =>
    match f a h1 with
    | .ok (b, h2, c2) => .ok (b, h2, Cost.seq c1 c2)
    | .outOfFuel => .outOfFuel
    | .err msg => .err msg
  | .outOfFuel => .outOfFuel
  | .err msg => .err msg

instance : Monad EvalM where
  pure := EvalM.pure
  bind := EvalM.bind

@[simp] theorem evalM_pure {α : Type} (a : α) (h : Heap) :
    (Pure.pure a : EvalM α) h = .ok (a, h, Cost.zero) := rfl

@[simp] theorem evalM_bind {α β : Type} (m : EvalM α) (f : α → EvalM β) (h : Heap) :
    (Bind.bind m f) h =
      match m h with
      | .ok (a, h1, c1) =>
        match f a h1 with
        | .ok (b, h2, c2) => .ok (b, h2, Cost.seq c1 c2)
        | .outOfFuel => .outOfFuel
        | .err msg => .err msg
      | .outOfFuel => .outOfFuel
      | .err msg => .err msg := rfl

@[inline, simp] def EvalM.err {α : Type} (msg : String) : EvalM α := fun _ => .err msg
@[inline, simp] def EvalM.outOfFuel {α : Type} : EvalM α := fun _ => .outOfFuel
@[inline, simp] def EvalM.getHeap : EvalM Heap := fun h => .ok (h, h, Cost.zero)
@[inline, simp] def EvalM.setHeap (h : Heap) : EvalM Unit := fun _ => .ok ((), h, Cost.zero)

@[inline, simp] def EvalM.chargeWords {α : Type} (w : Nat) (a : α) : EvalM α :=
  fun h => .ok (a, h, { allocWords := w })

@[inline, simp] def EvalM.allocBuf (b : Buf) (bytes : Nat) : EvalM Val :=
  fun h => let (id, h') := Heap.alloc h b; .ok (.buf id, h', { allocBytes := bytes })

@[inline, simp] def EvalM.withCallCost {α : Type} (m : EvalM α) : EvalM α :=
  fun h => match m h with
  | .ok (a, h1, c1) => .ok (a, h1, Cost.addCall c1)
  | .outOfFuel => .outOfFuel
  | .err msg => .err msg

@[inline, simp] def EvalM.liftOp {α : Type} (r : EvalResult (α × Cost)) : EvalM α :=
  fun h => match r with
  | .ok (a, c) => .ok (a, h, c)
  | .outOfFuel => .outOfFuel
  | .err msg => .err msg

/-! ### Fueled Big-Step Operational Semantics with Heap & Cost -/

mutual

def evalExpr (prog : Program) (fuel : Nat) (env : Env) (e : Expr) : EvalM Val :=
  match e with
  | .lit v => pure v
  | .var x =>
    match Env.get env x with
    | some v => pure v
    | none => EvalM.err s!"unbound variable: {x}"
  | .array es => do
    let vs ← evalExprList prog fuel env es
    EvalM.chargeWords (1 + vs.length) (.arr vs)
  | .field e idx => do
    match ← evalExpr prog fuel env e with
    | .arr vs =>
      match vs[idx]? with
      | some v => pure v
      | none => EvalM.err "array index out of bounds"
    | _ => EvalM.err "field access on non-array"
  | .unOp op e => do
    let v ← evalExpr prog fuel env e
    EvalM.liftOp (evalUnOp op v)
  | .binOp op l r => do
    let lv ← evalExpr prog fuel env l
    let rv ← evalExpr prog fuel env r
    EvalM.liftOp (evalBinOp op lv rv)
  | .and l r => do
    match ← evalExpr prog fuel env l with
    | .bool false => pure (.bool false)
    | .bool true =>
      match ← evalExpr prog fuel env r with
      | .bool b => pure (.bool b)
      | _ => EvalM.err "type error in &&"
    | _ => EvalM.err "type error in &&"
  | .or l r => do
    match ← evalExpr prog fuel env l with
    | .bool true => pure (.bool true)
    | .bool false =>
      match ← evalExpr prog fuel env r with
      | .bool b => pure (.bool b)
      | _ => EvalM.err "type error in ||"
    | _ => EvalM.err "type error in ||"
  | .ite c t e => do
    match ← evalExpr prog fuel env c with
    | .bool true => evalExpr prog fuel env t
    | .bool false => evalExpr prog fuel env e
    | _ => EvalM.err "non-boolean ternary condition"
  | .call fn args =>
    match fuel with
    | 0 => EvalM.outOfFuel
    | fuel' + 1 => do
      let argVals ← evalExprList prog fuel' env args
      EvalM.withCallCost (evalCall prog fuel' fn argVals)
  | .bufAllocU8 lenE => do
    match ← evalExpr prog fuel env lenE with
    | .u32 n => EvalM.allocBuf (.u8 (List.replicate n.toNat 0)) n.toNat
    | _ => EvalM.err "bufAllocU8 requires u32 length"
  | .bufAllocU32 lenE => do
    match ← evalExpr prog fuel env lenE with
    | .u32 n => EvalM.allocBuf (.u32 (List.replicate n.toNat 0)) (4 * n.toNat)
    | _ => EvalM.err "bufAllocU32 requires u32 length"
  | .bufAllocF64 lenE => do
    match ← evalExpr prog fuel env lenE with
    | .u32 n => EvalM.allocBuf (.f64 (List.replicate n.toNat 0.0)) (8 * n.toNat)
    | _ => EvalM.err "bufAllocF64 requires u32 length"
  | .bufGet bufE idxE => do
    match ← evalExpr prog fuel env bufE with
    | .buf id =>
      match ← evalExpr prog fuel env idxE with
      | .u32 idx =>
        let h ← EvalM.getHeap
        match Heap.get h id idx.toNat with
        | some v => pure v
        | none => EvalM.err "buffer read out of bounds"
      | _ => EvalM.err "bufGet requires u32 index"
    | _ => EvalM.err "bufGet requires buffer handle"
  | .bufLen bufE => do
    match ← evalExpr prog fuel env bufE with
    | .buf id =>
      let h ← EvalM.getHeap
      match Heap.bufLen h id with
      | some n => pure (.u32 n)
      | none => EvalM.err "invalid buffer handle"
    | _ => EvalM.err "bufLen requires buffer handle"
  | .strGet strE idxE => do
    match ← evalExpr prog fuel env strE with
    | .str us =>
      match ← evalExpr prog fuel env idxE with
      | .u32 idx =>
        match us[idx.toNat]? with
        | some u => pure (.u32 u.toUInt32)
        | none => EvalM.err "string index out of bounds"
      | _ => EvalM.err "strGet requires u32 index"
    | _ => EvalM.err "strGet requires string"
  | .strSlice strE loE hiE => do
    match ← evalExpr prog fuel env strE with
    | .str us =>
      match ← evalExpr prog fuel env loE with
      | .u32 lo =>
        match ← evalExpr prog fuel env hiE with
        | .u32 hi =>
          let sub := (us.drop lo.toNat).take (hi.toNat - lo.toNat)
          EvalM.chargeWords (1 + sub.length) (.str sub)
        | _ => EvalM.err "strSlice requires u32 end index"
      | _ => EvalM.err "strSlice requires u32 start index"
    | _ => EvalM.err "strSlice requires string"
termination_by (fuel, 0, sizeOf e)

def evalExprList (prog : Program) (fuel : Nat) (env : Env) (es : List Expr) : EvalM (List Val) :=
  match es with
  | [] => pure []
  | e :: rest => do
    let v ← evalExpr prog fuel env e
    let vs ← evalExprList prog fuel env rest
    pure (v :: vs)
termination_by (fuel, 0, sizeOf es)

def evalStmts (prog : Program) (fuel : Nat) (env : Env) (ss : List Stmt) : EvalM StmtOutcome :=
  match ss with
  | [] => pure (.cont env)
  | s :: rest => do
    match ← evalStmt prog fuel env s with
    | .cont env' => evalStmts prog fuel env' rest
    | .ret v => pure (.ret v)
termination_by (fuel, 0, sizeOf ss)

def evalStmt (prog : Program) (fuel : Nat) (env : Env) (s : Stmt) : EvalM StmtOutcome :=
  match s with
  | .constDecl x e | .letDecl x e => do
    let v ← evalExpr prog fuel env e
    pure (.cont ((x, v) :: env))
  | .assign x e => do
    let v ← evalExpr prog fuel env e
    match Env.set env x v with
    | some env' => pure (.cont env')
    | none => EvalM.err s!"assignment to undeclared variable: {x}"
  | .bufSet bufE idxE valE => do
    match ← evalExpr prog fuel env bufE with
    | .buf id =>
      match ← evalExpr prog fuel env idxE with
      | .u32 idx =>
        let v ← evalExpr prog fuel env valE
        let h ← EvalM.getHeap
        match Heap.set h id idx.toNat v with
        | some h' =>
          EvalM.setHeap h'
          pure (.cont env)
        | none => EvalM.err "buffer write out of bounds or type mismatch"
      | _ => EvalM.err "bufSet requires u32 index"
    | _ => EvalM.err "bufSet requires buffer handle"
  | .ret e => do
    let v ← evalExpr prog fuel env e
    pure (.ret v)
  | .ifStmt c thn els => do
    match ← evalExpr prog fuel env c with
    | .bool true =>
      match ← evalStmts prog fuel env thn with
      | .cont env' => pure (.cont (Env.exitBlock env.length env'))
      | .ret v => pure (.ret v)
    | .bool false =>
      match ← evalStmts prog fuel env els with
      | .cont env' => pure (.cont (Env.exitBlock env.length env'))
      | .ret v => pure (.ret v)
    | _ => EvalM.err "non-boolean if condition"
  | .whileStmt c body =>
    match fuel with
    | 0 => EvalM.outOfFuel
    | fuel' + 1 => do
      match ← evalExpr prog fuel' env c with
      | .bool false => pure (.cont env)
      | .bool true =>
        match ← evalStmts prog fuel' env body with
        | .cont env' => evalStmt prog fuel' (Env.exitBlock env.length env') (.whileStmt c body)
        | .ret v => pure (.ret v)
      | _ => EvalM.err "non-boolean while condition"
termination_by (fuel, 0, sizeOf s)

def evalCall (prog : Program) (fuel : Nat) (fn : String) (args : List Val) : EvalM Val :=
  match prog.findFn fn with
  | none => EvalM.err s!"unknown function: {fn}"
  | some f =>
    if f.params.length != args.length then
      EvalM.err s!"arity mismatch calling {fn}"
    else do
      let initEnv : Env := (f.params.zip args).reverse
      match ← evalStmts prog fuel initEnv f.body with
      | .ret v => pure v
      | .cont _ => pure .null
termination_by (fuel, 1, 0)

end

/-! ### Top-Level Semantic Specifications (Levels 0, 1, and 2) -/

/-- Full heap- & resource-aware specification (Levels 1 & 2):
    Calling `fn` on `(heap, args)` terminates with `(out, heap')` and resource usage `cost`. -/
def EvalFnCost (prog : Program) (fn : String) (heap : Heap) (args : List Val)
    (out : Val) (heap' : Heap) (cost : Cost) : Prop :=
  ∃ fuel, evalCall prog fuel fn args heap = .ok (out, heap', cost)

/-- Pure functional specification (Level 0 — completely opt-out of resource/heap tracking). -/
def EvalFn (prog : Program) (fn : String) (args : List Val) (out : Val) : Prop :=
  ∃ cost, EvalFnCost prog fn [] args out [] cost

end MicroJS
