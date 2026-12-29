import MicroJS.TCB.Semantics

/-!
# MicroJS Pretty-Printer (TCB)

This file is part of the **Trusted Computing Base (TCB)**.
It performs a direct, fully-parenthesized 1-to-1 formatting of a `MicroJS.Program`
into strict-mode ES module JavaScript text. Full parenthesization eliminates
all operator-precedence and automatic-semicolon-insertion ambiguities.
-/

namespace MicroJS

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def printUtf16Unit (u : UInt16) : String :=
  let n := u.toNat
  if n == 0x5C then "\\\\"
  else if n == 0x22 then "\\\""
  else if n == 0x0A then "\\n"
  else if n == 0x0D then "\\r"
  else if n == 0x09 then "\\t"
  else if 0x20 ≤ n && n ≤ 0x7E then String.singleton (Char.ofNat n)
  else
    let d3 := hexDigit ((n >>> 12) &&& 0xF)
    let d2 := hexDigit ((n >>> 8) &&& 0xF)
    let d1 := hexDigit ((n >>> 4) &&& 0xF)
    let d0 := hexDigit (n &&& 0xF)
    String.ofList ['\\', 'u', d3, d2, d1, d0]

def printUtf16String (units : List UInt16) : String :=
  String.join (units.map printUtf16Unit)

private def stripTrailingZeros : Nat → UInt64 → Int → UInt64 × Int
  | 0, m, e => (m, e)
  | fuel + 1, m, e =>
    if (m &&& 1) == 0 then stripTrailingZeros fuel (m >>> 1) (e + 1)
    else (m, e)

private def fmtPow2 (e : Int) : String :=
  if e < 0 then s!"(2 ** ({e}))" else s!"(2 ** {e})"

/-- Bit-exact, zero-allocation JS expression for any IEEE-754 `binary64` value.
    Decomposes every finite non-zero float into its exact dyadic `±(m * 2^e)`
    form with `m < 2^53` (avoiding `Float.toString` which truncates to 6 digits). -/
def printFloat (f : Float) : String :=
  let bits : UInt64 := f.toBits
  let sign : UInt64 := bits >>> 63
  let exp  : UInt64 := (bits >>> 52) &&& 0x7ff
  let mant : UInt64 := bits &&& 0x000fffffffffffff
  if exp == 0x7ff then
    if mant != 0 then "NaN"
    else if sign == 1 then "(-Infinity)"
    else "Infinity"
  else if exp == 0 && mant == 0 then
    if sign == 1 then "(-0)" else "0"
  else
    let (m0, e0) : UInt64 × Int :=
      if exp == 0 then (mant, -1074)
      else (((1 : UInt64) <<< 52) ||| mant, Int.ofNat exp.toNat - 1075)
    let (m, e) := stripTrailingZeros 53 m0 e0
    let mag : String :=
      if e == 0 then s!"{m.toNat}"
      else if -1022 ≤ e && e ≤ 1023 then s!"({m.toNat} * {fmtPow2 e})"
      else if e < -1022 then s!"(({m.toNat} * {fmtPow2 (e + 1022)}) * {fmtPow2 (-1022)})"
      else s!"(({m.toNat} * {fmtPow2 (e - 1023)}) * {fmtPow2 1023})"
    if sign == 1 then s!"(-({mag}))" else mag

def printVal : Val → String
  | .null => "null"
  | .bool true => "true"
  | .bool false => "false"
  | .int n =>
    if n < 0 then s!"(-{(-n)}n)" else s!"{n}n"
  | .u32 n => s!"{n.toNat}"
  | .f64 f => printFloat f
  | .str us => s!"\"{printUtf16String us}\""
  | .arr elems =>
    let inner := String.intercalate ", " (elems.map printVal)
    s!"[{inner}]"
  | .buf _ => "null"  -- buffer handles are created at runtime via bufAlloc

def printBinOpExpr (op : BinOp) (l r : String) : String :=
  match op with
  | .add => s!"(({l}) + ({r}))"
  | .sub => s!"(({l}) - ({r}))"
  | .mul => s!"(({l}) * ({r}))"
  | .div => s!"(({l}) / ({r}))"
  | .mod => s!"(({l}) % ({r}))"
  | .lt => s!"(({l}) < ({r}))"
  | .le => s!"(({l}) <= ({r}))"
  | .u32Add => s!"((({l}) + ({r})) >>> 0)"
  | .u32Sub => s!"((({l}) - ({r})) >>> 0)"
  | .u32Mul => s!"(Math.imul(({l}), ({r})) >>> 0)"
  | .u32Div => s!"((({l}) / ({r})) >>> 0)"
  | .u32Mod => s!"((({l}) % ({r})) >>> 0)"
  | .u32And => s!"((({l}) & ({r})) >>> 0)"
  | .u32Or  => s!"((({l}) | ({r})) >>> 0)"
  | .u32Xor => s!"((({l}) ^ ({r})) >>> 0)"
  | .u32Lt  => s!"(({l}) < ({r}))"
  | .u32Le  => s!"(({l}) <= ({r}))"
  | .f64Add => s!"(({l}) + ({r}))"
  | .f64Sub => s!"(({l}) - ({r}))"
  | .f64Mul => s!"(({l}) * ({r}))"
  | .f64Div => s!"(({l}) / ({r}))"
  | .f64Lt  => s!"(({l}) < ({r}))"
  | .f64Le  => s!"(({l}) <= ({r}))"
  | .eq => s!"(({l}) === ({r}))"
  | .strConcat => s!"(({l}) + ({r}))"
  | .strLt => s!"(({l}) < ({r}))"
  | .strLe => s!"(({l}) <= ({r}))"

def printExpr : Expr → String
  | .lit v => printVal v
  | .var x => x
  | .array es =>
    let inner := String.intercalate ", " (es.map printExpr)
    s!"[{inner}]"
  | .field e idx => s!"({printExpr e}[{idx}])"
  | .unOp .neg e => s!"(-({printExpr e}))"
  | .unOp .not e => s!"(!({printExpr e}))"
  | .unOp .arrLen e => s!"BigInt(({printExpr e}).length)"
  | .unOp .strLen e => s!"((({printExpr e}).length) >>> 0)"
  | .unOp .strFromCode e => s!"String.fromCharCode(({printExpr e}) & 65535)"
  | .unOp .f64Neg e => s!"(-({printExpr e}))"
  | .unOp .f64Sqrt e => s!"Math.sqrt({printExpr e})"
  | .unOp .u32ToF64 e => s!"({printExpr e})"
  | .binOp op l r => printBinOpExpr op (printExpr l) (printExpr r)
  | .and l r => s!"(({printExpr l}) && ({printExpr r}))"
  | .or l r => s!"(({printExpr l}) || ({printExpr r}))"
  | .ite c t e => s!"(({printExpr c}) ? ({printExpr t}) : ({printExpr e}))"
  | .call fn args =>
    let inner := String.intercalate ", " (args.map printExpr)
    s!"{fn}({inner})"
  | .bufAllocU8 len => s!"(new Uint8Array({printExpr len}))"
  | .bufAllocU32 len => s!"(new Uint32Array({printExpr len}))"
  | .bufAllocF64 len => s!"(new Float64Array({printExpr len}))"
  | .bufGet buf idx => s!"(({printExpr buf})[{printExpr idx}])"
  | .bufLen buf => s!"((({printExpr buf}).length) >>> 0)"
  | .strGet s i => s!"((({printExpr s}).charCodeAt({printExpr i})) >>> 0)"
  | .strSlice s lo hi => s!"(({printExpr s}).slice({printExpr lo}, {printExpr hi}))"

private def indentStr (n : Nat) : String :=
  String.ofList (List.replicate (n * 2) ' ')

mutual

def printStmt (ind : Nat) : Stmt → String
  | .constDecl x e => s!"{indentStr ind}const {x} = {printExpr e};"
  | .letDecl x e => s!"{indentStr ind}let {x} = {printExpr e};"
  | .assign x e => s!"{indentStr ind}{x} = {printExpr e};"
  | .bufSet buf idx val => s!"{indentStr ind}({printExpr buf})[{printExpr idx}] = {printExpr val};"
  | .ret e => s!"{indentStr ind}return {printExpr e};"
  | .ifStmt c thn els =>
    let thnStr := printStmts (ind + 1) thn
    let elsStr := printStmts (ind + 1) els
    s!"{indentStr ind}if ({printExpr c}) \{\n{thnStr}\n{indentStr ind}} else \{\n{elsStr}\n{indentStr ind}}"
  | .whileStmt c body =>
    let bodyStr := printStmts (ind + 1) body
    s!"{indentStr ind}while ({printExpr c}) \{\n{bodyStr}\n{indentStr ind}}"

def printStmts (ind : Nat) : List Stmt → String
  | [] => ""
  | [s] => printStmt ind s
  | s :: rest => s!"{printStmt ind s}\n{printStmts ind rest}"

end

def printFn (f : FnDef) : String :=
  let params := String.intercalate ", " f.params
  let body := printStmts 1 f.body
  s!"export function {f.name}({params}) \{\n{body}\n}"

/-- Print a full MicroJS program as a strict-mode ES module. -/
def printProgram (prog : Program) : String :=
  let header := "'use strict';\n// Generated by MicroJS (verified against MicroJS semantics)\n\n"
  header ++ String.intercalate "\n\n" (prog.map printFn) ++ "\n"

/-! ### Strict-Mode Static Well-Formedness Check (TCB)

Catches static strict-mode JS errors that the dynamic semantics would otherwise
accept: invalid/reserved identifiers, duplicate function/parameter/block bindings,
and assignments to `const`-bound variables.
-/

def jsReservedWords : List String :=
  [ "await", "break", "case", "catch", "class", "const", "continue", "debugger",
    "default", "delete", "do", "else", "enum", "export", "extends", "false",
    "finally", "for", "function", "if", "implements", "import", "in", "instanceof",
    "interface", "let", "new", "null", "package", "private", "protected", "public",
    "return", "static", "super", "switch", "this", "throw", "true", "try",
    "typeof", "var", "void", "while", "with", "yield", "arguments", "eval" ]

def isJsIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_' || c == '$'

def isJsIdentPart (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '$'

def isValidJsIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isJsIdentStart c && cs.all isJsIdentPart && !(jsReservedWords.contains s)

private def allDistinct (xs : List String) : Bool :=
  match xs with
  | [] => true
  | x :: rest => !(rest.contains x) && allDistinct rest

/-- Lookup whether the innermost binding of `x` is mutable (`true` for `let`/param,
    `false` for `const`). Returns `none` if unbound. -/
private def lookupMutable (scopes : List (List (String × Bool))) (x : String) : Option Bool :=
  match scopes with
  | [] => none
  | blk :: rest =>
    match blk.find? (fun p => p.1 == x) with
    | some (_, isMut) => some isMut
    | none => lookupMutable rest x

private def inBlock (blk : List (String × Bool)) (x : String) : Bool :=
  blk.any (fun p => p.1 == x)

mutual

private def checkStmtWF (outer : List (List (String × Bool))) (blk : List (String × Bool))
    (s : Stmt) : Option (List (String × Bool)) :=
  match s with
  | .constDecl x _ =>
    if isValidJsIdent x && !(inBlock blk x) then some ((x, false) :: blk) else none
  | .letDecl x _ =>
    if isValidJsIdent x && !(inBlock blk x) then some ((x, true) :: blk) else none
  | .assign x _ =>
    match lookupMutable (blk :: outer) x with
    | some true => some blk
    | _ => none
  | .bufSet _ _ _ => some blk
  | .ret _ => some blk
  | .ifStmt _ thn els =>
    if checkStmtsWF (blk :: outer) [] thn && checkStmtsWF (blk :: outer) [] els then
      some blk
    else none
  | .whileStmt _ body =>
    if checkStmtsWF (blk :: outer) [] body then some blk else none

private def checkStmtsWF (outer : List (List (String × Bool))) (blk : List (String × Bool))
    (ss : List Stmt) : Bool :=
  match ss with
  | [] => true
  | s :: rest =>
    match checkStmtWF outer blk s with
    | some blk' => checkStmtsWF outer blk' rest
    | none => false

end

/-- Static strict-mode well-formedness check for a single `FnDef`. -/
def FnDef.wellFormed (f : FnDef) : Bool :=
  isValidJsIdent f.name &&
  f.params.all isValidJsIdent &&
  allDistinct f.params &&
  checkStmtsWF [] (f.params.map (·, true)) f.body

/-- Static strict-mode well-formedness check for a `Program`. -/
def Program.wellFormed (prog : Program) : Bool :=
  allDistinct (prog.map FnDef.name) &&
  prog.all FnDef.wellFormed

/-- Print a `Program` only after verifying strict-mode static well-formedness. -/
def printProgramChecked (prog : Program) : Except String String :=
  if Program.wellFormed prog then .ok (printProgram prog)
  else .error "MicroJS program failed strict-mode well-formedness check (invalid/reserved identifier, duplicate binding, or assignment to const)"

end MicroJS
