import MicroJS.TCB.Semantics

/-!
# Thin `MicroJS` Syntax DSL (Outside TCB)

A lightweight macro layer that elaborates readable JS-like function definitions
directly into `MicroJS.FnDef`. Purely syntactic sugar outside the TCB.

Special identifiers in expressions:
- `null`, `true`, `false` → `Val.null`, `Val.bool true`, `Val.bool false`
- `0`, `1`, ... → `Val.int` (JS `BigInt`)
- `u32(0)` → `Val.u32` (unboxed JS `Number` masked with `>>> 0`)
- `f64(0.0)` → `Val.f64` (IEEE-754 `binary64` JS `Number`, accepts float or numeric literal)
- Builtin calls: `arrLen(e)`, `u32Add(a,b)`, `u32Sub(a,b)`, `u32Mul(a,b)`,
  `u32Div(a,b)`, `u32Mod(a,b)`, `u32And(a,b)`, `u32Or(a,b)`, `u32Xor(a,b)`,
  `u32Lt(a,b)`, `u32Le(a,b)`, `f64Add(a,b)`, `f64Sub(a,b)`, `f64Mul(a,b)`,
  `f64Div(a,b)`, `f64Lt(a,b)`, `f64Le(a,b)`, `f64Neg(a)`, `f64Sqrt(a)`,
  `u32ToF64(a)`, `strCat(a,b)`, `strLen(s)`, `strGet(s,i)`, `strSlice(s,lo,hi)`,
  `strLt(a,b)`, `strLe(a,b)`, `bufAllocU8(n)`, `bufAllocU32(n)`,
  `bufAllocF64(n)`, `bufGet(b,i)`, `bufLen(b)`. Any other `f(args...)` is a
  `MicroJS.Expr.call`.
-/

namespace MicroJS

declare_syntax_cat mjs_expr
declare_syntax_cat mjs_stmt

-- Literals, variables & function/builtin calls
syntax num : mjs_expr
syntax scientific : mjs_expr
syntax str : mjs_expr
syntax ident : mjs_expr
syntax ident "(" mjs_expr,* ")" : mjs_expr
syntax "(" mjs_expr ")" : mjs_expr

-- Arrays & fields
syntax "[" mjs_expr,* "]" : mjs_expr
syntax:90 mjs_expr "[" num "]" : mjs_expr

-- Unary ops
syntax:85 "!" mjs_expr:85 : mjs_expr
syntax:85 "-" mjs_expr:85 : mjs_expr

-- Binary ops (BigInt / equality / logical)
syntax:70 mjs_expr:70 " * " mjs_expr:71 : mjs_expr
syntax:70 mjs_expr:70 " / " mjs_expr:71 : mjs_expr
syntax:70 mjs_expr:70 " % " mjs_expr:71 : mjs_expr
syntax:65 mjs_expr:65 " + " mjs_expr:66 : mjs_expr
syntax:65 mjs_expr:65 " - " mjs_expr:66 : mjs_expr
syntax:50 mjs_expr:50 " < " mjs_expr:51 : mjs_expr
syntax:50 mjs_expr:50 " <= " mjs_expr:51 : mjs_expr
syntax:50 mjs_expr:50 " === " mjs_expr:51 : mjs_expr
syntax:40 mjs_expr:40 " && " mjs_expr:41 : mjs_expr
syntax:35 mjs_expr:35 " || " mjs_expr:36 : mjs_expr
syntax:30 "(" mjs_expr " ? " mjs_expr " : " mjs_expr ")" : mjs_expr

-- Statements
syntax "const" ident "=" mjs_expr ";" : mjs_stmt
syntax "let" ident "=" mjs_expr ";" : mjs_stmt
syntax ident "=" mjs_expr ";" : mjs_stmt
syntax "bufSet" "(" mjs_expr "," mjs_expr "," mjs_expr ")" ";" : mjs_stmt
syntax "return" mjs_expr ";" : mjs_stmt
syntax "if" "(" mjs_expr ")" "{" mjs_stmt* "}" "else" "{" mjs_stmt* "}" : mjs_stmt
syntax "while" "(" mjs_expr ")" "{" mjs_stmt* "}" : mjs_stmt

-- Entry points
/-- Elaborate a MicroJS expression (`mjs_expr(...)`) into `MicroJS.Expr`. -/
syntax "mjs_expr(" mjs_expr ")" : term
/-- Elaborate a MicroJS statement (`mjs_stmt(...)`) into `MicroJS.Stmt`. -/
syntax "mjs_stmt(" mjs_stmt ")" : term
/-- Elaborate a JS-like function (`mjs_fn name (p1, p2) { ... }`) into `MicroJS.FnDef`. -/
syntax "mjs_fn" ident "(" ident,* ")" "{" mjs_stmt* "}" : term

macro_rules
  | `(mjs_expr($n:num)) => `(MicroJS.Expr.lit (MicroJS.Val.int ($n : Int)))
  | `(mjs_expr($f:scientific)) => `(MicroJS.Expr.lit (MicroJS.Val.f64 ($f : Float)))
  | `(mjs_expr($s:str)) => `(MicroJS.Expr.lit (MicroJS.Val.str (MicroJS.strToUtf16 $s)))
  | `(mjs_expr($x:ident)) =>
    match x.getId.toString with
    | "null"  => `(MicroJS.Expr.lit MicroJS.Val.null)
    | "true"  => `(MicroJS.Expr.lit (MicroJS.Val.bool Bool.true))
    | "false" => `(MicroJS.Expr.lit (MicroJS.Val.bool Bool.false))
    | s =>
      let xs := Lean.Syntax.mkStrLit s
      `(MicroJS.Expr.var $xs)
  | `(mjs_expr($f:ident ($args,*))) => do
    let elems := args.getElems
    match f.getId.toString, elems.toList with
    | "u32", [a] =>
      match a with
      | `(mjs_expr|$n:num) =>
        `(MicroJS.Expr.lit (MicroJS.Val.u32 ($n : UInt32)))
      | _ => Lean.Macro.throwError "u32(...) expects a numeric literal"
    | "f64", [a] =>
      match a with
      | `(mjs_expr|$f:scientific) =>
        `(MicroJS.Expr.lit (MicroJS.Val.f64 ($f : Float)))
      | `(mjs_expr|$n:num) =>
        `(MicroJS.Expr.lit (MicroJS.Val.f64 ($n : Float)))
      | _ => Lean.Macro.throwError "f64(...) expects a numeric or float literal"
    | "arrLen", [a] => `(MicroJS.Expr.unOp .arrLen mjs_expr($a))
    | "f64Neg", [a] => `(MicroJS.Expr.unOp .f64Neg mjs_expr($a))
    | "f64Sqrt", [a] => `(MicroJS.Expr.unOp .f64Sqrt mjs_expr($a))
    | "u32ToF64", [a] => `(MicroJS.Expr.unOp .u32ToF64 mjs_expr($a))
    | "bufAllocU8", [a] => `(MicroJS.Expr.bufAllocU8 mjs_expr($a))
    | "bufAllocU32", [a] => `(MicroJS.Expr.bufAllocU32 mjs_expr($a))
    | "bufAllocF64", [a] => `(MicroJS.Expr.bufAllocF64 mjs_expr($a))
    | "bufLen", [a] => `(MicroJS.Expr.bufLen mjs_expr($a))
    | "bufGet", [b, i] => `(MicroJS.Expr.bufGet mjs_expr($b) mjs_expr($i))
    | "u32Add", [l, r] => `(MicroJS.Expr.binOp .u32Add mjs_expr($l) mjs_expr($r))
    | "u32Sub", [l, r] => `(MicroJS.Expr.binOp .u32Sub mjs_expr($l) mjs_expr($r))
    | "u32Mul", [l, r] => `(MicroJS.Expr.binOp .u32Mul mjs_expr($l) mjs_expr($r))
    | "u32Div", [l, r] => `(MicroJS.Expr.binOp .u32Div mjs_expr($l) mjs_expr($r))
    | "u32Mod", [l, r] => `(MicroJS.Expr.binOp .u32Mod mjs_expr($l) mjs_expr($r))
    | "u32And", [l, r] => `(MicroJS.Expr.binOp .u32And mjs_expr($l) mjs_expr($r))
    | "u32Or",  [l, r] => `(MicroJS.Expr.binOp .u32Or  mjs_expr($l) mjs_expr($r))
    | "u32Xor", [l, r] => `(MicroJS.Expr.binOp .u32Xor mjs_expr($l) mjs_expr($r))
    | "u32Lt",  [l, r] => `(MicroJS.Expr.binOp .u32Lt  mjs_expr($l) mjs_expr($r))
    | "u32Le",  [l, r] => `(MicroJS.Expr.binOp .u32Le  mjs_expr($l) mjs_expr($r))
    | "f64Add", [l, r] => `(MicroJS.Expr.binOp .f64Add mjs_expr($l) mjs_expr($r))
    | "f64Sub", [l, r] => `(MicroJS.Expr.binOp .f64Sub mjs_expr($l) mjs_expr($r))
    | "f64Mul", [l, r] => `(MicroJS.Expr.binOp .f64Mul mjs_expr($l) mjs_expr($r))
    | "f64Div", [l, r] => `(MicroJS.Expr.binOp .f64Div mjs_expr($l) mjs_expr($r))
    | "f64Lt",  [l, r] => `(MicroJS.Expr.binOp .f64Lt  mjs_expr($l) mjs_expr($r))
    | "f64Le",  [l, r] => `(MicroJS.Expr.binOp .f64Le  mjs_expr($l) mjs_expr($r))
    | "strCat", [l, r] => `(MicroJS.Expr.binOp .strConcat mjs_expr($l) mjs_expr($r))
    | "strLt",  [l, r] => `(MicroJS.Expr.binOp .strLt     mjs_expr($l) mjs_expr($r))
    | "strLe",  [l, r] => `(MicroJS.Expr.binOp .strLe     mjs_expr($l) mjs_expr($r))
    | "strLen", [s] => `(MicroJS.Expr.unOp .strLen mjs_expr($s))
    | "strFromCode", [u] => `(MicroJS.Expr.unOp .strFromCode mjs_expr($u))
    | "strGet", [s, i] => `(MicroJS.Expr.strGet mjs_expr($s) mjs_expr($i))
    | "strSlice", [s, lo, hi] => `(MicroJS.Expr.strSlice mjs_expr($s) mjs_expr($lo) mjs_expr($hi))
    | fnName, _ =>
      let fs := Lean.Syntax.mkStrLit fnName
      let as ← elems.mapM fun a => `(mjs_expr($a))
      `(MicroJS.Expr.call $fs [$as,*])
  | `(mjs_expr(($e:mjs_expr))) => `(mjs_expr($e))
  | `(mjs_expr([$es,*])) => do
    let elems ← es.getElems.mapM fun e => `(mjs_expr($e))
    `(MicroJS.Expr.array [$elems,*])
  | `(mjs_expr($e:mjs_expr[$i:num])) =>
    `(MicroJS.Expr.field mjs_expr($e) $i)
  | `(mjs_expr(!$e:mjs_expr)) =>
    `(MicroJS.Expr.unOp .not mjs_expr($e))
  | `(mjs_expr(-$e:mjs_expr)) =>
    `(MicroJS.Expr.unOp .neg mjs_expr($e))
  | `(mjs_expr($l:mjs_expr * $r:mjs_expr)) =>
    `(MicroJS.Expr.binOp .mul mjs_expr($l) mjs_expr($r))
  | `(mjs_expr($l:mjs_expr / $r:mjs_expr)) =>
    `(MicroJS.Expr.binOp .div mjs_expr($l) mjs_expr($r))
  | `(mjs_expr($l:mjs_expr % $r:mjs_expr)) =>
    `(MicroJS.Expr.binOp .mod mjs_expr($l) mjs_expr($r))
  | `(mjs_expr($l:mjs_expr + $r:mjs_expr)) =>
    `(MicroJS.Expr.binOp .add mjs_expr($l) mjs_expr($r))
  | `(mjs_expr($l:mjs_expr - $r:mjs_expr)) =>
    `(MicroJS.Expr.binOp .sub mjs_expr($l) mjs_expr($r))
  | `(mjs_expr($l:mjs_expr < $r:mjs_expr)) =>
    `(MicroJS.Expr.binOp .lt mjs_expr($l) mjs_expr($r))
  | `(mjs_expr($l:mjs_expr <= $r:mjs_expr)) =>
    `(MicroJS.Expr.binOp .le mjs_expr($l) mjs_expr($r))
  | `(mjs_expr($l:mjs_expr === $r:mjs_expr)) =>
    `(MicroJS.Expr.binOp .eq mjs_expr($l) mjs_expr($r))
  | `(mjs_expr($l:mjs_expr && $r:mjs_expr)) =>
    `(MicroJS.Expr.and mjs_expr($l) mjs_expr($r))
  | `(mjs_expr($l:mjs_expr || $r:mjs_expr)) =>
    `(MicroJS.Expr.or mjs_expr($l) mjs_expr($r))
  | `(mjs_expr(($c:mjs_expr ? $t:mjs_expr : $f:mjs_expr))) =>
    `(MicroJS.Expr.ite mjs_expr($c) mjs_expr($t) mjs_expr($f))

macro_rules
  | `(mjs_stmt(const $x:ident = $e:mjs_expr ;)) =>
    let xs := Lean.Syntax.mkStrLit x.getId.toString
    `(MicroJS.Stmt.constDecl $xs mjs_expr($e))
  | `(mjs_stmt(let $x:ident = $e:mjs_expr ;)) =>
    let xs := Lean.Syntax.mkStrLit x.getId.toString
    `(MicroJS.Stmt.letDecl $xs mjs_expr($e))
  | `(mjs_stmt($x:ident = $e:mjs_expr ;)) =>
    let xs := Lean.Syntax.mkStrLit x.getId.toString
    `(MicroJS.Stmt.assign $xs mjs_expr($e))
  | `(mjs_stmt(bufSet($b:mjs_expr, $i:mjs_expr, $v:mjs_expr);)) =>
    `(MicroJS.Stmt.bufSet mjs_expr($b) mjs_expr($i) mjs_expr($v))
  | `(mjs_stmt(return $e:mjs_expr ;)) =>
    `(MicroJS.Stmt.ret mjs_expr($e))
  | `(mjs_stmt(if ($c:mjs_expr) { $ts:mjs_stmt* } else { $es:mjs_stmt* })) => do
    let thn ← ts.mapM fun s => `(mjs_stmt($s))
    let els ← es.mapM fun s => `(mjs_stmt($s))
    `(MicroJS.Stmt.ifStmt mjs_expr($c) [$thn,*] [$els,*])
  | `(mjs_stmt(while ($c:mjs_expr) { $bs:mjs_stmt* })) => do
    let body ← bs.mapM fun s => `(mjs_stmt($s))
    `(MicroJS.Stmt.whileStmt mjs_expr($c) [$body,*])

macro_rules
  | `(mjs_fn $name:ident ($ps,*) { $bs:mjs_stmt* }) => do
    let ns := Lean.Syntax.mkStrLit name.getId.toString
    let params := ps.getElems.map fun p => Lean.Syntax.mkStrLit p.getId.toString
    let body ← bs.mapM fun s => `(mjs_stmt($s))
    `({ name := $ns, params := [$params,*], body := [$body,*] : MicroJS.FnDef })

end MicroJS
