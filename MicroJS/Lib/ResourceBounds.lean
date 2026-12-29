import MicroJS.TCB.Semantics
import MicroJS.Lib.Lemmas

/-!
# Opt-In Memory & Call-Stack Resource Bound Checkers (Outside TCB)

Provides general, proved-once theorems for bounding memory and stack usage
directly on `MicroJS.Program`:

1. **`closedNoAlloc_sound` (Level 2 — Zero Allocation):**
   If a closed subset of functions contains no `.array`, `bufAlloc*`, `BigInt`
   arithmetic, or string concatenation (only unboxed `UInt32`, `Bool`, `bufGet`,
   `bufSet`, `while`, `if`), then for **every** possible input:
   `cost.allocWords = 0 ∧ cost.allocBytes = 0 ∧ heap'.length = heap.length`.

2. **`checkDepthMap_sound` (Level 1 & 2 — Bounded Call Stack):**
   If a call-graph depth map assigns stack bound `d` to each function (with
   `while` loops adding 0 stack depth), then for **every** possible input:
   `cost.maxStack ≤ d`.

Both checkers are 100% opt-in and can be applied selectively to subsets of a
module (e.g., an allocating `init` alongside a zero-allocation `step`).
-/

namespace MicroJS.Lib.ResourceBounds

open MicroJS
open MicroJS.Lib

/-! ### 1. Zero-Allocation Static Checker & Soundness Theorem -/

def unOpNoAlloc : UnOp → Bool
  | .not | .strLen | .f64Neg | .f64Sqrt | .u32ToF64 => true
  | .neg => false
  | .arrLen => false
  | .strFromCode => false

def binOpNoAlloc : BinOp → Bool
  | .lt | .le | .eq | .strLt | .strLe => true
  | .u32Add | .u32Sub | .u32Mul | .u32Div | .u32Mod => true
  | .u32And | .u32Or | .u32Xor | .u32Lt | .u32Le => true
  | .f64Add | .f64Sub | .f64Mul | .f64Div | .f64Lt | .f64Le => true
  | .add | .sub | .mul | .div | .mod | .strConcat => false

mutual

def exprNoAlloc (allowed : List String) (e : Expr) : Bool :=
  match e with
  | .lit _ => true
  | .var _ => true
  | .array _ => false
  | .field e' _ => exprNoAlloc allowed e'
  | .unOp op e' => unOpNoAlloc op && exprNoAlloc allowed e'
  | .binOp op l r => binOpNoAlloc op && exprNoAlloc allowed l && exprNoAlloc allowed r
  | .and l r => exprNoAlloc allowed l && exprNoAlloc allowed r
  | .or l r => exprNoAlloc allowed l && exprNoAlloc allowed r
  | .ite c t f => exprNoAlloc allowed c && exprNoAlloc allowed t && exprNoAlloc allowed f
  | .call fn args => allowed.contains fn && exprListNoAlloc allowed args
  | .bufAllocU8 _ => false
  | .bufAllocU32 _ => false
  | .bufAllocF64 _ => false
  | .bufGet b i => exprNoAlloc allowed b && exprNoAlloc allowed i
  | .bufLen b => exprNoAlloc allowed b
  | .strGet s i => exprNoAlloc allowed s && exprNoAlloc allowed i
  | .strSlice _ _ _ => false
termination_by sizeOf e

def exprListNoAlloc (allowed : List String) (es : List Expr) : Bool :=
  match es with
  | [] => true
  | e :: rest => exprNoAlloc allowed e && exprListNoAlloc allowed rest
termination_by sizeOf es

end

mutual

def stmtNoAlloc (allowed : List String) (s : Stmt) : Bool :=
  match s with
  | .constDecl _ e => exprNoAlloc allowed e
  | .letDecl _ e => exprNoAlloc allowed e
  | .assign _ e => exprNoAlloc allowed e
  | .bufSet b i v => exprNoAlloc allowed b && exprNoAlloc allowed i && exprNoAlloc allowed v
  | .ret e => exprNoAlloc allowed e
  | .ifStmt c t f => exprNoAlloc allowed c && stmtsNoAlloc allowed t && stmtsNoAlloc allowed f
  | .whileStmt c b => exprNoAlloc allowed c && stmtsNoAlloc allowed b
termination_by sizeOf s

def stmtsNoAlloc (allowed : List String) (ss : List Stmt) : Bool :=
  match ss with
  | [] => true
  | s :: rest => stmtNoAlloc allowed s && stmtsNoAlloc allowed rest
termination_by sizeOf ss

end

/-- Check that every function in `allowed` exists in `prog`, allocates nothing,
    and only calls other functions in `allowed`. -/
def closedNoAlloc (prog : Program) (allowed : List String) : Bool :=
  allowed.all fun name =>
    match prog.findFn name with
    | some f => stmtsNoAlloc allowed f.body
    | none => false

private theorem evalUnOp_noAlloc {op : UnOp} {v res : Val} {c : Cost}
    (hna : unOpNoAlloc op = true) (h : evalUnOp op v = .ok (res, c)) :
    c.allocWords = 0 ∧ c.allocBytes = 0 := by
  cases op <;> simp [unOpNoAlloc] at hna
  all_goals
    cases v <;> simp [evalUnOp] at h
    rcases h with ⟨_, rfl⟩
    simp [Cost.zero]

private theorem evalBinOp_noAlloc {op : BinOp} {l r res : Val} {c : Cost}
    (hna : binOpNoAlloc op = true) (h : evalBinOp op l r = .ok (res, c)) :
    c.allocWords = 0 ∧ c.allocBytes = 0 := by
  cases op <;> simp [binOpNoAlloc] at hna
  all_goals
    cases l <;> cases r <;> simp [evalBinOp, evalPrimEq] at h
    all_goals
      first
      | (rcases h with ⟨_, rfl⟩; simp [Cost.zero])
      | (split at h
         · cases h
         · rcases h with ⟨_, rfl⟩; simp [Cost.zero])

private theorem seq_noAlloc {c1 c2 : Cost} {h0 h1 h2 : Heap}
    (hA : c1.allocWords = 0 ∧ c1.allocBytes = 0 ∧ h1.length = h0.length)
    (hB : c2.allocWords = 0 ∧ c2.allocBytes = 0 ∧ h2.length = h1.length) :
    (Cost.seq c1 c2).allocWords = 0 ∧ (Cost.seq c1 c2).allocBytes = 0 ∧ h2.length = h0.length :=
  ⟨by simp [Cost.seq, hA.1, hB.1], by simp [Cost.seq, hA.2.1, hB.2.1], hB.2.2.trans hA.2.2⟩

mutual

private theorem evalExpr_noAlloc {prog : Program} {allowed : List String}
    (hclosed : closedNoAlloc prog allowed = true)
    (fuel : Nat) (heap heap' : Heap) (env : Env) (e : Expr) (v : Val) (c : Cost)
    (hna : exprNoAlloc allowed e = true)
    (he : evalExpr prog fuel env e heap = .ok (v, heap', c)) :
    c.allocWords = 0 ∧ c.allocBytes = 0 ∧ heap'.length = heap.length := by
  cases e with
  | lit _ =>
    simp [evalExpr] at he; rcases he with ⟨_, rfl, rfl⟩; simp [Cost.zero]
  | var x =>
    simp only [evalExpr] at he
    cases hg : Env.get env x <;> simp [hg] at he
    rcases he with ⟨_, rfl, rfl⟩; simp [Cost.zero]
  | array _ => simp [exprNoAlloc] at hna
  | field arr idx =>
    simp only [exprNoAlloc] at hna
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨va, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalExpr_noAlloc hclosed fuel heap ha env arr va ca hna h1
    cases va <;> simp at hk
    rename_i vs
    cases hidx : vs[idx]? <;> simp [hidx] at hk
    rcases hk with ⟨_, rfl, rfl⟩
    exact seq_noAlloc ih1 ⟨rfl, rfl, rfl⟩
  | unOp op e' =>
    simp only [exprNoAlloc, Bool.and_eq_true] at hna
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨ve, ha, ca, cop, h1, hk, rfl⟩
    have ih1 := evalExpr_noAlloc hclosed fuel heap ha env e' ve ca hna.2 h1
    simp only [EvalM.liftOp] at hk
    cases hop : evalUnOp op ve with
    | outOfFuel => simp [hop] at hk
    | err _ => simp [hop] at hk
    | ok res =>
      rcases res with ⟨vr, cOp⟩
      simp only [hop, EvalResult.ok.injEq, Prod.mk.injEq] at hk
      rcases hk with ⟨_, rfl, rfl⟩
      have ih2 := evalUnOp_noAlloc hna.1 hop
      exact seq_noAlloc ih1 ⟨ih2.1, ih2.2, rfl⟩
  | binOp op l r =>
    simp only [exprNoAlloc, Bool.and_eq_true] at hna
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨lv, ha, ca, cbc, h1, hbc, rfl⟩
    rcases evalM_bind_ok hbc with ⟨rv, hb, cb, cop, h2, hk, rfl⟩
    have ih1 := evalExpr_noAlloc hclosed fuel heap ha env l lv ca hna.1.2 h1
    have ih2 := evalExpr_noAlloc hclosed fuel ha hb env r rv cb hna.2 h2
    simp only [EvalM.liftOp] at hk
    cases hop : evalBinOp op lv rv with
    | outOfFuel => simp [hop] at hk
    | err _ => simp [hop] at hk
    | ok res =>
      rcases res with ⟨vr, cOp⟩
      simp only [hop, EvalResult.ok.injEq, Prod.mk.injEq] at hk
      rcases hk with ⟨_, rfl, rfl⟩
      have ih3 := evalBinOp_noAlloc hna.1.1 hop
      exact seq_noAlloc ih1 (seq_noAlloc ih2 ⟨ih3.1, ih3.2, rfl⟩)
  | and l r =>
    simp only [exprNoAlloc, Bool.and_eq_true] at hna
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨lv, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalExpr_noAlloc hclosed fuel heap ha env l lv ca hna.1 h1
    cases lv with
    | bool b =>
      cases b with
      | false =>
        simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk
        rcases hk with ⟨_, rfl, rfl⟩
        exact seq_noAlloc ih1 ⟨rfl, rfl, rfl⟩
      | true =>
        rcases evalM_bind_ok hk with ⟨rv, hb, cb, ck2, h2, hk2, rfl⟩
        have ih2 := evalExpr_noAlloc hclosed fuel ha hb env r rv cb hna.2 h2
        cases rv <;> simp at hk2
        rcases hk2 with ⟨_, rfl, rfl⟩
        exact seq_noAlloc ih1 (seq_noAlloc ih2 ⟨rfl, rfl, rfl⟩)
    | _ => simp at hk
  | or l r =>
    simp only [exprNoAlloc, Bool.and_eq_true] at hna
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨lv, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalExpr_noAlloc hclosed fuel heap ha env l lv ca hna.1 h1
    cases lv with
    | bool b =>
      cases b with
      | true =>
        simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk
        rcases hk with ⟨_, rfl, rfl⟩
        exact seq_noAlloc ih1 ⟨rfl, rfl, rfl⟩
      | false =>
        rcases evalM_bind_ok hk with ⟨rv, hb, cb, ck2, h2, hk2, rfl⟩
        have ih2 := evalExpr_noAlloc hclosed fuel ha hb env r rv cb hna.2 h2
        cases rv <;> simp at hk2
        rcases hk2 with ⟨_, rfl, rfl⟩
        exact seq_noAlloc ih1 (seq_noAlloc ih2 ⟨rfl, rfl, rfl⟩)
    | _ => simp at hk
  | ite cond thn els =>
    simp only [exprNoAlloc, Bool.and_eq_true] at hna
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨cv, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalExpr_noAlloc hclosed fuel heap ha env cond cv ca hna.1.1 h1
    cases cv with
    | bool b =>
      cases b with
      | true =>
        exact seq_noAlloc ih1 (evalExpr_noAlloc hclosed fuel ha heap' env thn v ck hna.1.2 hk)
      | false =>
        exact seq_noAlloc ih1 (evalExpr_noAlloc hclosed fuel ha heap' env els v ck hna.2 hk)
    | _ => simp at hk
  | call fn args =>
    simp only [exprNoAlloc, Bool.and_eq_true] at hna
    cases fuel with
    | zero => simp [evalExpr] at he
    | succ fuel' =>
      simp only [evalExpr] at he
      rcases evalM_bind_ok he with ⟨vs, ha, ca, ccallw, h1, hcallw, rfl⟩
      rcases evalM_withCallCost_ok hcallw with ⟨ccall, hcall, rfl⟩
      have ih1 := evalExprList_noAlloc hclosed fuel' heap ha env args vs ca hna.2 h1
      have hmem : fn ∈ allowed := List.contains_iff_mem.mp hna.1
      have ih2 := evalCall_noAlloc hclosed fuel' ha heap' fn vs v ccall hmem hcall
      exact seq_noAlloc ih1 ⟨by simp [Cost.addCall, ih2.1], by simp [Cost.addCall, ih2.2.1], ih2.2.2⟩
  | bufAllocU8 _ => simp [exprNoAlloc] at hna
  | bufAllocU32 _ => simp [exprNoAlloc] at hna
  | bufAllocF64 _ => simp [exprNoAlloc] at hna
  | bufGet bufE idxE =>
    simp only [exprNoAlloc, Bool.and_eq_true] at hna
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨bv, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalExpr_noAlloc hclosed fuel heap ha env bufE bv ca hna.1 h1
    cases bv <;> simp at hk
    rcases evalM_bind_ok hk with ⟨iv, hb, cb, ck2, h2, hk2, rfl⟩
    have ih2 := evalExpr_noAlloc hclosed fuel ha hb env idxE iv cb hna.2 h2
    cases iv <;> simp at hk2
    rename_i id idx
    cases hg : Heap.get hb id idx.toNat <;> simp [hg] at hk2
    rcases hk2 with ⟨_, rfl, rfl⟩
    exact seq_noAlloc ih1 (seq_noAlloc ih2 ⟨by simp [Cost.seq, Cost.zero], by simp [Cost.seq, Cost.zero], rfl⟩)
  | bufLen bufE =>
    simp only [exprNoAlloc] at hna
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨bv, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalExpr_noAlloc hclosed fuel heap ha env bufE bv ca hna h1
    cases bv <;> simp at hk
    rename_i id
    cases hl : Heap.bufLen ha id <;> simp [hl] at hk
    rcases hk with ⟨_, rfl, rfl⟩
    exact seq_noAlloc ih1 ⟨by simp [Cost.seq, Cost.zero], by simp [Cost.seq, Cost.zero], rfl⟩
  | strGet strE idxE =>
    simp only [exprNoAlloc, Bool.and_eq_true] at hna
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨sv, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalExpr_noAlloc hclosed fuel heap ha env strE sv ca hna.1 h1
    cases sv <;> simp at hk
    rcases evalM_bind_ok hk with ⟨iv, hb, cb, ck2, h2, hk2, rfl⟩
    have ih2 := evalExpr_noAlloc hclosed fuel ha hb env idxE iv cb hna.2 h2
    cases iv <;> simp at hk2
    rename_i us idx
    cases hg : us[idx.toNat]? <;> simp [hg] at hk2
    rcases hk2 with ⟨_, rfl, rfl⟩
    exact seq_noAlloc ih1 (seq_noAlloc ih2 ⟨rfl, rfl, rfl⟩)
  | strSlice _ _ _ => simp [exprNoAlloc] at hna
termination_by (fuel, 0, sizeOf e)

private theorem evalExprList_noAlloc {prog : Program} {allowed : List String}
    (hclosed : closedNoAlloc prog allowed = true)
    (fuel : Nat) (heap heap' : Heap) (env : Env) (es : List Expr) (vs : List Val) (c : Cost)
    (hna : exprListNoAlloc allowed es = true)
    (he : evalExprList prog fuel env es heap = .ok (vs, heap', c)) :
    c.allocWords = 0 ∧ c.allocBytes = 0 ∧ heap'.length = heap.length := by
  cases es with
  | nil => simp [evalExprList] at he; rcases he with ⟨_, rfl, rfl⟩; simp [Cost.zero]
  | cons e rest =>
    simp only [exprListNoAlloc, Bool.and_eq_true] at hna
    simp only [evalExprList] at he
    rcases evalM_bind_ok he with ⟨v, ha, ca, cbc, h1, hbc, rfl⟩
    rcases evalM_bind_ok hbc with ⟨vs', hb, cb, ck, h2, hk, rfl⟩
    simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk
    rcases hk with ⟨_, rfl, rfl⟩
    have ih1 := evalExpr_noAlloc hclosed fuel heap ha env e v ca hna.1 h1
    have ih2 := evalExprList_noAlloc hclosed fuel ha hb env rest vs' cb hna.2 h2
    exact seq_noAlloc ih1 (seq_noAlloc ih2 ⟨rfl, rfl, rfl⟩)
termination_by (fuel, 0, sizeOf es)

private theorem evalStmts_noAlloc {prog : Program} {allowed : List String}
    (hclosed : closedNoAlloc prog allowed = true)
    (fuel : Nat) (heap heap' : Heap) (env : Env) (ss : List Stmt) (out : StmtOutcome) (c : Cost)
    (hna : stmtsNoAlloc allowed ss = true)
    (he : evalStmts prog fuel env ss heap = .ok (out, heap', c)) :
    c.allocWords = 0 ∧ c.allocBytes = 0 ∧ heap'.length = heap.length := by
  cases ss with
  | nil => simp [evalStmts] at he; rcases he with ⟨_, rfl, rfl⟩; simp [Cost.zero]
  | cons s rest =>
    simp only [stmtsNoAlloc, Bool.and_eq_true] at hna
    simp only [evalStmts] at he
    rcases evalM_bind_ok he with ⟨sout, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalStmt_noAlloc hclosed fuel heap ha env s sout ca hna.1 h1
    cases sout with
    | cont env' =>
      exact seq_noAlloc ih1 (evalStmts_noAlloc hclosed fuel ha heap' env' rest out ck hna.2 hk)
    | ret v =>
      simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk
      rcases hk with ⟨_, rfl, rfl⟩
      exact seq_noAlloc ih1 ⟨rfl, rfl, rfl⟩
termination_by (fuel, 0, sizeOf ss)

private theorem evalStmt_noAlloc {prog : Program} {allowed : List String}
    (hclosed : closedNoAlloc prog allowed = true)
    (fuel : Nat) (heap heap' : Heap) (env : Env) (s : Stmt) (out : StmtOutcome) (c : Cost)
    (hna : stmtNoAlloc allowed s = true)
    (he : evalStmt prog fuel env s heap = .ok (out, heap', c)) :
    c.allocWords = 0 ∧ c.allocBytes = 0 ∧ heap'.length = heap.length := by
  cases s with
  | constDecl x e =>
    simp only [stmtNoAlloc] at hna
    simp only [evalStmt] at he
    rcases evalM_bind_ok he with ⟨ve, ha, ca, ck, h1, hk, rfl⟩
    simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk
    rcases hk with ⟨_, rfl, rfl⟩
    exact seq_noAlloc (evalExpr_noAlloc hclosed fuel heap ha env e ve ca hna h1) ⟨rfl, rfl, rfl⟩
  | letDecl x e =>
    simp only [stmtNoAlloc] at hna
    simp only [evalStmt] at he
    rcases evalM_bind_ok he with ⟨ve, ha, ca, ck, h1, hk, rfl⟩
    simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk
    rcases hk with ⟨_, rfl, rfl⟩
    exact seq_noAlloc (evalExpr_noAlloc hclosed fuel heap ha env e ve ca hna h1) ⟨rfl, rfl, rfl⟩
  | assign x e =>
    simp only [stmtNoAlloc] at hna
    simp only [evalStmt] at he
    rcases evalM_bind_ok he with ⟨ve, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalExpr_noAlloc hclosed fuel heap ha env e ve ca hna h1
    cases hs : Env.set env x ve <;> simp [hs] at hk
    rcases hk with ⟨_, rfl, rfl⟩
    exact seq_noAlloc ih1 ⟨rfl, rfl, rfl⟩
  | bufSet bufE idxE valE =>
    simp only [stmtNoAlloc, Bool.and_eq_true] at hna
    simp only [evalStmt] at he
    rcases evalM_bind_ok he with ⟨bv, ha, ca, ck1, h1, hk1, rfl⟩
    have ih1 := evalExpr_noAlloc hclosed fuel heap ha env bufE bv ca hna.1.1 h1
    cases bv <;> simp at hk1
    rcases evalM_bind_ok hk1 with ⟨iv, hb, cb, ck2, h2, hk2, rfl⟩
    have ih2 := evalExpr_noAlloc hclosed fuel ha hb env idxE iv cb hna.1.2 h2
    cases iv <;> simp at hk2
    rcases evalM_bind_ok hk2 with ⟨vv, hc, cc, ck3, h3, hk3, rfl⟩
    have ih3 := evalExpr_noAlloc hclosed fuel hb hc env valE vv cc hna.2 h3
    rename_i id idx
    cases hset : Heap.set hc id idx.toNat vv <;> simp [hset] at hk3
    rename_i hd
    rcases hk3 with ⟨_, rfl, rfl⟩
    have hlen : hd.length = hc.length := heap_set_length hset
    exact seq_noAlloc ih1 (seq_noAlloc ih2 (seq_noAlloc ih3
      ⟨by simp [Cost.seq, Cost.zero], by simp [Cost.seq, Cost.zero], hlen⟩))
  | ret e =>
    simp only [stmtNoAlloc] at hna
    simp only [evalStmt] at he
    rcases evalM_bind_ok he with ⟨ve, ha, ca, ck, h1, hk, rfl⟩
    simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk
    rcases hk with ⟨_, rfl, rfl⟩
    exact seq_noAlloc (evalExpr_noAlloc hclosed fuel heap ha env e ve ca hna h1) ⟨rfl, rfl, rfl⟩
  | ifStmt cond thn els =>
    simp only [stmtNoAlloc, Bool.and_eq_true] at hna
    simp only [evalStmt] at he
    rcases evalM_bind_ok he with ⟨cv, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalExpr_noAlloc hclosed fuel heap ha env cond cv ca hna.1.1 h1
    cases cv with
    | bool b =>
      cases b with
      | true =>
        rcases evalM_bind_ok hk with ⟨tout, hb, cb, ck2, h2, hk2, rfl⟩
        have ih2 := evalStmts_noAlloc hclosed fuel ha hb env thn tout cb hna.1.2 h2
        cases tout <;> (simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk2; rcases hk2 with ⟨_, rfl, rfl⟩) <;>
          exact seq_noAlloc ih1 (seq_noAlloc ih2 ⟨rfl, rfl, rfl⟩)
      | false =>
        rcases evalM_bind_ok hk with ⟨eout, hb, cb, ck2, h2, hk2, rfl⟩
        have ih2 := evalStmts_noAlloc hclosed fuel ha hb env els eout cb hna.2 h2
        cases eout <;> (simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk2; rcases hk2 with ⟨_, rfl, rfl⟩) <;>
          exact seq_noAlloc ih1 (seq_noAlloc ih2 ⟨rfl, rfl, rfl⟩)
    | _ => simp at hk
  | whileStmt cond body =>
    simp only [stmtNoAlloc, Bool.and_eq_true] at hna
    cases fuel with
    | zero => simp [evalStmt] at he
    | succ fuel' =>
      simp only [evalStmt] at he
      rcases evalM_bind_ok he with ⟨cv, ha, ca, ck, h1, hk, rfl⟩
      have ih1 := evalExpr_noAlloc hclosed fuel' heap ha env cond cv ca hna.1 h1
      cases cv with
      | bool b =>
        cases b with
        | false =>
          simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk
          rcases hk with ⟨_, rfl, rfl⟩
          exact seq_noAlloc ih1 ⟨rfl, rfl, rfl⟩
        | true =>
          rcases evalM_bind_ok hk with ⟨bout, hb, cb, ck2, h2, hk2, rfl⟩
          have ih2 := evalStmts_noAlloc hclosed fuel' ha hb env body bout cb hna.2 h2
          cases bout with
          | ret v =>
            simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk2
            rcases hk2 with ⟨_, rfl, rfl⟩
            exact seq_noAlloc ih1 (seq_noAlloc ih2 ⟨rfl, rfl, rfl⟩)
          | cont env' =>
            have ih3 := evalStmt_noAlloc hclosed fuel' hb heap' (Env.exitBlock env.length env')
              (.whileStmt cond body) out ck2 (by simp [stmtNoAlloc, hna.1, hna.2]) hk2
            exact seq_noAlloc ih1 (seq_noAlloc ih2 ih3)
      | _ => simp at hk
termination_by (fuel, 0, sizeOf s)

private theorem evalCall_noAlloc {prog : Program} {allowed : List String}
    (hclosed : closedNoAlloc prog allowed = true)
    (fuel : Nat) (heap heap' : Heap) (fn : String) (args : List Val) (v : Val) (c : Cost)
    (hmem : fn ∈ allowed)
    (he : evalCall prog fuel fn args heap = .ok (v, heap', c)) :
    c.allocWords = 0 ∧ c.allocBytes = 0 ∧ heap'.length = heap.length := by
  have hfn := List.all_eq_true.mp hclosed fn hmem
  simp only [evalCall] at he
  cases hfind : prog.findFn fn with
  | none => simp [hfind] at hfn
  | some f =>
    simp only [hfind] at hfn he
    split at he
    · simp at he
    · rcases evalM_bind_ok he with ⟨bout, ha, ca, ck, hb, hk, rfl⟩
      have ih := evalStmts_noAlloc hclosed fuel heap ha _ f.body bout ca hfn hb
      cases bout <;> (simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk; rcases hk with ⟨_, rfl, rfl⟩) <;>
        exact seq_noAlloc ih ⟨rfl, rfl, rfl⟩
termination_by (fuel, 1, 0)

end

/-- **Zero-Allocation Master Theorem (Level 2):**
    Any call to a function in a `closedNoAlloc` set allocates 0 JS heap words,
    0 TypedArray bytes, and leaves `heap.length` unchanged — for all inputs! -/
theorem closedNoAlloc_sound {prog : Program} {allowed : List String}
    (hclosed : closedNoAlloc prog allowed = true)
    {fn : String} (hmem : fn ∈ allowed)
    {heap heap' : Heap} {args : List Val} {out : Val} {cost : Cost}
    (heval : EvalFnCost prog fn heap args out heap' cost) :
    cost.allocWords = 0 ∧ cost.allocBytes = 0 ∧ heap'.length = heap.length := by
  rcases heval with ⟨fuel, hf⟩
  exact evalCall_noAlloc hclosed fuel heap heap' fn args out cost hmem hf

/-! ### 2. Static Call-Stack Depth Checker & Soundness Theorem (Levels 1 & 2) -/

abbrev DepthMap := List (String × Nat)

def DepthMap.get : DepthMap → String → Option Nat
  | [], _ => none
  | (k, d) :: rest, x => if k == x then some d else DepthMap.get rest x

mutual

def exprWithinDepth (dm : DepthMap) (limit : Nat) (e : Expr) : Bool :=
  match e with
  | .lit _ | .var _ => true
  | .array es => exprListWithinDepth dm limit es
  | .field e' _ | .unOp _ e' | .bufAllocU8 e' | .bufAllocU32 e' | .bufAllocF64 e' | .bufLen e' =>
    exprWithinDepth dm limit e'
  | .binOp _ l r | .and l r | .or l r | .bufGet l r | .strGet l r =>
    exprWithinDepth dm limit l && exprWithinDepth dm limit r
  | .ite c t f | .strSlice c t f =>
    exprWithinDepth dm limit c && exprWithinDepth dm limit t && exprWithinDepth dm limit f
  | .call fn args =>
    (match dm.get fn with
     | some d => decide (d + 1 ≤ limit)
     | none => false) && exprListWithinDepth dm limit args
termination_by sizeOf e

def exprListWithinDepth (dm : DepthMap) (limit : Nat) (es : List Expr) : Bool :=
  match es with
  | [] => true
  | e :: rest => exprWithinDepth dm limit e && exprListWithinDepth dm limit rest
termination_by sizeOf es

end

mutual

def stmtWithinDepth (dm : DepthMap) (limit : Nat) (s : Stmt) : Bool :=
  match s with
  | .constDecl _ e | .letDecl _ e | .assign _ e | .ret e =>
    exprWithinDepth dm limit e
  | .bufSet b i v =>
    exprWithinDepth dm limit b && exprWithinDepth dm limit i && exprWithinDepth dm limit v
  | .ifStmt c t f =>
    exprWithinDepth dm limit c && stmtsWithinDepth dm limit t && stmtsWithinDepth dm limit f
  | .whileStmt c b =>
    exprWithinDepth dm limit c && stmtsWithinDepth dm limit b
termination_by sizeOf s

def stmtsWithinDepth (dm : DepthMap) (limit : Nat) (ss : List Stmt) : Bool :=
  match ss with
  | [] => true
  | s :: rest => stmtWithinDepth dm limit s && stmtsWithinDepth dm limit rest
termination_by sizeOf ss

end

def checkDepthMap (prog : Program) (dm : DepthMap) : Bool :=
  dm.all fun entry =>
    match prog.findFn entry.1 with
    | some f => stmtsWithinDepth dm entry.2 f.body
    | none => false

private theorem depthMap_get_mem {dm : DepthMap} {fn : String} {d : Nat}
    (h : dm.get fn = some d) : (fn, d) ∈ dm := by
  induction dm with
  | nil => simp [DepthMap.get] at h
  | cons hd tl ih =>
    simp only [DepthMap.get] at h
    split at h
    · cases h
      rename_i heq
      have hfn : hd.1 = fn := beq_iff_eq.mp heq
      cases hd
      simp_all
    · exact List.mem_cons_of_mem hd (ih h)

private theorem evalUnOp_stack_zero {op : UnOp} {v res : Val} {c : Cost}
    (h : evalUnOp op v = .ok (res, c)) : c.maxStack = 0 := by
  cases op <;> cases v <;> simp [evalUnOp] at h <;> rcases h with ⟨_, rfl⟩ <;> rfl

private theorem evalBinOp_stack_zero {op : BinOp} {l r res : Val} {c : Cost}
    (h : evalBinOp op l r = .ok (res, c)) : c.maxStack = 0 := by
  cases op <;> cases l <;> cases r <;> simp [evalBinOp, evalPrimEq] at h
  all_goals
    first
    | (rcases h with ⟨_, rfl⟩; rfl)
    | (split at h
       · cases h
       · rcases h with ⟨_, rfl⟩; rfl)

private theorem seq_depth {c1 c2 : Cost} {limit : Nat}
    (h1 : c1.maxStack ≤ limit) (h2 : c2.maxStack ≤ limit) :
    (Cost.seq c1 c2).maxStack ≤ limit :=
  Nat.max_le.mpr ⟨h1, h2⟩

mutual

private theorem evalExpr_depth {prog : Program} {dm : DepthMap}
    (hok : checkDepthMap prog dm = true)
    (fuel : Nat) (heap heap' : Heap) (env : Env) (e : Expr) (v : Val) (c : Cost) (limit : Nat)
    (hd : exprWithinDepth dm limit e = true)
    (he : evalExpr prog fuel env e heap = .ok (v, heap', c)) :
    c.maxStack ≤ limit := by
  cases e with
  | lit _ => simp [evalExpr] at he; rcases he with ⟨_, _, rfl⟩; exact Nat.zero_le _
  | var x =>
    simp only [evalExpr] at he
    cases hg : Env.get env x <;> simp [hg] at he
    rcases he with ⟨_, _, rfl⟩; exact Nat.zero_le _
  | array es =>
    simp only [exprWithinDepth] at hd
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨vs, ha, ca, ck, h1, hk, rfl⟩
    simp only [EvalM.chargeWords, EvalResult.ok.injEq, Prod.mk.injEq] at hk
    rcases hk with ⟨_, _, rfl⟩
    exact seq_depth (evalExprList_depth hok fuel heap ha env es vs ca limit hd h1) (Nat.zero_le _)
  | field arr idx =>
    simp only [exprWithinDepth] at hd
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨va, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalExpr_depth hok fuel heap ha env arr va ca limit hd h1
    cases va <;> simp at hk
    rename_i vs
    cases hidx : vs[idx]? <;> simp [hidx] at hk
    rcases hk with ⟨_, _, rfl⟩
    exact seq_depth ih1 (Nat.zero_le _)
  | unOp op e' =>
    simp only [exprWithinDepth] at hd
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨ve, ha, ca, cop, h1, hk, rfl⟩
    have ih1 := evalExpr_depth hok fuel heap ha env e' ve ca limit hd h1
    simp only [EvalM.liftOp] at hk
    cases hop : evalUnOp op ve with
    | outOfFuel => simp [hop] at hk
    | err _ => simp [hop] at hk
    | ok res =>
      rcases res with ⟨vr, cOp⟩
      simp only [hop, EvalResult.ok.injEq, Prod.mk.injEq] at hk
      rcases hk with ⟨_, _, rfl⟩
      exact seq_depth ih1 (by rw [evalUnOp_stack_zero hop]; exact Nat.zero_le _)
  | binOp op l r =>
    simp only [exprWithinDepth, Bool.and_eq_true] at hd
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨lv, ha, ca, cbc, h1, hbc, rfl⟩
    rcases evalM_bind_ok hbc with ⟨rv, hb, cb, cop, h2, hk, rfl⟩
    have ih1 := evalExpr_depth hok fuel heap ha env l lv ca limit hd.1 h1
    have ih2 := evalExpr_depth hok fuel ha hb env r rv cb limit hd.2 h2
    simp only [EvalM.liftOp] at hk
    cases hop : evalBinOp op lv rv with
    | outOfFuel => simp [hop] at hk
    | err _ => simp [hop] at hk
    | ok res =>
      rcases res with ⟨vr, cOp⟩
      simp only [hop, EvalResult.ok.injEq, Prod.mk.injEq] at hk
      rcases hk with ⟨_, _, rfl⟩
      exact seq_depth ih1 (seq_depth ih2 (by rw [evalBinOp_stack_zero hop]; exact Nat.zero_le _))
  | and l r =>
    simp only [exprWithinDepth, Bool.and_eq_true] at hd
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨lv, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalExpr_depth hok fuel heap ha env l lv ca limit hd.1 h1
    cases lv with
    | bool b =>
      cases b with
      | false =>
        simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk
        rcases hk with ⟨_, _, rfl⟩
        exact seq_depth ih1 (Nat.zero_le _)
      | true =>
        rcases evalM_bind_ok hk with ⟨rv, hb, cb, ck2, h2, hk2, rfl⟩
        have ih2 := evalExpr_depth hok fuel ha hb env r rv cb limit hd.2 h2
        cases rv <;> simp at hk2
        rcases hk2 with ⟨_, _, rfl⟩
        exact seq_depth ih1 (seq_depth ih2 (Nat.zero_le _))
    | _ => simp at hk
  | or l r =>
    simp only [exprWithinDepth, Bool.and_eq_true] at hd
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨lv, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalExpr_depth hok fuel heap ha env l lv ca limit hd.1 h1
    cases lv with
    | bool b =>
      cases b with
      | true =>
        simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk
        rcases hk with ⟨_, _, rfl⟩
        exact seq_depth ih1 (Nat.zero_le _)
      | false =>
        rcases evalM_bind_ok hk with ⟨rv, hb, cb, ck2, h2, hk2, rfl⟩
        have ih2 := evalExpr_depth hok fuel ha hb env r rv cb limit hd.2 h2
        cases rv <;> simp at hk2
        rcases hk2 with ⟨_, _, rfl⟩
        exact seq_depth ih1 (seq_depth ih2 (Nat.zero_le _))
    | _ => simp at hk
  | ite cond thn els =>
    simp only [exprWithinDepth, Bool.and_eq_true] at hd
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨cv, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalExpr_depth hok fuel heap ha env cond cv ca limit hd.1.1 h1
    cases cv with
    | bool b =>
      cases b with
      | true =>
        exact seq_depth ih1 (evalExpr_depth hok fuel ha heap' env thn v ck limit hd.1.2 hk)
      | false =>
        exact seq_depth ih1 (evalExpr_depth hok fuel ha heap' env els v ck limit hd.2 hk)
    | _ => simp at hk
  | call fn args =>
    simp only [exprWithinDepth, Bool.and_eq_true] at hd
    cases hlook : dm.get fn with
    | none => simp [hlook] at hd
    | some d =>
      simp only [hlook, decide_eq_true_eq] at hd
      cases fuel with
      | zero => simp [evalExpr] at he
      | succ fuel' =>
        simp only [evalExpr] at he
        rcases evalM_bind_ok he with ⟨vs, ha, ca, ccallw, h1, hcallw, rfl⟩
        rcases evalM_withCallCost_ok hcallw with ⟨ccall, hcall, rfl⟩
        have ih1 := evalExprList_depth hok fuel' heap ha env args vs ca limit hd.2 h1
        have ih2 := evalCall_depth hok fuel' ha heap' fn vs v ccall d hlook hcall
        exact seq_depth ih1 (by simp only [Cost.addCall]; omega)
  | bufAllocU8 lenE =>
    simp only [exprWithinDepth] at hd
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨lv, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalExpr_depth hok fuel heap ha env lenE lv ca limit hd h1
    cases lv <;> simp at hk
    rcases hk with ⟨_, _, rfl⟩
    exact seq_depth ih1 (Nat.zero_le _)
  | bufAllocU32 lenE =>
    simp only [exprWithinDepth] at hd
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨lv, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalExpr_depth hok fuel heap ha env lenE lv ca limit hd h1
    cases lv <;> simp at hk
    rcases hk with ⟨_, _, rfl⟩
    exact seq_depth ih1 (Nat.zero_le _)
  | bufAllocF64 lenE =>
    simp only [exprWithinDepth] at hd
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨lv, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalExpr_depth hok fuel heap ha env lenE lv ca limit hd h1
    cases lv <;> simp at hk
    rcases hk with ⟨_, _, rfl⟩
    exact seq_depth ih1 (Nat.zero_le _)
  | bufGet bufE idxE =>
    simp only [exprWithinDepth, Bool.and_eq_true] at hd
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨bv, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalExpr_depth hok fuel heap ha env bufE bv ca limit hd.1 h1
    cases bv <;> simp at hk
    rcases evalM_bind_ok hk with ⟨iv, hb, cb, ck2, h2, hk2, rfl⟩
    have ih2 := evalExpr_depth hok fuel ha hb env idxE iv cb limit hd.2 h2
    cases iv <;> simp at hk2
    rename_i id idx
    cases hg : Heap.get hb id idx.toNat <;> simp [hg] at hk2
    rcases hk2 with ⟨_, _, rfl⟩
    exact seq_depth ih1 (seq_depth ih2 (by simp [Cost.seq, Cost.zero]))
  | bufLen bufE =>
    simp only [exprWithinDepth] at hd
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨bv, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalExpr_depth hok fuel heap ha env bufE bv ca limit hd h1
    cases bv <;> simp at hk
    rename_i id
    cases hl : Heap.bufLen ha id <;> simp [hl] at hk
    rcases hk with ⟨_, _, rfl⟩
    exact seq_depth ih1 (by simp [Cost.seq, Cost.zero])
  | strGet strE idxE =>
    simp only [exprWithinDepth, Bool.and_eq_true] at hd
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨sv, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalExpr_depth hok fuel heap ha env strE sv ca limit hd.1 h1
    cases sv <;> simp at hk
    rcases evalM_bind_ok hk with ⟨iv, hb, cb, ck2, h2, hk2, rfl⟩
    have ih2 := evalExpr_depth hok fuel ha hb env idxE iv cb limit hd.2 h2
    cases iv <;> simp at hk2
    rename_i us idx
    cases hg : us[idx.toNat]? <;> simp [hg] at hk2
    rcases hk2 with ⟨_, _, rfl⟩
    exact seq_depth ih1 (seq_depth ih2 (Nat.zero_le _))
  | strSlice strE loE hiE =>
    simp only [exprWithinDepth, Bool.and_eq_true] at hd
    simp only [evalExpr] at he
    rcases evalM_bind_ok he with ⟨sv, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalExpr_depth hok fuel heap ha env strE sv ca limit hd.1.1 h1
    cases sv <;> simp at hk
    rcases evalM_bind_ok hk with ⟨lv, hb, cb, ck2, h2, hk2, rfl⟩
    have ih2 := evalExpr_depth hok fuel ha hb env loE lv cb limit hd.1.2 h2
    cases lv <;> simp at hk2
    rcases evalM_bind_ok hk2 with ⟨hv, hc, cc, ck3, h3, hk3, rfl⟩
    have ih3 := evalExpr_depth hok fuel hb hc env hiE hv cc limit hd.2 h3
    cases hv <;> simp at hk3
    rcases hk3 with ⟨_, _, rfl⟩
    exact seq_depth ih1 (seq_depth ih2 (seq_depth ih3 (Nat.zero_le _)))
termination_by (fuel, 0, sizeOf e)

private theorem evalExprList_depth {prog : Program} {dm : DepthMap}
    (hok : checkDepthMap prog dm = true)
    (fuel : Nat) (heap heap' : Heap) (env : Env) (es : List Expr) (vs : List Val) (c : Cost) (limit : Nat)
    (hd : exprListWithinDepth dm limit es = true)
    (he : evalExprList prog fuel env es heap = .ok (vs, heap', c)) :
    c.maxStack ≤ limit := by
  cases es with
  | nil => simp [evalExprList] at he; rcases he with ⟨_, _, rfl⟩; exact Nat.zero_le _
  | cons e rest =>
    simp only [exprListWithinDepth, Bool.and_eq_true] at hd
    simp only [evalExprList] at he
    rcases evalM_bind_ok he with ⟨v, ha, ca, cbc, h1, hbc, rfl⟩
    rcases evalM_bind_ok hbc with ⟨vs', hb, cb, ck, h2, hk, rfl⟩
    simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk
    rcases hk with ⟨_, _, rfl⟩
    have ih1 := evalExpr_depth hok fuel heap ha env e v ca limit hd.1 h1
    have ih2 := evalExprList_depth hok fuel ha hb env rest vs' cb limit hd.2 h2
    exact seq_depth ih1 (seq_depth ih2 (Nat.zero_le _))
termination_by (fuel, 0, sizeOf es)

private theorem evalStmts_depth {prog : Program} {dm : DepthMap}
    (hok : checkDepthMap prog dm = true)
    (fuel : Nat) (heap heap' : Heap) (env : Env) (ss : List Stmt) (out : StmtOutcome) (c : Cost) (limit : Nat)
    (hd : stmtsWithinDepth dm limit ss = true)
    (he : evalStmts prog fuel env ss heap = .ok (out, heap', c)) :
    c.maxStack ≤ limit := by
  cases ss with
  | nil => simp [evalStmts] at he; rcases he with ⟨_, _, rfl⟩; exact Nat.zero_le _
  | cons s rest =>
    simp only [stmtsWithinDepth, Bool.and_eq_true] at hd
    simp only [evalStmts] at he
    rcases evalM_bind_ok he with ⟨sout, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalStmt_depth hok fuel heap ha env s sout ca limit hd.1 h1
    cases sout with
    | cont env' =>
      exact seq_depth ih1 (evalStmts_depth hok fuel ha heap' env' rest out ck limit hd.2 hk)
    | ret v =>
      simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk
      rcases hk with ⟨_, _, rfl⟩
      exact seq_depth ih1 (Nat.zero_le _)
termination_by (fuel, 0, sizeOf ss)

private theorem evalStmt_depth {prog : Program} {dm : DepthMap}
    (hok : checkDepthMap prog dm = true)
    (fuel : Nat) (heap heap' : Heap) (env : Env) (s : Stmt) (out : StmtOutcome) (c : Cost) (limit : Nat)
    (hd : stmtWithinDepth dm limit s = true)
    (he : evalStmt prog fuel env s heap = .ok (out, heap', c)) :
    c.maxStack ≤ limit := by
  cases s with
  | constDecl x e =>
    simp only [stmtWithinDepth] at hd
    simp only [evalStmt] at he
    rcases evalM_bind_ok he with ⟨ve, ha, ca, ck, h1, hk, rfl⟩
    simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk
    rcases hk with ⟨_, _, rfl⟩
    exact seq_depth (evalExpr_depth hok fuel heap ha env e ve ca limit hd h1) (Nat.zero_le _)
  | letDecl x e =>
    simp only [stmtWithinDepth] at hd
    simp only [evalStmt] at he
    rcases evalM_bind_ok he with ⟨ve, ha, ca, ck, h1, hk, rfl⟩
    simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk
    rcases hk with ⟨_, _, rfl⟩
    exact seq_depth (evalExpr_depth hok fuel heap ha env e ve ca limit hd h1) (Nat.zero_le _)
  | assign x e =>
    simp only [stmtWithinDepth] at hd
    simp only [evalStmt] at he
    rcases evalM_bind_ok he with ⟨ve, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalExpr_depth hok fuel heap ha env e ve ca limit hd h1
    cases hs : Env.set env x ve <;> simp [hs] at hk
    rcases hk with ⟨_, _, rfl⟩
    exact seq_depth ih1 (Nat.zero_le _)
  | bufSet bufE idxE valE =>
    simp only [stmtWithinDepth, Bool.and_eq_true] at hd
    simp only [evalStmt] at he
    rcases evalM_bind_ok he with ⟨bv, ha, ca, ck1, h1, hk1, rfl⟩
    have ih1 := evalExpr_depth hok fuel heap ha env bufE bv ca limit hd.1.1 h1
    cases bv <;> simp at hk1
    rcases evalM_bind_ok hk1 with ⟨iv, hb, cb, ck2, h2, hk2, rfl⟩
    have ih2 := evalExpr_depth hok fuel ha hb env idxE iv cb limit hd.1.2 h2
    cases iv <;> simp at hk2
    rcases evalM_bind_ok hk2 with ⟨vv, hc, cc, ck3, h3, hk3, rfl⟩
    have ih3 := evalExpr_depth hok fuel hb hc env valE vv cc limit hd.2 h3
    rename_i id idx
    cases hset : Heap.set hc id idx.toNat vv <;> simp [hset] at hk3
    rcases hk3 with ⟨_, _, rfl⟩
    exact seq_depth ih1 (seq_depth ih2 (seq_depth ih3 (by simp [Cost.seq, Cost.zero])))
  | ret e =>
    simp only [stmtWithinDepth] at hd
    simp only [evalStmt] at he
    rcases evalM_bind_ok he with ⟨ve, ha, ca, ck, h1, hk, rfl⟩
    simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk
    rcases hk with ⟨_, _, rfl⟩
    exact seq_depth (evalExpr_depth hok fuel heap ha env e ve ca limit hd h1) (Nat.zero_le _)
  | ifStmt cond thn els =>
    simp only [stmtWithinDepth, Bool.and_eq_true] at hd
    simp only [evalStmt] at he
    rcases evalM_bind_ok he with ⟨cv, ha, ca, ck, h1, hk, rfl⟩
    have ih1 := evalExpr_depth hok fuel heap ha env cond cv ca limit hd.1.1 h1
    cases cv with
    | bool b =>
      cases b with
      | true =>
        rcases evalM_bind_ok hk with ⟨tout, hb, cb, ck2, h2, hk2, rfl⟩
        have ih2 := evalStmts_depth hok fuel ha hb env thn tout cb limit hd.1.2 h2
        cases tout <;> (simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk2; rcases hk2 with ⟨_, _, rfl⟩) <;>
          exact seq_depth ih1 (seq_depth ih2 (Nat.zero_le _))
      | false =>
        rcases evalM_bind_ok hk with ⟨eout, hb, cb, ck2, h2, hk2, rfl⟩
        have ih2 := evalStmts_depth hok fuel ha hb env els eout cb limit hd.2 h2
        cases eout <;> (simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk2; rcases hk2 with ⟨_, _, rfl⟩) <;>
          exact seq_depth ih1 (seq_depth ih2 (Nat.zero_le _))
    | _ => simp at hk
  | whileStmt cond body =>
    simp only [stmtWithinDepth, Bool.and_eq_true] at hd
    cases fuel with
    | zero => simp [evalStmt] at he
    | succ fuel' =>
      simp only [evalStmt] at he
      rcases evalM_bind_ok he with ⟨cv, ha, ca, ck, h1, hk, rfl⟩
      have ih1 := evalExpr_depth hok fuel' heap ha env cond cv ca limit hd.1 h1
      cases cv with
      | bool b =>
        cases b with
        | false =>
          simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk
          rcases hk with ⟨_, _, rfl⟩
          exact seq_depth ih1 (Nat.zero_le _)
        | true =>
          rcases evalM_bind_ok hk with ⟨bout, hb, cb, ck2, h2, hk2, rfl⟩
          have ih2 := evalStmts_depth hok fuel' ha hb env body bout cb limit hd.2 h2
          cases bout with
          | ret v =>
            simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk2
            rcases hk2 with ⟨_, _, rfl⟩
            exact seq_depth ih1 (seq_depth ih2 (Nat.zero_le _))
          | cont env' =>
            have ih3 := evalStmt_depth hok fuel' hb heap' (Env.exitBlock env.length env')
              (.whileStmt cond body) out ck2 limit (by simp [stmtWithinDepth, hd.1, hd.2]) hk2
            exact seq_depth ih1 (seq_depth ih2 ih3)
      | _ => simp at hk
termination_by (fuel, 0, sizeOf s)

private theorem evalCall_depth {prog : Program} {dm : DepthMap}
    (hok : checkDepthMap prog dm = true)
    (fuel : Nat) (heap heap' : Heap) (fn : String) (args : List Val) (v : Val) (c : Cost) (limit : Nat)
    (hlook : dm.get fn = some limit)
    (he : evalCall prog fuel fn args heap = .ok (v, heap', c)) :
    c.maxStack ≤ limit := by
  have hmem := depthMap_get_mem hlook
  have hfn := List.all_eq_true.mp hok (fn, limit) hmem
  simp only [evalCall] at he
  cases hfind : prog.findFn fn with
  | none => simp [hfind] at hfn
  | some f =>
    simp only [hfind] at hfn he
    split at he
    · simp at he
    · rcases evalM_bind_ok he with ⟨bout, ha, ca, ck, hb, hk, rfl⟩
      have ih := evalStmts_depth hok fuel heap ha _ f.body bout ca limit hfn hb
      cases bout <;> (simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq] at hk; rcases hk with ⟨_, _, rfl⟩) <;>
        exact seq_depth ih (Nat.zero_le _)
termination_by (fuel, 1, 0)

end

/-- **Bounded Call-Stack Master Theorem (Levels 1 & 2):**
    If `checkDepthMap prog dm = true` and `dm.get fn = some limit`, then any
    execution of `fn` has `cost.maxStack ≤ limit` (regardless of loop count!). -/
theorem checkDepthMap_sound {prog : Program} {dm : DepthMap}
    (hok : checkDepthMap prog dm = true)
    {fn : String} {limit : Nat} (hlook : dm.get fn = some limit)
    {heap heap' : Heap} {args : List Val} {out : Val} {cost : Cost}
    (heval : EvalFnCost prog fn heap args out heap' cost) :
    cost.maxStack ≤ limit := by
  rcases heval with ⟨fuel, hf⟩
  exact evalCall_depth hok fuel heap heap' fn args out cost limit hlook hf

end MicroJS.Lib.ResourceBounds
