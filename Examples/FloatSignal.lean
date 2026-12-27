import MicroJS

/-!
# Verified IEEE-754 `Float` & Level-2 Zero-Allocation `Float64Array` Signal Processor

Demonstrates floating-point and `Float64Array` support in `MicroJS`:
- `initF64Buf`: allocates a fixed-size `Float64Array` (`8 * len` bytes).
- `dotProductF64`: computes `∑_{i < n} a[i] * b[i]` directly over two
  `Float64Array`s with **0 heap allocations** and **0 stack depth**.
- `emaInPlaceF64`: runs an in-place exponential moving average from `inBuf`
  into `outBuf` with **0 heap allocations** and **0 stack depth**.
- `edgeConst`: exercises bit-exact IEEE-754 literal printing (`π`, `-0.0`,
  `Number.MIN_VALUE`, `Number.MAX_VALUE`, `+Infinity`, `NaN`, `0.1`).
-/

namespace Examples.FloatSignal

open MicroJS
open MicroJS.Lib
open MicroJS.Lib.ResourceBounds

/-! ### 1. Pure Lean Functional Specifications -/

/-- Pure Lean functional specification of dot product on two `List Float`s
    over indices `[i, n)`. -/
def dotProductSpec (xs ys : List Float) (i n : Nat) (acc : Float) : Float :=
  if _h : i < n then
    let a := xs[i]?.getD 0.0
    let b := ys[i]?.getD 0.0
    dotProductSpec xs ys (i + 1) n (acc + a * b)
  else acc
termination_by n - i

/-- Pure Lean functional specification of in-place EMA pass writing into `out`
    over indices `[i, n)`, returning `(finalEma, updatedOut)`. -/
def emaPassSpec (inp out : List Float) (i n : Nat) (alpha cur : Float) : Float × List Float :=
  if _h : i < n then
    let x := inp[i]?.getD 0.0
    let next := alpha * x + (1.0 - alpha) * cur
    emaPassSpec inp (out.set i next) (i + 1) n alpha next
  else (cur, out)
termination_by n - i

/-! ### 2. Verified Zero-Allocation `Float64Array` Module (`mjs_fn` DSL) -/

namespace FloatBufJS

def initF64BufFn : FnDef :=
  mjs_fn initF64Buf (len) {
    return bufAllocF64(len);
  }

def dotProductF64Fn : FnDef :=
  mjs_fn dotProductF64 (a, b, n) {
    let acc = 0.0;
    let i = u32(0);
    while (u32Lt(i, n)) {
      acc = f64Add(acc, f64Mul(bufGet(a, i), bufGet(b, i)));
      i = u32Add(i, u32(1));
    }
    return acc;
  }

def emaInPlaceF64Fn : FnDef :=
  mjs_fn emaInPlaceF64 (inBuf, outBuf, n, alpha, initVal) {
    const oneMinusA = f64Sub(1.0, alpha);
    let cur = initVal;
    let i = u32(0);
    while (u32Lt(i, n)) {
      const x = bufGet(inBuf, i);
      cur = f64Add(f64Mul(alpha, x), f64Mul(oneMinusA, cur));
      bufSet(outBuf, i, cur);
      i = u32Add(i, u32(1));
    }
    return cur;
  }

/-- Exercises bit-exact `printFloat` across IEEE-754 edge cases:
    `π`, `-0.0`, `Number.MIN_VALUE`, `Number.MAX_VALUE`, `+Infinity`, `NaN`, `0.1`. -/
def edgeConstFn : FnDef :=
  { name := "edgeConst"
    params := ["tag"]
    body := [
      .ifStmt (.binOp .eq (.var "tag") (.lit (.u32 0))) [.ret (.lit (.f64 3.141592653589793))] [
      .ifStmt (.binOp .eq (.var "tag") (.lit (.u32 1))) [.ret (.lit (.f64 (-0.0)))] [
      .ifStmt (.binOp .eq (.var "tag") (.lit (.u32 2))) [.ret (.lit (.f64 (Float.ofBits 0x0000000000000001)))] [
      .ifStmt (.binOp .eq (.var "tag") (.lit (.u32 3))) [.ret (.lit (.f64 (Float.ofBits 0x7fefffffffffffff)))] [
      .ifStmt (.binOp .eq (.var "tag") (.lit (.u32 4))) [.ret (.lit (.f64 (1.0 / 0.0)))] [
      .ifStmt (.binOp .eq (.var "tag") (.lit (.u32 5))) [.ret (.lit (.f64 (0.0 / 0.0)))] [
      .ret (.lit (.f64 0.1))]]]]]]
    ] }

def jsProg : Program :=
  [initF64BufFn, dotProductF64Fn, emaInPlaceF64Fn, edgeConstFn]

/-! #### Verified Zero-Allocation & Constant-Stack Resource Bounds -/

def hotFns : List String := ["dotProductF64", "emaInPlaceF64", "edgeConst"]

theorem hot_noAlloc_ok : closedNoAlloc jsProg hotFns = true := by
  simp [closedNoAlloc, hotFns, jsProg, initF64BufFn, dotProductF64Fn, emaInPlaceF64Fn, edgeConstFn,
        Program.findFn, stmtsNoAlloc, stmtNoAlloc, exprNoAlloc, binOpNoAlloc]

theorem dotProductF64_zero_alloc
    {heap heap' : Heap} {args : List Val} {out : Val} {cost : Cost}
    (heval : EvalFnCost jsProg "dotProductF64" heap args out heap' cost) :
    cost.allocWords = 0 ∧ cost.allocBytes = 0 ∧ heap'.length = heap.length :=
  closedNoAlloc_sound hot_noAlloc_ok (by simp [hotFns]) heval

theorem emaInPlaceF64_zero_alloc
    {heap heap' : Heap} {args : List Val} {out : Val} {cost : Cost}
    (heval : EvalFnCost jsProg "emaInPlaceF64" heap args out heap' cost) :
    cost.allocWords = 0 ∧ cost.allocBytes = 0 ∧ heap'.length = heap.length :=
  closedNoAlloc_sound hot_noAlloc_ok (by simp [hotFns]) heval

def depthMap : DepthMap :=
  [("initF64Buf", 0), ("dotProductF64", 0), ("emaInPlaceF64", 0), ("edgeConst", 0)]

theorem depthMap_ok : checkDepthMap jsProg depthMap = true := by
  simp [checkDepthMap, depthMap, jsProg, initF64BufFn, dotProductF64Fn, emaInPlaceF64Fn, edgeConstFn,
        Program.findFn, stmtsWithinDepth, stmtWithinDepth, exprWithinDepth]

theorem dotProductF64_stack_zero
    {heap heap' : Heap} {args : List Val} {out : Val} {cost : Cost}
    (heval : EvalFnCost jsProg "dotProductF64" heap args out heap' cost) :
    cost.maxStack ≤ 0 :=
  checkDepthMap_sound depthMap_ok rfl heval

theorem emaInPlaceF64_stack_zero
    {heap heap' : Heap} {args : List Val} {out : Val} {cost : Cost}
    (heval : EvalFnCost jsProg "emaInPlaceF64" heap args out heap' cost) :
    cost.maxStack ≤ 0 :=
  checkDepthMap_sound depthMap_ok rfl heval

/-! #### Functional Correctness Proofs (Using `MicroJS/Lib/ProofRules`) -/

private theorem u32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u32_add_one_toNat {i n : UInt32} (h : i.toNat < n.toNat) :
    (i + 1).toNat = i.toNat + 1 := by
  have hlt : i.toNat + 1 < UInt32.size := by have := n.toBitVec.isLt; exact Nat.lt_of_le_of_lt h this
  change (i.toNat + 1) % UInt32.size = i.toNat + 1
  exact Nat.mod_eq_of_lt hlt

theorem initF64Buf_correct (h : Heap) (len : UInt32) :
    EvalFnCost jsProg "initF64Buf" h [.u32 len]
      (.buf h.length) (h ++ [.f64 (List.replicate len.toNat 0.0)])
      { allocWords := 0, allocBytes := 8 * len.toNat, maxStack := 0 } := by
  refine ⟨1, ?_⟩
  simp [evalCall, Program.findFn, jsProg, initF64BufFn, evalStmts, evalStmt, evalExpr,
        Env.get, Heap.alloc, Cost.zero, Cost.seq]

theorem dotProductF64_correct
    (h : Heap) (idA idB : Nat) (xs ys : List Float) (n : UInt32)
    (hA : h[idA]? = some (.f64 xs)) (hB : h[idB]? = some (.f64 ys))
    (hLenA : n.toNat ≤ xs.length) (hLenB : n.toNat ≤ ys.length) :
    ∃ cost, EvalFnCost jsProg "dotProductF64" h [.buf idA, .buf idB, .u32 n]
      (.f64 (dotProductSpec xs ys 0 n.toNat 0.0)) h cost := by
  apply callRel_of_body (f := dotProductF64Fn) rfl rfl
  apply stmtsRel_cons_cont (stmtRel_letDecl exprRel_lit)
  apply stmtsRel_cons_cont (stmtRel_letDecl exprRel_lit)
  let Inv : Env → Heap → Prop := fun env heap =>
    heap = h ∧
    ∃ (i : UInt32) (acc : Float), i.toNat ≤ n.toNat ∧
      dotProductSpec xs ys i.toNat n.toNat acc = dotProductSpec xs ys 0 n.toNat 0.0 ∧
      env = [("i", .u32 i), ("acc", .f64 acc), ("n", .u32 n), ("b", .buf idB), ("a", .buf idA)]
  let meas : Env → Heap → Nat := fun env _ =>
    match Env.get env "i" with
    | some (.u32 i) => n.toNat - i.toNat
    | _ => 0
  have hloop : ∃ env_f heap_f,
      StmtRel jsProg h
        [("i", .u32 0), ("acc", .f64 0.0), ("n", .u32 n), ("b", .buf idB), ("a", .buf idA)]
        (mjs_stmt(while (u32Lt(i, n)) {
          acc = f64Add(acc, f64Mul(bufGet(a, i), bufGet(b, i)));
          i = u32Add(i, u32(1));
        }))
        (.cont env_f) heap_f ∧
      Inv env_f heap_f ∧
      ExprRel jsProg heap_f env_f (mjs_expr(u32Lt(i, n))) (.bool false) heap_f := by
    apply stmtRel_whileStmt Inv meas
    · exact ⟨rfl, 0, 0.0, Nat.zero_le _, rfl, rfl⟩
    · intro env heap hinv
      rcases hinv with ⟨hheap, i, acc, hle, hspec, rfl⟩
      subst hheap
      by_cases hiLt : i.toNat < n.toNat
      · right
        have hiLtU : i < n := hiLt
        have hiA : i.toNat < xs.length := by omega
        have hiB : i.toNat < ys.length := by omega
        have h1 : (i + 1).toNat = i.toNat + 1 := u32_add_one_toNat hiLt
        have hgetA : Heap.get heap idA i.toNat = some (.f64 xs[i.toNat]) := by
          simp [Heap.get, hA, hiA]
        have hgetB : Heap.get heap idB i.toNat = some (.f64 ys[i.toNat]) := by
          simp [Heap.get, hB, hiB]
        let acc' := acc + xs[i.toNat] * ys[i.toNat]
        refine ⟨[("i", .u32 (i + 1)), ("acc", .f64 acc'), ("n", .u32 n), ("b", .buf idB), ("a", .buf idA)],
                heap, ?_, ?_, ?_, ?_⟩
        · have hdec : decide (i < n) = true := decide_eq_true hiLtU
          rw [← hdec]
          exact exprRel_u32Lt (exprRel_var rfl) (exprRel_var rfl)
        · apply stmtsRel_cons_cont
          · exact stmtRel_assign
              (exprRel_f64Add (exprRel_var rfl)
                (exprRel_f64Mul
                  (exprRel_bufGet (exprRel_var rfl) (exprRel_var rfl) hgetA)
                  (exprRel_bufGet (exprRel_var rfl) (exprRel_var rfl) hgetB))) rfl
          · apply stmtsRel_singleton
            exact stmtRel_assign (exprRel_u32Add (exprRel_var rfl) exprRel_lit) rfl
        · simp only [Env.exitBlock, List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero]
          refine ⟨rfl, i + 1, acc', by omega, ?_, rfl⟩
          rw [← hspec]
          conv => rhs; unfold dotProductSpec
          simp [hiLt, hiA, hiB, h1, acc']
        · simp only [meas, Env.exitBlock, List.length_cons, List.length_nil, Nat.sub_self,
                     List.drop_zero, env_get_cons_eq]
          omega
      · left
        have hnotU : ¬(i < n) := hiLt
        have hdec : decide (i < n) = false := decide_eq_false hnotU
        rw [← hdec]
        exact exprRel_u32Lt (exprRel_var rfl) (exprRel_var rfl)
  rcases hloop with ⟨env_f, heap_f, hwhile, ⟨hheap, i, acc, hle, hspec, rfl⟩, hdone⟩
  subst hheap
  have hin : i.toNat = n.toNat := by
    rcases hdone with ⟨f, c, hf⟩
    simp [evalExpr, evalBinOp, Env.get] at hf
    have : n.toNat ≤ i.toNat := hf.1
    omega
  have hacc : acc = dotProductSpec xs ys 0 n.toNat 0.0 := by
    rw [← hspec, hin]
    unfold dotProductSpec
    simp
  subst hacc
  apply stmtsRel_cons_cont hwhile
  apply stmtsRel_singleton
  exact stmtRel_ret (exprRel_var rfl)

theorem emaInPlaceF64_correct
    (h : Heap) (idIn idOut : Nat) (hne : idIn ≠ idOut)
    (inp out : List Float) (n : UInt32) (alpha initVal : Float)
    (hIn : h[idIn]? = some (.f64 inp)) (hOut : h[idOut]? = some (.f64 out))
    (hLenIn : n.toNat ≤ inp.length) (hLenOut : n.toNat ≤ out.length) :
    let res := emaPassSpec inp out 0 n.toNat alpha initVal
    ∃ cost, EvalFnCost jsProg "emaInPlaceF64" h
      [.buf idIn, .buf idOut, .u32 n, .f64 alpha, .f64 initVal]
      (.f64 res.1) (List.set h idOut (.f64 res.2)) cost := by
  have hidOutLt : idOut < h.length := by
    cases Nat.lt_or_ge idOut h.length with
    | inl hlt => exact hlt
    | inr hge => rw [List.getElem?_eq_none hge] at hOut; cases hOut
  apply callRel_of_body (f := emaInPlaceF64Fn) rfl rfl
  apply stmtsRel_cons_cont (stmtRel_constDecl (exprRel_f64Sub exprRel_lit (exprRel_var rfl)))
  apply stmtsRel_cons_cont (stmtRel_letDecl (exprRel_var rfl))
  apply stmtsRel_cons_cont (stmtRel_letDecl exprRel_lit)
  let Inv : Env → Heap → Prop := fun env heap =>
    ∃ (i : UInt32) (cur : Float) (outCur : List Float),
      i.toNat ≤ n.toNat ∧
      outCur.length = out.length ∧
      heap = List.set h idOut (.f64 outCur) ∧
      emaPassSpec inp outCur i.toNat n.toNat alpha cur =
        emaPassSpec inp out 0 n.toNat alpha initVal ∧
      env = [("i", .u32 i), ("cur", .f64 cur), ("oneMinusA", .f64 (1.0 - alpha)),
             ("initVal", .f64 initVal), ("alpha", .f64 alpha), ("n", .u32 n),
             ("outBuf", .buf idOut), ("inBuf", .buf idIn)]
  let meas : Env → Heap → Nat := fun env _ =>
    match Env.get env "i" with
    | some (.u32 i) => n.toNat - i.toNat
    | _ => 0
  have hinitHeap : h = List.set h idOut (.f64 out) := by
    have : h[idOut] = .f64 out := by
      have := List.getElem?_eq_getElem hidOutLt
      rw [this] at hOut
      exact Option.some.inj hOut
    rw [← this, List.set_getElem_self]
  have hloop : ∃ env_f heap_f,
      StmtRel jsProg h
        [("i", .u32 0), ("cur", .f64 initVal), ("oneMinusA", .f64 (1.0 - alpha)),
         ("initVal", .f64 initVal), ("alpha", .f64 alpha), ("n", .u32 n),
         ("outBuf", .buf idOut), ("inBuf", .buf idIn)]
        (mjs_stmt(while (u32Lt(i, n)) {
          const x = bufGet(inBuf, i);
          cur = f64Add(f64Mul(alpha, x), f64Mul(oneMinusA, cur));
          bufSet(outBuf, i, cur);
          i = u32Add(i, u32(1));
        }))
        (.cont env_f) heap_f ∧
      Inv env_f heap_f ∧
      ExprRel jsProg heap_f env_f (mjs_expr(u32Lt(i, n))) (.bool false) heap_f := by
    apply stmtRel_whileStmt Inv meas
    · exact ⟨0, initVal, out, Nat.zero_le _, rfl, hinitHeap, rfl, rfl⟩
    · intro env heap hinv
      rcases hinv with ⟨i, cur, outCur, hle, hlenCur, rfl, hspec, rfl⟩
      by_cases hiLt : i.toNat < n.toNat
      · right
        have hiLtU : i < n := hiLt
        have hiIn : i.toNat < inp.length := by omega
        have hiOut : i.toNat < outCur.length := by omega
        have h1 : (i + 1).toNat = i.toNat + 1 := u32_add_one_toNat hiLt
        have hgetIn : Heap.get (List.set h idOut (.f64 outCur)) idIn i.toNat =
            some (.f64 inp[i.toNat]) := by
          simp [Heap.get, List.getElem?_set_ne (Ne.symm hne), hIn, hiIn]
        let nextCur := alpha * inp[i.toNat] + (1.0 - alpha) * cur
        let outNext := outCur.set i.toNat nextCur
        have hsetOut : Heap.set (List.set h idOut (.f64 outCur)) idOut i.toNat (.f64 nextCur) =
            some (List.set h idOut (.f64 outNext)) := by
          simp [Heap.set, List.getElem?_set_self hidOutLt, hiOut, outNext, List.set_set]
        refine ⟨[("x", .f64 inp[i.toNat]), ("i", .u32 (i + 1)), ("cur", .f64 nextCur),
                 ("oneMinusA", .f64 (1.0 - alpha)), ("initVal", .f64 initVal),
                 ("alpha", .f64 alpha), ("n", .u32 n),
                 ("outBuf", .buf idOut), ("inBuf", .buf idIn)],
                List.set h idOut (.f64 outNext), ?_, ?_, ?_, ?_⟩
        · have hdec : decide (i < n) = true := decide_eq_true hiLtU
          rw [← hdec]
          exact exprRel_u32Lt (exprRel_var rfl) (exprRel_var rfl)
        · apply stmtsRel_cons_cont
          · exact stmtRel_constDecl (exprRel_bufGet (exprRel_var rfl) (exprRel_var rfl) hgetIn)
          · apply stmtsRel_cons_cont
            · exact stmtRel_assign
                (exprRel_f64Add
                  (exprRel_f64Mul (exprRel_var rfl) (exprRel_var rfl))
                  (exprRel_f64Mul (exprRel_var rfl) (exprRel_var rfl))) rfl
            · apply stmtsRel_cons_cont
              · exact stmtRel_bufSet (exprRel_var rfl) (exprRel_var rfl) (exprRel_var rfl) hsetOut
              · apply stmtsRel_singleton
                exact stmtRel_assign (exprRel_u32Add (exprRel_var rfl) exprRel_lit) rfl
        · simp only [Env.exitBlock, List.length_cons, List.length_nil, Nat.add_sub_cancel_left,
                     List.drop_succ_cons, List.drop_zero]
          refine ⟨i + 1, nextCur, outNext, by omega, by simp [outNext, hlenCur], rfl, ?_, rfl⟩
          rw [← hspec]
          conv => rhs; unfold emaPassSpec
          simp [hiLt, hiIn, h1, nextCur, outNext]
        · simp only [meas, Env.exitBlock, List.length_cons, List.length_nil,
                     Nat.add_sub_cancel_left, List.drop_succ_cons, List.drop_zero, env_get_cons_eq]
          omega
      · left
        have hnotU : ¬(i < n) := hiLt
        have hdec : decide (i < n) = false := decide_eq_false hnotU
        rw [← hdec]
        exact exprRel_u32Lt (exprRel_var rfl) (exprRel_var rfl)
  rcases hloop with ⟨env_f, heap_f, hwhile, ⟨i, cur, outCur, hle, hlenCur, hheap, hspec, rfl⟩, hdone⟩
  subst hheap
  have hin : i.toNat = n.toNat := by
    rcases hdone with ⟨f, c, hf⟩
    simp [evalExpr, evalBinOp, Env.get] at hf
    have : n.toNat ≤ i.toNat := hf.1
    omega
  have hres : (cur, outCur) = emaPassSpec inp out 0 n.toNat alpha initVal := by
    rw [← hspec, hin]
    unfold emaPassSpec
    simp
  have hcur : cur = (emaPassSpec inp out 0 n.toNat alpha initVal).1 := congrArg Prod.fst hres
  have hout : outCur = (emaPassSpec inp out 0 n.toNat alpha initVal).2 := congrArg Prod.snd hres
  rw [← hcur, ← hout]
  apply stmtsRel_cons_cont hwhile
  apply stmtsRel_singleton
  exact stmtRel_ret (exprRel_var rfl)

#print axioms initF64Buf_correct
#print axioms dotProductF64_correct
#print axioms dotProductF64_zero_alloc
#print axioms dotProductF64_stack_zero
#print axioms emaInPlaceF64_correct
#print axioms emaInPlaceF64_zero_alloc
#print axioms emaInPlaceF64_stack_zero

end FloatBufJS

end Examples.FloatSignal
