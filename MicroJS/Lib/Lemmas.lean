import MicroJS.TCB.Semantics

/-!
# MicroJS Semantic Lemmas (Untrusted Proof Support — Outside TCB)

Helper lemmas about `EvalM`, fuel monotonicity (with `Heap` and `Cost`),
environment manipulation (`Env.get`, `Env.set`, `Env.exitBlock`),
and `Heap` length preservation.
-/

namespace MicroJS.Lib

open MicroJS

/-! ### `EvalM` Combinator Lemmas -/

theorem evalM_bind_ok {α β : Type} {m : EvalM α} {f : α → EvalM β}
    {h h2 : Heap} {b : β} {c : Cost}
    (hbind : (Bind.bind m f) h = .ok (b, h2, c)) :
    ∃ a h1 c1 c2, m h = .ok (a, h1, c1) ∧ f a h1 = .ok (b, h2, c2) ∧ c = Cost.seq c1 c2 := by
  simp only [evalM_bind] at hbind
  cases hm : m h with
  | outOfFuel => simp [hm] at hbind
  | err _ => simp [hm] at hbind
  | ok r1 =>
    rcases r1 with ⟨a, h1, c1⟩
    simp only [hm] at hbind
    cases hf : f a h1 with
    | outOfFuel => simp [hf] at hbind
    | err _ => simp [hf] at hbind
    | ok r2 =>
      rcases r2 with ⟨b', h2', c2⟩
      simp only [hf, EvalResult.ok.injEq, Prod.mk.injEq] at hbind
      rcases hbind with ⟨rfl, rfl, rfl⟩
      exact ⟨a, h1, c1, c2, rfl, hf, rfl⟩

theorem evalM_bind_intro {α β : Type} {m : EvalM α} {f : α → EvalM β}
    {h h1 h2 : Heap} {a : α} {b : β} {c1 c2 : Cost}
    (hm : m h = .ok (a, h1, c1)) (hf : f a h1 = .ok (b, h2, c2)) :
    (Bind.bind m f) h = .ok (b, h2, Cost.seq c1 c2) := by
  simp [evalM_bind, hm, hf]

theorem evalM_withCallCost_ok {α : Type} {m : EvalM α} {h h1 : Heap} {a : α} {c : Cost}
    (hw : EvalM.withCallCost m h = .ok (a, h1, c)) :
    ∃ c1, m h = .ok (a, h1, c1) ∧ c = Cost.addCall c1 := by
  simp only [EvalM.withCallCost] at hw
  cases hm : m h with
  | outOfFuel => simp [hm] at hw
  | err _ => simp [hm] at hw
  | ok r =>
    rcases r with ⟨a', h1', c1⟩
    simp only [hm, EvalResult.ok.injEq, Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, rfl, rfl⟩
    exact ⟨c1, rfl, rfl⟩

/-! ### Fuel Monotonicity for MicroJS (with Heap & Cost) -/

mutual

theorem evalExpr_mono {prog : Program} {fuel₁ fuel₂ : Nat} {heap heap' : Heap}
    {env : Env} {e : Expr} {v : Val} {c : Cost}
    (hle : fuel₁ ≤ fuel₂) (h : evalExpr prog fuel₁ env e heap = .ok (v, heap', c)) :
    evalExpr prog fuel₂ env e heap = .ok (v, heap', c) := by
  cases e with
  | lit _ => simp only [evalExpr] at h ⊢; exact h
  | var _ => simp only [evalExpr] at h ⊢; exact h
  | array es =>
    simp only [evalExpr] at h ⊢
    rcases evalM_bind_ok h with ⟨vs, h1, c1, c2, hvs, hc, rfl⟩
    exact evalM_bind_intro (evalExprList_mono hle hvs) hc
  | field arr idx =>
    simp only [evalExpr] at h ⊢
    rcases evalM_bind_ok h with ⟨va, h1, c1, c2, harr, hk, rfl⟩
    exact evalM_bind_intro (evalExpr_mono hle harr) hk
  | unOp op e' =>
    simp only [evalExpr] at h ⊢
    rcases evalM_bind_ok h with ⟨v', h1, c1, c2, he', hk, rfl⟩
    exact evalM_bind_intro (evalExpr_mono hle he') hk
  | binOp op l r =>
    simp only [evalExpr] at h ⊢
    rcases evalM_bind_ok h with ⟨lv, h1, c1, c23, hl, h23, rfl⟩
    rcases evalM_bind_ok h23 with ⟨rv, h2, c2, c3, hr, hk, rfl⟩
    exact evalM_bind_intro (evalExpr_mono hle hl) (evalM_bind_intro (evalExpr_mono hle hr) hk)
  | and l r =>
    simp only [evalExpr] at h ⊢
    rcases evalM_bind_ok h with ⟨lv, h1, c1, c2, hl, hk, rfl⟩
    refine evalM_bind_intro (evalExpr_mono hle hl) ?_
    cases lv with
    | bool b =>
      cases b with
      | false => exact hk
      | true =>
        rcases evalM_bind_ok hk with ⟨rv, h2, c2a, c2b, hr, hk2, rfl⟩
        exact evalM_bind_intro (evalExpr_mono hle hr) hk2
    | _ => exact hk
  | or l r =>
    simp only [evalExpr] at h ⊢
    rcases evalM_bind_ok h with ⟨lv, h1, c1, c2, hl, hk, rfl⟩
    refine evalM_bind_intro (evalExpr_mono hle hl) ?_
    cases lv with
    | bool b =>
      cases b with
      | true => exact hk
      | false =>
        rcases evalM_bind_ok hk with ⟨rv, h2, c2a, c2b, hr, hk2, rfl⟩
        exact evalM_bind_intro (evalExpr_mono hle hr) hk2
    | _ => exact hk
  | ite cond t f =>
    simp only [evalExpr] at h ⊢
    rcases evalM_bind_ok h with ⟨cv, h1, c1, c2, hc, hk, rfl⟩
    refine evalM_bind_intro (evalExpr_mono hle hc) ?_
    cases cv with
    | bool b =>
      cases b with
      | true => exact evalExpr_mono hle hk
      | false => exact evalExpr_mono hle hk
    | _ => exact hk
  | call fn args =>
    cases fuel₁ with
    | zero => simp [evalExpr] at h
    | succ f₁ =>
      cases fuel₂ with
      | zero => omega
      | succ f₂ =>
        have hle' : f₁ ≤ f₂ := Nat.le_of_succ_le_succ hle
        simp only [evalExpr] at h ⊢
        rcases evalM_bind_ok h with ⟨argVals, h1, c1, c2, hargs, hcallw, rfl⟩
        rcases evalM_withCallCost_ok hcallw with ⟨cCall, hcall, rfl⟩
        refine evalM_bind_intro (evalExprList_mono hle' hargs) ?_
        simp [EvalM.withCallCost, evalCall_mono hle' hcall]
  | bufAllocU8 lenE =>
    simp only [evalExpr] at h ⊢
    rcases evalM_bind_ok h with ⟨lv, h1, c1, c2, hlen, hk, rfl⟩
    exact evalM_bind_intro (evalExpr_mono hle hlen) hk
  | bufAllocU32 lenE =>
    simp only [evalExpr] at h ⊢
    rcases evalM_bind_ok h with ⟨lv, h1, c1, c2, hlen, hk, rfl⟩
    exact evalM_bind_intro (evalExpr_mono hle hlen) hk
  | bufAllocF64 lenE =>
    simp only [evalExpr] at h ⊢
    rcases evalM_bind_ok h with ⟨lv, h1, c1, c2, hlen, hk, rfl⟩
    exact evalM_bind_intro (evalExpr_mono hle hlen) hk
  | bufGet bufE idxE =>
    simp only [evalExpr] at h ⊢
    rcases evalM_bind_ok h with ⟨bv, h1, c1, c2, hb, hk, rfl⟩
    refine evalM_bind_intro (evalExpr_mono hle hb) ?_
    cases bv with
    | buf id =>
      rcases evalM_bind_ok hk with ⟨iv, h2, c2a, c2b, hi, hk2, rfl⟩
      exact evalM_bind_intro (evalExpr_mono hle hi) hk2
    | _ => exact hk
  | bufLen bufE =>
    simp only [evalExpr] at h ⊢
    rcases evalM_bind_ok h with ⟨bv, h1, c1, c2, hb, hk, rfl⟩
    exact evalM_bind_intro (evalExpr_mono hle hb) hk
  | strGet strE idxE =>
    simp only [evalExpr] at h ⊢
    rcases evalM_bind_ok h with ⟨sv, h1, c1, c2, hs, hk, rfl⟩
    refine evalM_bind_intro (evalExpr_mono hle hs) ?_
    cases sv with
    | str us =>
      rcases evalM_bind_ok hk with ⟨iv, h2, c2a, c2b, hi, hk2, rfl⟩
      exact evalM_bind_intro (evalExpr_mono hle hi) hk2
    | _ => exact hk
  | strSlice strE loE hiE =>
    simp only [evalExpr] at h ⊢
    rcases evalM_bind_ok h with ⟨sv, h1, c1, c2, hs, hk, rfl⟩
    refine evalM_bind_intro (evalExpr_mono hle hs) ?_
    cases sv with
    | str us =>
      rcases evalM_bind_ok hk with ⟨lv, h2, c2a, c2b, hlo, hk2, rfl⟩
      refine evalM_bind_intro (evalExpr_mono hle hlo) ?_
      cases lv with
      | u32 lo =>
        rcases evalM_bind_ok hk2 with ⟨hv, h3, c3a, c3b, hhi, hk3, rfl⟩
        exact evalM_bind_intro (evalExpr_mono hle hhi) hk3
      | _ => exact hk2
    | _ => exact hk
termination_by (fuel₁, 0, sizeOf e)

theorem evalExprList_mono {prog : Program} {fuel₁ fuel₂ : Nat} {heap heap' : Heap}
    {env : Env} {es : List Expr} {vs : List Val} {c : Cost}
    (hle : fuel₁ ≤ fuel₂) (h : evalExprList prog fuel₁ env es heap = .ok (vs, heap', c)) :
    evalExprList prog fuel₂ env es heap = .ok (vs, heap', c) := by
  cases es with
  | nil => simp only [evalExprList] at h ⊢; exact h
  | cons e rest =>
    simp only [evalExprList] at h ⊢
    rcases evalM_bind_ok h with ⟨v, h1, c1, c23, he, h23, rfl⟩
    rcases evalM_bind_ok h23 with ⟨vs', h2, c2, c3, hrest, hk, rfl⟩
    exact evalM_bind_intro (evalExpr_mono hle he) (evalM_bind_intro (evalExprList_mono hle hrest) hk)
termination_by (fuel₁, 0, sizeOf es)

theorem evalStmts_mono {prog : Program} {fuel₁ fuel₂ : Nat} {heap heap' : Heap}
    {env : Env} {ss : List Stmt} {out : StmtOutcome} {c : Cost}
    (hle : fuel₁ ≤ fuel₂) (h : evalStmts prog fuel₁ env ss heap = .ok (out, heap', c)) :
    evalStmts prog fuel₂ env ss heap = .ok (out, heap', c) := by
  cases ss with
  | nil => simp only [evalStmts] at h ⊢; exact h
  | cons s rest =>
    simp only [evalStmts] at h ⊢
    rcases evalM_bind_ok h with ⟨sout, h1, c1, c2, hs, hk, rfl⟩
    refine evalM_bind_intro (evalStmt_mono hle hs) ?_
    cases sout with
    | cont env' => exact evalStmts_mono hle hk
    | ret v => exact hk
termination_by (fuel₁, 0, sizeOf ss)

theorem evalStmt_mono {prog : Program} {fuel₁ fuel₂ : Nat} {heap heap' : Heap}
    {env : Env} {s : Stmt} {out : StmtOutcome} {c : Cost}
    (hle : fuel₁ ≤ fuel₂) (h : evalStmt prog fuel₁ env s heap = .ok (out, heap', c)) :
    evalStmt prog fuel₂ env s heap = .ok (out, heap', c) := by
  cases s with
  | constDecl x e =>
    simp only [evalStmt] at h ⊢
    rcases evalM_bind_ok h with ⟨v, h1, c1, c2, he, hk, rfl⟩
    exact evalM_bind_intro (evalExpr_mono hle he) hk
  | letDecl x e =>
    simp only [evalStmt] at h ⊢
    rcases evalM_bind_ok h with ⟨v, h1, c1, c2, he, hk, rfl⟩
    exact evalM_bind_intro (evalExpr_mono hle he) hk
  | assign x e =>
    simp only [evalStmt] at h ⊢
    rcases evalM_bind_ok h with ⟨v, h1, c1, c2, he, hk, rfl⟩
    exact evalM_bind_intro (evalExpr_mono hle he) hk
  | bufSet bufE idxE valE =>
    simp only [evalStmt] at h ⊢
    rcases evalM_bind_ok h with ⟨bv, h1, c1, c2, hb, hk, rfl⟩
    refine evalM_bind_intro (evalExpr_mono hle hb) ?_
    cases bv with
    | buf id =>
      rcases evalM_bind_ok hk with ⟨iv, h2, c2a, c2b, hi, hk2, rfl⟩
      refine evalM_bind_intro (evalExpr_mono hle hi) ?_
      cases iv with
      | u32 idx =>
        rcases evalM_bind_ok hk2 with ⟨vv, h3, c3a, c3b, hv, hk3, rfl⟩
        exact evalM_bind_intro (evalExpr_mono hle hv) hk3
      | _ => exact hk2
    | _ => exact hk
  | ret e =>
    simp only [evalStmt] at h ⊢
    rcases evalM_bind_ok h with ⟨v, h1, c1, c2, he, hk, rfl⟩
    exact evalM_bind_intro (evalExpr_mono hle he) hk
  | ifStmt cond thn els =>
    simp only [evalStmt] at h ⊢
    rcases evalM_bind_ok h with ⟨cv, h1, c1, c2, hc, hk, rfl⟩
    refine evalM_bind_intro (evalExpr_mono hle hc) ?_
    cases cv with
    | bool b =>
      cases b with
      | true =>
        rcases evalM_bind_ok hk with ⟨tout, h2, c2a, c2b, hthn, hk2, rfl⟩
        exact evalM_bind_intro (evalStmts_mono hle hthn) hk2
      | false =>
        rcases evalM_bind_ok hk with ⟨eout, h2, c2a, c2b, hels, hk2, rfl⟩
        exact evalM_bind_intro (evalStmts_mono hle hels) hk2
    | _ => exact hk
  | whileStmt cond body =>
    cases fuel₁ with
    | zero => simp [evalStmt] at h
    | succ f₁ =>
      cases fuel₂ with
      | zero => omega
      | succ f₂ =>
        have hle' : f₁ ≤ f₂ := Nat.le_of_succ_le_succ hle
        simp only [evalStmt] at h ⊢
        rcases evalM_bind_ok h with ⟨cv, h1, c1, c2, hc, hk, rfl⟩
        refine evalM_bind_intro (evalExpr_mono hle' hc) ?_
        cases cv with
        | bool b =>
          cases b with
          | false => exact hk
          | true =>
            rcases evalM_bind_ok hk with ⟨bout, h2, c2a, c2b, hbody, hk2, rfl⟩
            refine evalM_bind_intro (evalStmts_mono hle' hbody) ?_
            cases bout with
            | cont env' => exact evalStmt_mono hle' hk2
            | ret v => exact hk2
        | _ => exact hk
termination_by (fuel₁, 0, sizeOf s)

theorem evalCall_mono {prog : Program} {fuel₁ fuel₂ : Nat} {heap heap' : Heap}
    {fn : String} {args : List Val} {v : Val} {c : Cost}
    (hle : fuel₁ ≤ fuel₂) (h : evalCall prog fuel₁ fn args heap = .ok (v, heap', c)) :
    evalCall prog fuel₂ fn args heap = .ok (v, heap', c) := by
  simp only [evalCall] at h ⊢
  cases hfind : prog.findFn fn with
  | none => simp [hfind] at h
  | some f =>
    simp only [hfind] at h ⊢
    split at h
    · simp [EvalM.err] at h
    · rename_i hlen
      simp only [hlen, Bool.false_eq_true, ↓reduceIte]
      rcases evalM_bind_ok h with ⟨bout, h1, c1, c2, hbody, hk, rfl⟩
      exact evalM_bind_intro (evalStmts_mono hle hbody) hk
termination_by (fuel₁, 1, 0)

end

/-! ### Environment & Heap Lemmas -/

theorem env_get_append_right {locals base : Env} {x : String}
    (hnot : ∀ p ∈ locals, p.1 ≠ x) :
    Env.get (locals ++ base) x = Env.get base x := by
  induction locals with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.cons_append, Env.get]
    have hne : hd.1 ≠ x := hnot hd (by simp)
    have hbeq : (hd.1 == x) = false := beq_false_of_ne hne
    rw [hbeq]
    exact ih (fun p hp => hnot p (by simp [hp]))

theorem env_set_append_right {locals base base' : Env} {x : String} {v : Val}
    (hnot : ∀ p ∈ locals, p.1 ≠ x)
    (hset : Env.set base x v = some base') :
    Env.set (locals ++ base) x v = some (locals ++ base') := by
  induction locals with
  | nil => exact hset
  | cons hd tl ih =>
    simp only [List.cons_append, Env.set]
    have hne : hd.1 ≠ x := hnot hd (by simp)
    have hbeq : (hd.1 == x) = false := beq_false_of_ne hne
    rw [hbeq, ih (fun p hp => hnot p (by simp [hp]))]
    rfl

theorem env_set_length {env env' : Env} {x : String} {v : Val}
    (h : Env.set env x v = some env') : env'.length = env.length := by
  induction env generalizing env' with
  | nil => simp [Env.set] at h
  | cons hd tl ih =>
    simp only [Env.set] at h
    split at h
    · cases h; simp
    · cases htl : Env.set tl x v with
      | none => simp [htl] at h
      | some tl' =>
        simp only [htl, Option.map_some, Option.some.injEq] at h
        cases h
        simp [ih htl]

theorem env_exitBlock_append {locals base : Env} :
    Env.exitBlock base.length (locals ++ base) = base := by
  simp [Env.exitBlock, List.length_append]

theorem heap_set_length {h h' : Heap} {id idx : Nat} {v : Val}
    (hs : Heap.set h id idx v = some h') : h'.length = h.length := by
  unfold Heap.set at hs
  cases hg : h[id]? with
  | none => simp [hg] at hs
  | some b =>
    cases b <;> cases v <;> simp [hg] at hs
    all_goals
      rcases hs with ⟨_, rfl⟩
      simp

end MicroJS.Lib
