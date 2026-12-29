import MicroJS.TCB.Semantics
import MicroJS.Lib.Lemmas

/-!
# Compositional Proof Rules & Heap/Env Lemmas for `MicroJS` (Outside TCB)

Fuel- and cost-hiding compositional rules directly on `MicroJS` (`ExprRel`,
`StmtRel`, `StmtsRel`, `CallRel`), plus `Heap` read-after-write / framing
lemmas and `Env` lookup/update lemmas.

Designed so refinement proofs (human- or LLM-written) can step through
statements one at a time, isolate `while` loops behind invariants + measures,
and compose already-verified helper calls without unfolding `evalStmts` or
managing `fuel` manually.
-/

namespace MicroJS

open MicroJS.Lib

/-! ### 1. `Env` Lemmas -/

@[simp]
theorem env_get_cons_eq (x : String) (v : Val) (env : Env) :
    Env.get ((x, v) :: env) x = some v := by
  simp [Env.get]

@[simp]
theorem env_get_cons_ne {x y : String} (hne : x ≠ y) (v : Val) (env : Env) :
    Env.get ((x, v) :: env) y = Env.get env y := by
  simp [Env.get, beq_false_of_ne hne]

@[simp]
theorem env_set_cons_eq (x : String) (v v' : Val) (env : Env) :
    Env.set ((x, v) :: env) x v' = some ((x, v') :: env) := by
  simp [Env.set]

theorem env_set_cons_ne {x y : String} (hne : x ≠ y) (v v' : Val) (env : Env) :
    Env.set ((x, v) :: env) y v' = (Env.set env y v').map ((x, v) :: ·) := by
  simp [Env.set, beq_false_of_ne hne]

theorem env_get_set_eq {env env' : Env} {x : String} {v : Val}
    (h : Env.set env x v = some env') :
    Env.get env' x = some v := by
  induction env generalizing env' with
  | nil => simp [Env.set] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, kv⟩
    simp only [Env.set] at h
    by_cases hk : k = x
    · subst hk
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [Env.get]
    · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte] at h
      cases htl : Env.set tl x v with
      | none => simp [htl] at h
      | some tl' =>
        simp only [htl, Option.map_some, Option.some.injEq] at h
        subst h
        simp [Env.get, beq_false_of_ne hk, ih htl]

theorem env_get_set_ne {env env' : Env} {x y : String} {v : Val}
    (h : Env.set env x v = some env') (hne : y ≠ x) :
    Env.get env' y = Env.get env y := by
  induction env generalizing env' with
  | nil => simp [Env.set] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, kv⟩
    simp only [Env.set] at h
    by_cases hk : k = x
    · subst hk
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hne' : k ≠ y := Ne.symm hne
      simp [Env.get, beq_false_of_ne hne']
    · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte] at h
      cases htl : Env.set tl x v with
      | none => simp [htl] at h
      | some tl' =>
        simp only [htl, Option.map_some, Option.some.injEq] at h
        subst h
        by_cases hky : k = y
        · subst hky; simp [Env.get]
        · simp [Env.get, beq_false_of_ne hky, ih htl]

@[simp]
theorem env_exitBlock_self (env : Env) :
    Env.exitBlock env.length env = env := by
  simp [Env.exitBlock]

theorem env_exitBlock_cons {outerLen : Nat} {p : String × Val} {env : Env}
    (hle : outerLen ≤ env.length) :
    Env.exitBlock outerLen (p :: env) = Env.exitBlock outerLen env := by
  simp only [Env.exitBlock, List.length_cons]
  have hsub : env.length + 1 - outerLen = (env.length - outerLen) + 1 := by omega
  rw [hsub, List.drop_succ_cons]

/-! ### 2. `Heap` Read-After-Write & Framing Lemmas -/

@[simp]
theorem heap_alloc_fst (h : Heap) (b : Buf) : (Heap.alloc h b).1 = h.length := rfl

@[simp]
theorem heap_alloc_snd (h : Heap) (b : Buf) : (Heap.alloc h b).2 = h ++ [b] := rfl

private theorem lt_length_of_getElem?_eq_some {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : i < xs.length := by
  cases Nat.lt_or_ge i xs.length with
  | inl hlt => exact hlt
  | inr hge => rw [List.getElem?_eq_none hge] at h; cases h

theorem heap_get_set_u32_eq {h h' : Heap} {id idx : Nat} {data : List UInt32} {v : UInt32}
    (hbuf : h[id]? = some (.u32 data))
    (hlt : idx < data.length)
    (hset : Heap.set h id idx (.u32 v) = some h') :
    Heap.get h' id idx = some (.u32 v) := by
  have hid : id < h.length := lt_length_of_getElem?_eq_some hbuf
  simp only [Heap.set, hbuf, hlt, ↓reduceIte, Option.some.injEq] at hset
  subst hset
  simp [Heap.get, List.getElem?_set_self hid, List.getElem?_set_self hlt]

theorem heap_get_set_u8_eq {h h' : Heap} {id idx : Nat} {data : List UInt8} {v : UInt32}
    (hbuf : h[id]? = some (.u8 data))
    (hlt : idx < data.length)
    (hset : Heap.set h id idx (.u32 v) = some h') :
    Heap.get h' id idx = some (.u32 v.toUInt8.toUInt32) := by
  have hid : id < h.length := lt_length_of_getElem?_eq_some hbuf
  simp only [Heap.set, hbuf, hlt, ↓reduceIte, Option.some.injEq] at hset
  subst hset
  simp [Heap.get, List.getElem?_set_self hid, List.getElem?_set_self hlt]

theorem heap_get_set_f64_eq {h h' : Heap} {id idx : Nat} {data : List Float} {v : Float}
    (hbuf : h[id]? = some (.f64 data))
    (hlt : idx < data.length)
    (hset : Heap.set h id idx (.f64 v) = some h') :
    Heap.get h' id idx = some (.f64 v) := by
  have hid : id < h.length := lt_length_of_getElem?_eq_some hbuf
  simp only [Heap.set, hbuf, hlt, ↓reduceIte, Option.some.injEq] at hset
  subst hset
  simp [Heap.get, List.getElem?_set_self hid, List.getElem?_set_self hlt]

theorem heap_get_set_ne_id {h h' : Heap} {id id' idx idx' : Nat} {v : Val}
    (hset : Heap.set h id idx v = some h') (hne : id' ≠ id) :
    Heap.get h' id' idx' = Heap.get h id' idx' := by
  unfold Heap.set at hset
  cases hbuf : h[id]? with
  | none => simp [hbuf] at hset
  | some b =>
    cases b <;> cases v <;> simp only [hbuf] at hset <;> try cases hset
    all_goals
      split at hset
      · cases hset; simp [Heap.get, List.getElem?_set_ne (Ne.symm hne)]
      · cases hset

theorem heap_get_set_ne_idx {h h' : Heap} {id idx idx' : Nat} {v : Val}
    (hset : Heap.set h id idx v = some h') (hne : idx' ≠ idx) :
    Heap.get h' id idx' = Heap.get h id idx' := by
  unfold Heap.set at hset
  cases hbuf : h[id]? with
  | none => simp [hbuf] at hset
  | some b =>
    have hid : id < h.length := lt_length_of_getElem?_eq_some hbuf
    cases b <;> cases v <;> simp only [hbuf] at hset <;> try cases hset
    all_goals
      split at hset
      · cases hset; simp [Heap.get, hbuf, List.getElem?_set_self hid, List.getElem?_set_ne (Ne.symm hne)]
      · cases hset

theorem heap_bufLen_set {h h' : Heap} {id id' idx : Nat} {v : Val}
    (hset : Heap.set h id idx v = some h') :
    Heap.bufLen h' id' = Heap.bufLen h id' := by
  unfold Heap.set at hset
  cases hbuf : h[id]? with
  | none => simp [hbuf] at hset
  | some b =>
    have hid : id < h.length := lt_length_of_getElem?_eq_some hbuf
    cases b <;> cases v <;> simp only [hbuf] at hset <;> try cases hset
    all_goals
      split at hset
      · cases hset
        by_cases heq : id' = id
        · subst heq; simp [Heap.bufLen, hbuf, List.getElem?_set_self hid]
        · simp [Heap.bufLen, List.getElem?_set_ne (Ne.symm heq)]
      · cases hset

theorem heap_get_alloc_lt {h : Heap} {b : Buf} {id idx : Nat}
    (hlt : id < h.length) :
    Heap.get (Heap.alloc h b).2 id idx = Heap.get h id idx := by
  simp [Heap.alloc, Heap.get, List.getElem?_append_left hlt]

theorem heap_bufLen_alloc_lt {h : Heap} {b : Buf} {id : Nat}
    (hlt : id < h.length) :
    Heap.bufLen (Heap.alloc h b).2 id = Heap.bufLen h id := by
  simp [Heap.alloc, Heap.bufLen, List.getElem?_append_left hlt]

theorem heap_bufLen_alloc_u32_eq (h : Heap) (data : List UInt32) :
    Heap.bufLen (Heap.alloc h (.u32 data)).2 h.length = some (UInt32.ofNat data.length) := by
  simp [Heap.alloc, Heap.bufLen]

theorem heap_bufLen_alloc_u8_eq (h : Heap) (data : List UInt8) :
    Heap.bufLen (Heap.alloc h (.u8 data)).2 h.length = some (UInt32.ofNat data.length) := by
  simp [Heap.alloc, Heap.bufLen]

theorem heap_bufLen_alloc_f64_eq (h : Heap) (data : List Float) :
    Heap.bufLen (Heap.alloc h (.f64 data)).2 h.length = some (UInt32.ofNat data.length) := by
  simp [Heap.alloc, Heap.bufLen]

theorem heap_get_alloc_u32_eq (h : Heap) (data : List UInt32) (idx : Nat) :
    Heap.get (Heap.alloc h (.u32 data)).2 h.length idx = (data[idx]?).map .u32 := by
  simp [Heap.alloc, Heap.get]

theorem heap_get_alloc_u8_eq (h : Heap) (data : List UInt8) (idx : Nat) :
    Heap.get (Heap.alloc h (.u8 data)).2 h.length idx = (data[idx]?).map (fun b => .u32 b.toUInt32) := by
  simp [Heap.alloc, Heap.get]

theorem heap_get_alloc_f64_eq (h : Heap) (data : List Float) (idx : Nat) :
    Heap.get (Heap.alloc h (.f64 data)).2 h.length idx = (data[idx]?).map .f64 := by
  simp [Heap.alloc, Heap.get]

/-! ### 3. Fuel- & Cost-Hiding Evaluation Relations -/

/-- Fuel- and cost-hiding expression evaluation: `e` evaluates in `(heap, env)`
    to `v` with resulting heap `heap'`. -/
def ExprRel (prog : Program) (heap : Heap) (env : Env) (e : Expr) (v : Val) (heap' : Heap) : Prop :=
  ∃ fuel cost, evalExpr prog fuel env e heap = .ok (v, heap', cost)

/-- Fuel- and cost-hiding expression-list evaluation. -/
def ExprListRel (prog : Program) (heap : Heap) (env : Env) (es : List Expr)
    (vs : List Val) (heap' : Heap) : Prop :=
  ∃ fuel cost, evalExprList prog fuel env es heap = .ok (vs, heap', cost)

/-- Fuel- and cost-hiding single-statement evaluation. -/
def StmtRel (prog : Program) (heap : Heap) (env : Env) (s : Stmt)
    (out : StmtOutcome) (heap' : Heap) : Prop :=
  ∃ fuel cost, evalStmt prog fuel env s heap = .ok (out, heap', cost)

/-- Fuel- and cost-hiding statement-list evaluation. -/
def StmtsRel (prog : Program) (heap : Heap) (env : Env) (ss : List Stmt)
    (out : StmtOutcome) (heap' : Heap) : Prop :=
  ∃ fuel cost, evalStmts prog fuel env ss heap = .ok (out, heap', cost)

/-- Cost-hiding function-call evaluation (wraps `EvalFnCost`). -/
def CallRel (prog : Program) (heap : Heap) (fn : String) (args : List Val)
    (v : Val) (heap' : Heap) : Prop :=
  ∃ cost, EvalFnCost prog fn heap args v heap' cost

/-! ### 4. Top-Level Function Call Bridges -/

theorem evalFn_of_callRel {prog : Program} {fn : String} {args : List Val} {out : Val}
    (h : CallRel prog [] fn args out []) :
    EvalFn prog fn args out :=
  h

theorem callRel_of_evalFn {prog : Program} {fn : String} {args : List Val} {out : Val}
    (h : EvalFn prog fn args out) :
    CallRel prog [] fn args out [] :=
  h

theorem callRel_of_body {prog : Program} {heap heap' : Heap} {fn : String} {f : FnDef}
    {args : List Val} {out : Val}
    (hfind : prog.findFn fn = some f)
    (hlen : f.params.length = args.length)
    (hbody : StmtsRel prog heap (f.params.zip args).reverse f.body (.ret out) heap') :
    CallRel prog heap fn args out heap' := by
  rcases hbody with ⟨fuel, cost, hf⟩
  exact ⟨_, fuel, by simp [evalCall, hfind, hlen, hf]; rfl⟩

theorem callRel_of_body_cont {prog : Program} {heap heap' : Heap} {fn : String} {f : FnDef}
    {args : List Val} {env' : Env}
    (hfind : prog.findFn fn = some f)
    (hlen : f.params.length = args.length)
    (hbody : StmtsRel prog heap (f.params.zip args).reverse f.body (.cont env') heap') :
    CallRel prog heap fn args .null heap' := by
  rcases hbody with ⟨fuel, cost, hf⟩
  exact ⟨_, fuel, by simp [evalCall, hfind, hlen, hf]; rfl⟩

/-! ### 5. Compositional Expression Rules -/

theorem exprRel_lit {prog : Program} {heap : Heap} {env : Env} {v : Val} :
    ExprRel prog heap env (.lit v) v heap :=
  ⟨0, Cost.zero, by simp [evalExpr]⟩

theorem exprRel_var {prog : Program} {heap : Heap} {env : Env} {x : String} {v : Val}
    (h : Env.get env x = some v) :
    ExprRel prog heap env (.var x) v heap :=
  ⟨0, Cost.zero, by simp [evalExpr, h]⟩

theorem exprListRel_nil {prog : Program} {heap : Heap} {env : Env} :
    ExprListRel prog heap env [] [] heap :=
  ⟨0, Cost.zero, by simp [evalExprList]⟩

theorem exprListRel_cons {prog : Program} {h0 h1 h2 : Heap} {env : Env}
    {e : Expr} {es : List Expr} {v : Val} {vs : List Val}
    (he : ExprRel prog h0 env e v h1)
    (hes : ExprListRel prog h1 env es vs h2) :
    ExprListRel prog h0 env (e :: es) (v :: vs) h2 := by
  rcases he with ⟨f1, c1, h1'⟩
  rcases hes with ⟨f2, c2, h2'⟩
  exact ⟨max f1 f2, _, by
    simp [evalExprList, evalExpr_mono (Nat.le_max_left f1 f2) h1',
          evalExprList_mono (Nat.le_max_right f1 f2) h2']; rfl⟩

theorem exprRel_array {prog : Program} {h0 h1 : Heap} {env : Env}
    {es : List Expr} {vs : List Val}
    (h : ExprListRel prog h0 env es vs h1) :
    ExprRel prog h0 env (.array es) (.arr vs) h1 := by
  rcases h with ⟨f, c, hf⟩
  exact ⟨f, _, by simp [evalExpr, hf]; rfl⟩

theorem exprRel_field {prog : Program} {h0 h1 : Heap} {env : Env}
    {e : Expr} {vs : List Val} {idx : Nat} {v : Val}
    (he : ExprRel prog h0 env e (.arr vs) h1)
    (hidx : vs[idx]? = some v) :
    ExprRel prog h0 env (.field e idx) v h1 := by
  rcases he with ⟨f, c, hf⟩
  exact ⟨f, _, by simp [evalExpr, hf, hidx]; rfl⟩

theorem exprRel_unOp {prog : Program} {h0 h1 : Heap} {env : Env}
    {op : UnOp} {e : Expr} {v res : Val} {cOp : Cost}
    (he : ExprRel prog h0 env e v h1)
    (hop : evalUnOp op v = .ok (res, cOp)) :
    ExprRel prog h0 env (.unOp op e) res h1 := by
  rcases he with ⟨f, c, hf⟩
  exact ⟨f, _, by simp [evalExpr, hf, hop]; rfl⟩

theorem exprRel_binOp {prog : Program} {h0 h1 h2 : Heap} {env : Env}
    {op : BinOp} {l r : Expr} {lv rv res : Val} {cOp : Cost}
    (hl : ExprRel prog h0 env l lv h1)
    (hr : ExprRel prog h1 env r rv h2)
    (hop : evalBinOp op lv rv = .ok (res, cOp)) :
    ExprRel prog h0 env (.binOp op l r) res h2 := by
  rcases hl with ⟨f1, c1, h1'⟩
  rcases hr with ⟨f2, c2, h2'⟩
  exact ⟨max f1 f2, _, by
    simp [evalExpr, evalExpr_mono (Nat.le_max_left f1 f2) h1',
          evalExpr_mono (Nat.le_max_right f1 f2) h2', hop]; rfl⟩

/-! #### Specialized Binary & Unary Operator Rules -/

theorem exprRel_neg {prog : Program} {h0 h1 : Heap} {env : Env} {e : Expr} {a : Int}
    (he : ExprRel prog h0 env e (.int a) h1) :
    ExprRel prog h0 env (.unOp .neg e) (.int (-a)) h1 :=
  exprRel_unOp he rfl

theorem exprRel_not {prog : Program} {h0 h1 : Heap} {env : Env} {e : Expr} {b : Bool}
    (he : ExprRel prog h0 env e (.bool b) h1) :
    ExprRel prog h0 env (.unOp .not e) (.bool (!b)) h1 :=
  exprRel_unOp he rfl

theorem exprRel_add {prog : Program} {h0 h1 h2 : Heap} {env : Env} {l r : Expr} {a b : Int}
    (hl : ExprRel prog h0 env l (.int a) h1) (hr : ExprRel prog h1 env r (.int b) h2) :
    ExprRel prog h0 env (.binOp .add l r) (.int (a + b)) h2 :=
  exprRel_binOp hl hr rfl

theorem exprRel_sub {prog : Program} {h0 h1 h2 : Heap} {env : Env} {l r : Expr} {a b : Int}
    (hl : ExprRel prog h0 env l (.int a) h1) (hr : ExprRel prog h1 env r (.int b) h2) :
    ExprRel prog h0 env (.binOp .sub l r) (.int (a - b)) h2 :=
  exprRel_binOp hl hr rfl

theorem exprRel_mul {prog : Program} {h0 h1 h2 : Heap} {env : Env} {l r : Expr} {a b : Int}
    (hl : ExprRel prog h0 env l (.int a) h1) (hr : ExprRel prog h1 env r (.int b) h2) :
    ExprRel prog h0 env (.binOp .mul l r) (.int (a * b)) h2 :=
  exprRel_binOp hl hr rfl

theorem exprRel_lt {prog : Program} {h0 h1 h2 : Heap} {env : Env} {l r : Expr} {a b : Int}
    (hl : ExprRel prog h0 env l (.int a) h1) (hr : ExprRel prog h1 env r (.int b) h2) :
    ExprRel prog h0 env (.binOp .lt l r) (.bool (decide (a < b))) h2 :=
  exprRel_binOp hl hr rfl

theorem exprRel_le {prog : Program} {h0 h1 h2 : Heap} {env : Env} {l r : Expr} {a b : Int}
    (hl : ExprRel prog h0 env l (.int a) h1) (hr : ExprRel prog h1 env r (.int b) h2) :
    ExprRel prog h0 env (.binOp .le l r) (.bool (decide (a ≤ b))) h2 :=
  exprRel_binOp hl hr rfl

theorem exprRel_u32Add {prog : Program} {h0 h1 h2 : Heap} {env : Env} {l r : Expr} {a b : UInt32}
    (hl : ExprRel prog h0 env l (.u32 a) h1) (hr : ExprRel prog h1 env r (.u32 b) h2) :
    ExprRel prog h0 env (.binOp .u32Add l r) (.u32 (a + b)) h2 :=
  exprRel_binOp hl hr rfl

theorem exprRel_u32Sub {prog : Program} {h0 h1 h2 : Heap} {env : Env} {l r : Expr} {a b : UInt32}
    (hl : ExprRel prog h0 env l (.u32 a) h1) (hr : ExprRel prog h1 env r (.u32 b) h2) :
    ExprRel prog h0 env (.binOp .u32Sub l r) (.u32 (a - b)) h2 :=
  exprRel_binOp hl hr rfl

theorem exprRel_u32Mul {prog : Program} {h0 h1 h2 : Heap} {env : Env} {l r : Expr} {a b : UInt32}
    (hl : ExprRel prog h0 env l (.u32 a) h1) (hr : ExprRel prog h1 env r (.u32 b) h2) :
    ExprRel prog h0 env (.binOp .u32Mul l r) (.u32 (a * b)) h2 :=
  exprRel_binOp hl hr rfl

theorem exprRel_u32Lt {prog : Program} {h0 h1 h2 : Heap} {env : Env} {l r : Expr} {a b : UInt32}
    (hl : ExprRel prog h0 env l (.u32 a) h1) (hr : ExprRel prog h1 env r (.u32 b) h2) :
    ExprRel prog h0 env (.binOp .u32Lt l r) (.bool (decide (a < b))) h2 :=
  exprRel_binOp hl hr rfl

theorem exprRel_u32Le {prog : Program} {h0 h1 h2 : Heap} {env : Env} {l r : Expr} {a b : UInt32}
    (hl : ExprRel prog h0 env l (.u32 a) h1) (hr : ExprRel prog h1 env r (.u32 b) h2) :
    ExprRel prog h0 env (.binOp .u32Le l r) (.bool (decide (a ≤ b))) h2 :=
  exprRel_binOp hl hr rfl

theorem exprRel_f64Neg {prog : Program} {h0 h1 : Heap} {env : Env} {e : Expr} {a : Float}
    (he : ExprRel prog h0 env e (.f64 a) h1) :
    ExprRel prog h0 env (.unOp .f64Neg e) (.f64 (-a)) h1 :=
  exprRel_unOp he rfl

theorem exprRel_f64Sqrt {prog : Program} {h0 h1 : Heap} {env : Env} {e : Expr} {a : Float}
    (he : ExprRel prog h0 env e (.f64 a) h1) :
    ExprRel prog h0 env (.unOp .f64Sqrt e) (.f64 a.sqrt) h1 :=
  exprRel_unOp he rfl

theorem exprRel_u32ToF64 {prog : Program} {h0 h1 : Heap} {env : Env} {e : Expr} {a : UInt32}
    (he : ExprRel prog h0 env e (.u32 a) h1) :
    ExprRel prog h0 env (.unOp .u32ToF64 e) (.f64 a.toFloat) h1 :=
  exprRel_unOp he rfl

theorem exprRel_f64Add {prog : Program} {h0 h1 h2 : Heap} {env : Env} {l r : Expr} {a b : Float}
    (hl : ExprRel prog h0 env l (.f64 a) h1) (hr : ExprRel prog h1 env r (.f64 b) h2) :
    ExprRel prog h0 env (.binOp .f64Add l r) (.f64 (a + b)) h2 :=
  exprRel_binOp hl hr rfl

theorem exprRel_f64Sub {prog : Program} {h0 h1 h2 : Heap} {env : Env} {l r : Expr} {a b : Float}
    (hl : ExprRel prog h0 env l (.f64 a) h1) (hr : ExprRel prog h1 env r (.f64 b) h2) :
    ExprRel prog h0 env (.binOp .f64Sub l r) (.f64 (a - b)) h2 :=
  exprRel_binOp hl hr rfl

theorem exprRel_f64Mul {prog : Program} {h0 h1 h2 : Heap} {env : Env} {l r : Expr} {a b : Float}
    (hl : ExprRel prog h0 env l (.f64 a) h1) (hr : ExprRel prog h1 env r (.f64 b) h2) :
    ExprRel prog h0 env (.binOp .f64Mul l r) (.f64 (a * b)) h2 :=
  exprRel_binOp hl hr rfl

theorem exprRel_f64Div {prog : Program} {h0 h1 h2 : Heap} {env : Env} {l r : Expr} {a b : Float}
    (hl : ExprRel prog h0 env l (.f64 a) h1) (hr : ExprRel prog h1 env r (.f64 b) h2) :
    ExprRel prog h0 env (.binOp .f64Div l r) (.f64 (a / b)) h2 :=
  exprRel_binOp hl hr rfl

theorem exprRel_f64Lt {prog : Program} {h0 h1 h2 : Heap} {env : Env} {l r : Expr} {a b : Float}
    (hl : ExprRel prog h0 env l (.f64 a) h1) (hr : ExprRel prog h1 env r (.f64 b) h2) :
    ExprRel prog h0 env (.binOp .f64Lt l r) (.bool (decide (a < b))) h2 :=
  exprRel_binOp hl hr rfl

theorem exprRel_f64Le {prog : Program} {h0 h1 h2 : Heap} {env : Env} {l r : Expr} {a b : Float}
    (hl : ExprRel prog h0 env l (.f64 a) h1) (hr : ExprRel prog h1 env r (.f64 b) h2) :
    ExprRel prog h0 env (.binOp .f64Le l r) (.bool (decide (a ≤ b))) h2 :=
  exprRel_binOp hl hr rfl

theorem exprRel_strLen {prog : Program} {h0 h1 : Heap} {env : Env} {e : Expr} {us : List UInt16}
    (he : ExprRel prog h0 env e (.str us) h1) :
    ExprRel prog h0 env (.unOp .strLen e) (.u32 (UInt32.ofNat us.length)) h1 :=
  exprRel_unOp he rfl

theorem exprRel_strFromCode {prog : Program} {h0 h1 : Heap} {env : Env} {e : Expr} {n : UInt32}
    (he : ExprRel prog h0 env e (.u32 n) h1) :
    ExprRel prog h0 env (.unOp .strFromCode e) (.str [UInt16.ofNat n.toNat]) h1 :=
  exprRel_unOp he rfl

theorem exprRel_strConcat {prog : Program} {h0 h1 h2 : Heap} {env : Env}
    {l r : Expr} {a b : List UInt16}
    (hl : ExprRel prog h0 env l (.str a) h1) (hr : ExprRel prog h1 env r (.str b) h2) :
    ExprRel prog h0 env (.binOp .strConcat l r) (.str (a ++ b)) h2 :=
  exprRel_binOp hl hr rfl

theorem exprRel_strLt {prog : Program} {h0 h1 h2 : Heap} {env : Env}
    {l r : Expr} {a b : List UInt16}
    (hl : ExprRel prog h0 env l (.str a) h1) (hr : ExprRel prog h1 env r (.str b) h2) :
    ExprRel prog h0 env (.binOp .strLt l r) (.bool (utf16Lt a b)) h2 :=
  exprRel_binOp hl hr rfl

theorem exprRel_strLe {prog : Program} {h0 h1 h2 : Heap} {env : Env}
    {l r : Expr} {a b : List UInt16}
    (hl : ExprRel prog h0 env l (.str a) h1) (hr : ExprRel prog h1 env r (.str b) h2) :
    ExprRel prog h0 env (.binOp .strLe l r) (.bool (utf16Le a b)) h2 :=
  exprRel_binOp hl hr rfl

theorem exprRel_and_false {prog : Program} {h0 h1 : Heap} {env : Env} {l r : Expr}
    (hl : ExprRel prog h0 env l (.bool false) h1) :
    ExprRel prog h0 env (.and l r) (.bool false) h1 := by
  rcases hl with ⟨f, c, hf⟩
  exact ⟨f, _, by simp [evalExpr, hf]; rfl⟩

theorem exprRel_and_true {prog : Program} {h0 h1 h2 : Heap} {env : Env}
    {l r : Expr} {b : Bool}
    (hl : ExprRel prog h0 env l (.bool true) h1)
    (hr : ExprRel prog h1 env r (.bool b) h2) :
    ExprRel prog h0 env (.and l r) (.bool b) h2 := by
  rcases hl with ⟨f1, c1, h1'⟩
  rcases hr with ⟨f2, c2, h2'⟩
  exact ⟨max f1 f2, _, by
    simp [evalExpr, evalExpr_mono (Nat.le_max_left f1 f2) h1',
          evalExpr_mono (Nat.le_max_right f1 f2) h2']; rfl⟩

theorem exprRel_or_true {prog : Program} {h0 h1 : Heap} {env : Env} {l r : Expr}
    (hl : ExprRel prog h0 env l (.bool true) h1) :
    ExprRel prog h0 env (.or l r) (.bool true) h1 := by
  rcases hl with ⟨f, c, hf⟩
  exact ⟨f, _, by simp [evalExpr, hf]; rfl⟩

theorem exprRel_or_false {prog : Program} {h0 h1 h2 : Heap} {env : Env}
    {l r : Expr} {b : Bool}
    (hl : ExprRel prog h0 env l (.bool false) h1)
    (hr : ExprRel prog h1 env r (.bool b) h2) :
    ExprRel prog h0 env (.or l r) (.bool b) h2 := by
  rcases hl with ⟨f1, c1, h1'⟩
  rcases hr with ⟨f2, c2, h2'⟩
  exact ⟨max f1 f2, _, by
    simp [evalExpr, evalExpr_mono (Nat.le_max_left f1 f2) h1',
          evalExpr_mono (Nat.le_max_right f1 f2) h2']; rfl⟩

theorem exprRel_ite_true {prog : Program} {h0 h1 h2 : Heap} {env : Env}
    {c t e : Expr} {v : Val}
    (hc : ExprRel prog h0 env c (.bool true) h1)
    (ht : ExprRel prog h1 env t v h2) :
    ExprRel prog h0 env (.ite c t e) v h2 := by
  rcases hc with ⟨f1, c1, h1'⟩
  rcases ht with ⟨f2, c2, h2'⟩
  exact ⟨max f1 f2, _, by
    simp [evalExpr, evalExpr_mono (Nat.le_max_left f1 f2) h1',
          evalExpr_mono (Nat.le_max_right f1 f2) h2']; rfl⟩

theorem exprRel_ite_false {prog : Program} {h0 h1 h2 : Heap} {env : Env}
    {c t e : Expr} {v : Val}
    (hc : ExprRel prog h0 env c (.bool false) h1)
    (he : ExprRel prog h1 env e v h2) :
    ExprRel prog h0 env (.ite c t e) v h2 := by
  rcases hc with ⟨f1, c1, h1'⟩
  rcases he with ⟨f2, c2, h2'⟩
  exact ⟨max f1 f2, _, by
    simp [evalExpr, evalExpr_mono (Nat.le_max_left f1 f2) h1',
          evalExpr_mono (Nat.le_max_right f1 f2) h2']; rfl⟩

theorem exprRel_ite {prog : Program} {h0 h1 h2 : Heap} {env : Env}
    {c t e : Expr} {b : Bool} {v : Val}
    (hc : ExprRel prog h0 env c (.bool b) h1)
    (ht : b = true → ExprRel prog h1 env t v h2)
    (he : b = false → ExprRel prog h1 env e v h2) :
    ExprRel prog h0 env (.ite c t e) v h2 := by
  cases b with
  | true => exact exprRel_ite_true hc (ht rfl)
  | false => exact exprRel_ite_false hc (he rfl)

theorem exprRel_call {prog : Program} {h0 h1 h2 : Heap} {env : Env}
    {fn : String} {args : List Expr} {vs : List Val} {out : Val}
    (hargs : ExprListRel prog h0 env args vs h1)
    (hcall : CallRel prog h1 fn vs out h2) :
    ExprRel prog h0 env (.call fn args) out h2 := by
  rcases hargs with ⟨f1, c1, h1'⟩
  rcases hcall with ⟨c2, f2, h2'⟩
  exact ⟨max f1 f2 + 1, _, by
    simp [evalExpr, evalExprList_mono (Nat.le_max_left f1 f2) h1',
          evalCall_mono (Nat.le_max_right f1 f2) h2']; rfl⟩

theorem exprRel_bufAllocU8 {prog : Program} {h0 h1 : Heap} {env : Env}
    {lenE : Expr} {n : UInt32}
    (hlen : ExprRel prog h0 env lenE (.u32 n) h1) :
    ExprRel prog h0 env (.bufAllocU8 lenE) (.buf h1.length)
      (h1 ++ [.u8 (List.replicate n.toNat 0)]) := by
  rcases hlen with ⟨f, c, hf⟩
  exact ⟨f, _, by simp [evalExpr, hf, Heap.alloc]; rfl⟩

theorem exprRel_bufAllocU32 {prog : Program} {h0 h1 : Heap} {env : Env}
    {lenE : Expr} {n : UInt32}
    (hlen : ExprRel prog h0 env lenE (.u32 n) h1) :
    ExprRel prog h0 env (.bufAllocU32 lenE) (.buf h1.length)
      (h1 ++ [.u32 (List.replicate n.toNat 0)]) := by
  rcases hlen with ⟨f, c, hf⟩
  exact ⟨f, _, by simp [evalExpr, hf, Heap.alloc]; rfl⟩

theorem exprRel_bufAllocF64 {prog : Program} {h0 h1 : Heap} {env : Env}
    {lenE : Expr} {n : UInt32}
    (hlen : ExprRel prog h0 env lenE (.u32 n) h1) :
    ExprRel prog h0 env (.bufAllocF64 lenE) (.buf h1.length)
      (h1 ++ [.f64 (List.replicate n.toNat 0.0)]) := by
  rcases hlen with ⟨f, c, hf⟩
  exact ⟨f, _, by simp [evalExpr, hf, Heap.alloc]; rfl⟩

theorem exprRel_bufGet {prog : Program} {h0 h1 h2 : Heap} {env : Env}
    {bufE idxE : Expr} {id : Nat} {idx : UInt32} {v : Val}
    (hbuf : ExprRel prog h0 env bufE (.buf id) h1)
    (hidx : ExprRel prog h1 env idxE (.u32 idx) h2)
    (hget : Heap.get h2 id idx.toNat = some v) :
    ExprRel prog h0 env (.bufGet bufE idxE) v h2 := by
  rcases hbuf with ⟨f1, c1, h1'⟩
  rcases hidx with ⟨f2, c2, h2'⟩
  exact ⟨max f1 f2, _, by
    simp [evalExpr, evalExpr_mono (Nat.le_max_left f1 f2) h1',
          evalExpr_mono (Nat.le_max_right f1 f2) h2', hget]; rfl⟩

theorem exprRel_bufLen {prog : Program} {h0 h1 : Heap} {env : Env}
    {bufE : Expr} {id : Nat} {n : UInt32}
    (hbuf : ExprRel prog h0 env bufE (.buf id) h1)
    (hlen : Heap.bufLen h1 id = some n) :
    ExprRel prog h0 env (.bufLen bufE) (.u32 n) h1 := by
  rcases hbuf with ⟨f, c, hf⟩
  exact ⟨f, _, by simp [evalExpr, hf, hlen]; rfl⟩

theorem exprRel_strGet {prog : Program} {h0 h1 h2 : Heap} {env : Env}
    {strE idxE : Expr} {us : List UInt16} {idx : UInt32} {u : UInt16}
    (hstr : ExprRel prog h0 env strE (.str us) h1)
    (hidx : ExprRel prog h1 env idxE (.u32 idx) h2)
    (hget : us[idx.toNat]? = some u) :
    ExprRel prog h0 env (.strGet strE idxE) (.u32 u.toUInt32) h2 := by
  rcases hstr with ⟨f1, c1, h1'⟩
  rcases hidx with ⟨f2, c2, h2'⟩
  exact ⟨max f1 f2, _, by
    simp [evalExpr, evalExpr_mono (Nat.le_max_left f1 f2) h1',
          evalExpr_mono (Nat.le_max_right f1 f2) h2', hget]; rfl⟩

theorem exprRel_strSlice {prog : Program} {h0 h1 h2 h3 : Heap} {env : Env}
    {strE loE hiE : Expr} {us : List UInt16} {lo hi : UInt32}
    (hstr : ExprRel prog h0 env strE (.str us) h1)
    (hlo : ExprRel prog h1 env loE (.u32 lo) h2)
    (hhi : ExprRel prog h2 env hiE (.u32 hi) h3) :
    ExprRel prog h0 env (.strSlice strE loE hiE)
      (.str ((us.drop lo.toNat).take (hi.toNat - lo.toNat))) h3 := by
  rcases hstr with ⟨f1, c1, h1'⟩
  rcases hlo with ⟨f2, c2, h2'⟩
  rcases hhi with ⟨f3, c3, h3'⟩
  let fm := max f1 (max f2 f3)
  have hf1 : f1 ≤ fm := Nat.le_max_left _ _
  have hf2 : f2 ≤ fm := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hf3 : f3 ≤ fm := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  exact ⟨fm, _, by
    simp [evalExpr, evalExpr_mono hf1 h1', evalExpr_mono hf2 h2',
          evalExpr_mono hf3 h3']; rfl⟩

/-! ### 6. Compositional Statement & Sequencing Rules -/

theorem stmtsRel_nil {prog : Program} {heap : Heap} {env : Env} :
    StmtsRel prog heap env [] (.cont env) heap :=
  ⟨0, Cost.zero, by simp [evalStmts]⟩

theorem stmtsRel_cons_cont {prog : Program} {h0 h1 h2 : Heap} {env env1 : Env}
    {s : Stmt} {rest : List Stmt} {out : StmtOutcome}
    (hs : StmtRel prog h0 env s (.cont env1) h1)
    (hrest : StmtsRel prog h1 env1 rest out h2) :
    StmtsRel prog h0 env (s :: rest) out h2 := by
  rcases hs with ⟨f1, c1, h1'⟩
  rcases hrest with ⟨f2, c2, h2'⟩
  exact ⟨max f1 f2, _, by
    simp [evalStmts, evalStmt_mono (Nat.le_max_left f1 f2) h1',
          evalStmts_mono (Nat.le_max_right f1 f2) h2']; rfl⟩

theorem stmtsRel_cons_ret {prog : Program} {h0 h1 : Heap} {env : Env}
    {s : Stmt} {rest : List Stmt} {v : Val}
    (hs : StmtRel prog h0 env s (.ret v) h1) :
    StmtsRel prog h0 env (s :: rest) (.ret v) h1 := by
  rcases hs with ⟨f, c, hf⟩
  exact ⟨f, _, by simp [evalStmts, hf]; rfl⟩

theorem stmtsRel_singleton {prog : Program} {h0 h1 : Heap} {env : Env}
    {s : Stmt} {out : StmtOutcome}
    (hs : StmtRel prog h0 env s out h1) :
    StmtsRel prog h0 env [s] out h1 := by
  cases out with
  | cont env1 => exact stmtsRel_cons_cont hs stmtsRel_nil
  | ret v => exact stmtsRel_cons_ret hs

theorem stmtsRel_append_cont {prog : Program} {h0 h1 h2 : Heap} {env env1 : Env}
    {ss1 ss2 : List Stmt} {out : StmtOutcome}
    (hs1 : StmtsRel prog h0 env ss1 (.cont env1) h1)
    (hs2 : StmtsRel prog h1 env1 ss2 out h2) :
    StmtsRel prog h0 env (ss1 ++ ss2) out h2 := by
  induction ss1 generalizing h0 env with
  | nil =>
    rcases hs1 with ⟨f, c, hf⟩
    simp only [evalStmts, evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq, StmtOutcome.cont.injEq] at hf
    rcases hf with ⟨rfl, rfl, rfl⟩
    exact hs2
  | cons s rest ih =>
    rcases hs1 with ⟨f, c, hf⟩
    simp only [evalStmts] at hf
    rcases evalM_bind_ok hf with ⟨sout, hm, cm, cr, hs, hrest, rfl⟩
    cases sout with
    | ret v => simp at hrest
    | cont envm =>
      exact stmtsRel_cons_cont ⟨f, cm, hs⟩ (ih ⟨f, cr, hrest⟩)

theorem stmtsRel_append_ret {prog : Program} {h0 h1 : Heap} {env : Env}
    {ss1 ss2 : List Stmt} {v : Val}
    (hs1 : StmtsRel prog h0 env ss1 (.ret v) h1) :
    StmtsRel prog h0 env (ss1 ++ ss2) (.ret v) h1 := by
  induction ss1 generalizing h0 env with
  | nil =>
    rcases hs1 with ⟨f, c, hf⟩
    simp [evalStmts] at hf
  | cons s rest ih =>
    rcases hs1 with ⟨f, c, hf⟩
    simp only [evalStmts] at hf
    rcases evalM_bind_ok hf with ⟨sout, hm, cm, cr, hs, hrest, rfl⟩
    cases sout with
    | ret rv =>
      simp only [evalM_pure, EvalResult.ok.injEq, Prod.mk.injEq, StmtOutcome.ret.injEq] at hrest
      rcases hrest with ⟨rfl, rfl, rfl⟩
      exact stmtsRel_cons_ret ⟨f, cm, hs⟩
    | cont envm =>
      exact stmtsRel_cons_cont ⟨f, cm, hs⟩ (ih ⟨f, cr, hrest⟩)

theorem stmtRel_constDecl {prog : Program} {h0 h1 : Heap} {env : Env}
    {x : String} {e : Expr} {v : Val}
    (he : ExprRel prog h0 env e v h1) :
    StmtRel prog h0 env (.constDecl x e) (.cont ((x, v) :: env)) h1 := by
  rcases he with ⟨f, c, hf⟩
  exact ⟨f, _, by simp [evalStmt, hf]; rfl⟩

theorem stmtRel_letDecl {prog : Program} {h0 h1 : Heap} {env : Env}
    {x : String} {e : Expr} {v : Val}
    (he : ExprRel prog h0 env e v h1) :
    StmtRel prog h0 env (.letDecl x e) (.cont ((x, v) :: env)) h1 := by
  rcases he with ⟨f, c, hf⟩
  exact ⟨f, _, by simp [evalStmt, hf]; rfl⟩

theorem stmtRel_assign {prog : Program} {h0 h1 : Heap} {env env' : Env}
    {x : String} {e : Expr} {v : Val}
    (he : ExprRel prog h0 env e v h1)
    (hset : Env.set env x v = some env') :
    StmtRel prog h0 env (.assign x e) (.cont env') h1 := by
  rcases he with ⟨f, c, hf⟩
  exact ⟨f, _, by simp [evalStmt, hf, hset]; rfl⟩

theorem stmtRel_bufSet {prog : Program} {h0 h1 h2 h3 h4 : Heap} {env : Env}
    {bufE idxE valE : Expr} {id : Nat} {idx : UInt32} {v : Val}
    (hbuf : ExprRel prog h0 env bufE (.buf id) h1)
    (hidx : ExprRel prog h1 env idxE (.u32 idx) h2)
    (hval : ExprRel prog h2 env valE v h3)
    (hset : Heap.set h3 id idx.toNat v = some h4) :
    StmtRel prog h0 env (.bufSet bufE idxE valE) (.cont env) h4 := by
  rcases hbuf with ⟨f1, c1, h1'⟩
  rcases hidx with ⟨f2, c2, h2'⟩
  rcases hval with ⟨f3, c3, h3'⟩
  let fm := max f1 (max f2 f3)
  have hf1 : f1 ≤ fm := Nat.le_max_left _ _
  have hf2 : f2 ≤ fm := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hf3 : f3 ≤ fm := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  exact ⟨fm, _, by
    simp [evalStmt, evalExpr_mono hf1 h1', evalExpr_mono hf2 h2',
          evalExpr_mono hf3 h3', hset]; rfl⟩

theorem stmtRel_ret {prog : Program} {h0 h1 : Heap} {env : Env} {e : Expr} {v : Val}
    (he : ExprRel prog h0 env e v h1) :
    StmtRel prog h0 env (.ret e) (.ret v) h1 := by
  rcases he with ⟨f, c, hf⟩
  exact ⟨f, _, by simp [evalStmt, hf]; rfl⟩

theorem stmtRel_ifStmt_true_cont {prog : Program} {h0 h1 h2 : Heap} {env env' : Env}
    {c : Expr} {thn els : List Stmt}
    (hc : ExprRel prog h0 env c (.bool true) h1)
    (ht : StmtsRel prog h1 env thn (.cont env') h2) :
    StmtRel prog h0 env (.ifStmt c thn els) (.cont (Env.exitBlock env.length env')) h2 := by
  rcases hc with ⟨f1, c1, h1'⟩
  rcases ht with ⟨f2, c2, h2'⟩
  exact ⟨max f1 f2, _, by
    simp [evalStmt, evalExpr_mono (Nat.le_max_left f1 f2) h1',
          evalStmts_mono (Nat.le_max_right f1 f2) h2']; rfl⟩

theorem stmtRel_ifStmt_true_ret {prog : Program} {h0 h1 h2 : Heap} {env : Env}
    {c : Expr} {thn els : List Stmt} {v : Val}
    (hc : ExprRel prog h0 env c (.bool true) h1)
    (ht : StmtsRel prog h1 env thn (.ret v) h2) :
    StmtRel prog h0 env (.ifStmt c thn els) (.ret v) h2 := by
  rcases hc with ⟨f1, c1, h1'⟩
  rcases ht with ⟨f2, c2, h2'⟩
  exact ⟨max f1 f2, _, by
    simp [evalStmt, evalExpr_mono (Nat.le_max_left f1 f2) h1',
          evalStmts_mono (Nat.le_max_right f1 f2) h2']; rfl⟩

theorem stmtRel_ifStmt_false_cont {prog : Program} {h0 h1 h2 : Heap} {env env' : Env}
    {c : Expr} {thn els : List Stmt}
    (hc : ExprRel prog h0 env c (.bool false) h1)
    (he : StmtsRel prog h1 env els (.cont env') h2) :
    StmtRel prog h0 env (.ifStmt c thn els) (.cont (Env.exitBlock env.length env')) h2 := by
  rcases hc with ⟨f1, c1, h1'⟩
  rcases he with ⟨f2, c2, h2'⟩
  exact ⟨max f1 f2, _, by
    simp [evalStmt, evalExpr_mono (Nat.le_max_left f1 f2) h1',
          evalStmts_mono (Nat.le_max_right f1 f2) h2']; rfl⟩

theorem stmtRel_ifStmt_false_ret {prog : Program} {h0 h1 h2 : Heap} {env : Env}
    {c : Expr} {thn els : List Stmt} {v : Val}
    (hc : ExprRel prog h0 env c (.bool false) h1)
    (he : StmtsRel prog h1 env els (.ret v) h2) :
    StmtRel prog h0 env (.ifStmt c thn els) (.ret v) h2 := by
  rcases hc with ⟨f1, c1, h1'⟩
  rcases he with ⟨f2, c2, h2'⟩
  exact ⟨max f1 f2, _, by
    simp [evalStmt, evalExpr_mono (Nat.le_max_left f1 f2) h1',
          evalStmts_mono (Nat.le_max_right f1 f2) h2']; rfl⟩

/-! ### 7. Compositional `whileStmt` Loop-Invariant Rules -/

/-- Prove a `while` loop terminates via its condition becoming `false`, given
    a loop invariant `Inv` and a strictly decreasing `Nat` termination measure `meas`. -/
theorem stmtRel_whileStmt
    {prog : Program} {cond : Expr} {body : List Stmt}
    (Inv : Env → Heap → Prop)
    (meas : Env → Heap → Nat)
    {env₀ : Env} {heap₀ : Heap}
    (hinit : Inv env₀ heap₀)
    (hstep : ∀ env heap, Inv env heap →
      (ExprRel prog heap env cond (.bool false) heap) ∨
      (∃ env' heap',
        ExprRel prog heap env cond (.bool true) heap ∧
        StmtsRel prog heap env body (.cont env') heap' ∧
        Inv (Env.exitBlock env.length env') heap' ∧
        meas (Env.exitBlock env.length env') heap' < meas env heap)) :
    ∃ env_f heap_f,
      StmtRel prog heap₀ env₀ (.whileStmt cond body) (.cont env_f) heap_f ∧
      Inv env_f heap_f ∧
      ExprRel prog heap_f env_f cond (.bool false) heap_f := by
  suffices h : ∀ n env heap, meas env heap ≤ n → Inv env heap →
      ∃ env_f heap_f,
        StmtRel prog heap env (.whileStmt cond body) (.cont env_f) heap_f ∧
        Inv env_f heap_f ∧
        ExprRel prog heap_f env_f cond (.bool false) heap_f by
    exact h (meas env₀ heap₀) env₀ heap₀ (Nat.le_refl _) hinit
  intro n
  induction n with
  | zero =>
    intro env heap hle hinv
    rcases hstep env heap hinv with hfalse | ⟨_, _, _, _, _, hlt⟩
    · rcases hfalse with ⟨fc, cc, hfc⟩
      exact ⟨env, heap, ⟨fc + 1, _, by simp [evalStmt, hfc]; rfl⟩, hinv, ⟨fc, cc, hfc⟩⟩
    · omega
  | succ k ih =>
    intro env heap hle hinv
    rcases hstep env heap hinv with hfalse | ⟨env', heap', htrue, hbody, hinv', hlt⟩
    · rcases hfalse with ⟨fc, cc, hfc⟩
      exact ⟨env, heap, ⟨fc + 1, _, by simp [evalStmt, hfc]; rfl⟩, hinv, ⟨fc, cc, hfc⟩⟩
    · have hle' : meas (Env.exitBlock env.length env') heap' ≤ k := by omega
      rcases ih (Env.exitBlock env.length env') heap' hle' hinv' with
        ⟨env_f, heap_f, ⟨f3, c3, h3⟩, hinv_f, hfalse_f⟩
      rcases htrue with ⟨f1, c1, h1⟩
      rcases hbody with ⟨f2, c2, h2⟩
      let fm := max f1 (max f2 f3)
      have hf1 : f1 ≤ fm := Nat.le_max_left _ _
      have hf2 : f2 ≤ fm := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hf3 : f3 ≤ fm := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      exact ⟨env_f, heap_f, ⟨fm + 1, _, by
        simp [evalStmt, evalExpr_mono hf1 h1, evalStmts_mono hf2 h2, evalStmt_mono hf3 h3]; rfl⟩,
        hinv_f, hfalse_f⟩

/-- Prove a `while (true)` (or early-return) loop terminates via `return`, given
    a loop invariant `Inv`, a postcondition `Post`, and a decreasing `Nat` measure `meas`. -/
theorem stmtRel_whileStmt_ret
    {prog : Program} {cond : Expr} {body : List Stmt}
    (Inv : Env → Heap → Prop)
    (Post : Val → Heap → Prop)
    (meas : Env → Heap → Nat)
    {env₀ : Env} {heap₀ : Heap}
    (hinit : Inv env₀ heap₀)
    (hstep : ∀ env heap, Inv env heap →
      ExprRel prog heap env cond (.bool true) heap ∧
      ((∃ v heap', StmtsRel prog heap env body (.ret v) heap' ∧ Post v heap') ∨
       (∃ env' heap',
          StmtsRel prog heap env body (.cont env') heap' ∧
          Inv (Env.exitBlock env.length env') heap' ∧
          meas (Env.exitBlock env.length env') heap' < meas env heap))) :
    ∃ v heap_f,
      StmtRel prog heap₀ env₀ (.whileStmt cond body) (.ret v) heap_f ∧
      Post v heap_f := by
  suffices h : ∀ n env heap, meas env heap ≤ n → Inv env heap →
      ∃ v heap_f,
        StmtRel prog heap env (.whileStmt cond body) (.ret v) heap_f ∧
        Post v heap_f by
    exact h (meas env₀ heap₀) env₀ heap₀ (Nat.le_refl _) hinit
  intro n
  induction n with
  | zero =>
    intro env heap hle hinv
    rcases hstep env heap hinv with ⟨⟨f1, c1, h1⟩, ⟨v, heap', ⟨f2, c2, h2⟩, hpost⟩ | ⟨_, _, _, _, hlt⟩⟩
    · exact ⟨v, heap', ⟨max f1 f2 + 1, _, by
        simp [evalStmt, evalExpr_mono (Nat.le_max_left f1 f2) h1,
              evalStmts_mono (Nat.le_max_right f1 f2) h2]; rfl⟩, hpost⟩
    · omega
  | succ k ih =>
    intro env heap hle hinv
    rcases hstep env heap hinv with ⟨⟨f1, c1, h1⟩, ⟨v, heap', ⟨f2, c2, h2⟩, hpost⟩ | ⟨env', heap', ⟨f2, c2, h2⟩, hinv', hlt⟩⟩
    · exact ⟨v, heap', ⟨max f1 f2 + 1, _, by
        simp [evalStmt, evalExpr_mono (Nat.le_max_left f1 f2) h1,
              evalStmts_mono (Nat.le_max_right f1 f2) h2]; rfl⟩, hpost⟩
    · have hle' : meas (Env.exitBlock env.length env') heap' ≤ k := by omega
      rcases ih (Env.exitBlock env.length env') heap' hle' hinv' with
        ⟨v, heap_f, ⟨f3, c3, h3⟩, hpost⟩
      let fm := max f1 (max f2 f3)
      have hf1 : f1 ≤ fm := Nat.le_max_left _ _
      have hf2 : f2 ≤ fm := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hf3 : f3 ≤ fm := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      exact ⟨v, heap_f, ⟨fm + 1, _, by
        simp [evalStmt, evalExpr_mono hf1 h1, evalStmts_mono hf2 h2, evalStmt_mono hf3 h3]; rfl⟩, hpost⟩

end MicroJS
