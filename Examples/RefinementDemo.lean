import MicroJS

/-!
# Refinement-Based Verification Demo (Abstract Spec → Hand-Written `MicroJS`)

Demonstrates writing:
1. An abstract specification in Lean (`sumToSpec : Nat → Nat`),
2. An imperative `MicroJS` implementation using the thin `mjs_fn` DSL,
3. A static strict-mode well-formedness check (`Program.wellFormed`), and
4. A fuel-free refinement proof using `MicroJSProofRules` (`stmtRel_whileStmt`).
-/

namespace Examples.RefinementDemo

open MicroJS

/-! ### 1. Abstract Lean Specification -/

def sumToSpec : Nat → Nat
  | 0 => 0
  | n + 1 => sumToSpec n + (n + 1)

/-! ### 2. Imperative `MicroJS` Implementation (using `mjs_fn` DSL) -/

def sumToFn : FnDef :=
  mjs_fn sumTo (n) {
    let acc = 0;
    let i = 0;
    while (i < n) {
      i = i + 1;
      acc = acc + i;
    }
    return acc;
  }

def emojiCodeUnitFn : FnDef :=
  mjs_fn emojiCodeUnit (idx) {
    return strGet("😀", idx);
  }

def sliceStrFn : FnDef :=
  mjs_fn sliceStr (s, lo, hi) {
    return strSlice(s, lo, hi);
  }

def codeUnitToStrFn : FnDef :=
  mjs_fn codeUnitToStr (u) {
    return strFromCode(u);
  }

def sumToProg : Program := [sumToFn, emojiCodeUnitFn, sliceStrFn, codeUnitToStrFn]

/-! ### 3. Static Strict-Mode Well-Formedness Checks -/

theorem sumToProg_wellFormed : Program.wellFormed sumToProg = true := by
  decide

-- Negative tests: `wellFormed` catches assignment to `const`, reserved words, duplicate params
private def badConstAssign : Program := [
  mjs_fn bad (x) {
    const y = x;
    y = 1;
    return y;
  }
]

private def badReservedName : Program := [
  { name := "return", params := ["x"], body := [.ret (.var "x")] }
]

private def badDupParam : Program := [
  { name := "dup", params := ["x", "x"], body := [.ret (.var "x")] }
]

theorem badConstAssign_rejected : Program.wellFormed badConstAssign = false := by decide
theorem badReservedName_rejected : Program.wellFormed badReservedName = false := by decide
theorem badDupParam_rejected : Program.wellFormed badDupParam = false := by decide

/-! ### 4. Fuel-Free Refinement Proof Using `MicroJSProofRules` -/

theorem sumTo_refines_spec (n : Nat) :
    EvalFn sumToProg "sumTo" [.int n] (.int (sumToSpec n)) := by
  apply evalFn_of_callRel
  apply callRel_of_body (f := sumToFn) (by rfl) (by rfl)
  -- Initial env after parameter binding: [("n", .int n)]
  -- Step 1: let acc = 0n;
  apply stmtsRel_cons_cont (stmtRel_letDecl exprRel_lit)
  -- Step 2: let i = 0n;
  apply stmtsRel_cons_cont (stmtRel_letDecl exprRel_lit)
  -- Step 3: while (i < n) { i = i + 1n; acc = acc + i; }
  let Inv : Env → Heap → Prop := fun env heap =>
    heap = [] ∧
    ∃ k : Nat, k ≤ n ∧ env = [("i", .int k), ("acc", .int (sumToSpec k)), ("n", .int n)]
  let meas : Env → Heap → Nat := fun env _ =>
    match Env.get env "i" with
    | some (.int k) => n - k.toNat
    | _ => 0
  have hloop : ∃ env_f heap_f,
      StmtRel sumToProg [] [("i", .int 0), ("acc", .int 0), ("n", .int n)]
        (mjs_stmt(while (i < n) { i = i + 1; acc = acc + i; }))
        (.cont env_f) heap_f ∧
      Inv env_f heap_f ∧
      ExprRel sumToProg heap_f env_f (mjs_expr(i < n)) (.bool false) heap_f := by
    apply stmtRel_whileStmt Inv meas
    · exact ⟨rfl, 0, Nat.zero_le n, rfl⟩
    · intro env heap hinv
      rcases hinv with ⟨rfl, k, hk, rfl⟩
      by_cases hlt : k < n
      · right
        have hltInt : ((k : Int) < (n : Int)) := Int.ofNat_lt.mpr hlt
        refine ⟨[("i", .int (k + 1)), ("acc", .int (sumToSpec (k + 1))), ("n", .int n)], [], ?_, ?_, ?_, ?_⟩
        · have hdec : decide ((k : Int) < (n : Int)) = true := decide_eq_true hltInt
          rw [← hdec]
          exact exprRel_lt (exprRel_var rfl) (exprRel_var rfl)
        · apply stmtsRel_cons_cont
          · exact stmtRel_assign (exprRel_add (exprRel_var rfl) exprRel_lit) rfl
          · apply stmtsRel_singleton
            have hsum : ((sumToSpec k : Int) + ((k : Int) + 1)) = (sumToSpec (k + 1) : Int) := by
              simp [sumToSpec]
            rw [← hsum]
            exact stmtRel_assign (exprRel_add (exprRel_var rfl) (exprRel_var rfl)) rfl
        · simp only [Env.exitBlock, List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero]
          exact ⟨rfl, k + 1, by omega, rfl⟩
        · simp only [meas, Env.exitBlock, List.length_cons, List.length_nil, Nat.sub_self,
                     List.drop_zero, env_get_cons_eq]
          omega
      · left
        have hnotInt : ¬((k : Int) < (n : Int)) := by omega
        have hdec : decide ((k : Int) < (n : Int)) = false := decide_eq_false hnotInt
        rw [← hdec]
        exact exprRel_lt (exprRel_var rfl) (exprRel_var rfl)
  rcases hloop with ⟨env_f, heap_f, hwhile, ⟨rfl, k, hk, rfl⟩, hdone⟩
  have hkn : k = n := by
    rcases hdone with ⟨f, c, hf⟩
    simp [evalExpr, evalBinOp, Env.get] at hf
    omega
  subst hkn
  -- Step 4: return acc;
  apply stmtsRel_cons_cont hwhile
  apply stmtsRel_singleton
  exact stmtRel_ret (exprRel_var (by simp))

/-- `"😀"` encodes to the exact UTF-16 surrogate pair `[0xD83D, 0xDE00]`,
    matching JavaScript's `charCodeAt(0)` and `charCodeAt(1)`. -/
theorem emojiCodeUnit_high :
    EvalFn sumToProg "emojiCodeUnit" [.u32 0] (.u32 0xD83D) := by
  apply evalFn_of_callRel
  apply callRel_of_body (f := emojiCodeUnitFn) rfl rfl
  apply stmtsRel_singleton
  exact stmtRel_ret (exprRel_strGet (u := 0xD83D) exprRel_lit (exprRel_var rfl) rfl)

theorem emojiCodeUnit_low :
    EvalFn sumToProg "emojiCodeUnit" [.u32 1] (.u32 0xDE00) := by
  apply evalFn_of_callRel
  apply callRel_of_body (f := emojiCodeUnitFn) rfl rfl
  apply stmtsRel_singleton
  exact stmtRel_ret (exprRel_strGet (u := 0xDE00) exprRel_lit (exprRel_var rfl) rfl)

theorem sliceStr_correct (us : List UInt16) (lo hi : UInt32) :
    EvalFn sumToProg "sliceStr" [.str us, .u32 lo, .u32 hi]
      (.str ((us.drop lo.toNat).take (hi.toNat - lo.toNat))) := by
  apply evalFn_of_callRel
  apply callRel_of_body (f := sliceStrFn) rfl rfl
  apply stmtsRel_singleton
  exact stmtRel_ret (exprRel_strSlice (exprRel_var rfl) (exprRel_var rfl) (exprRel_var rfl))

theorem codeUnitToStr_correct (u : UInt32) :
    EvalFn sumToProg "codeUnitToStr" [.u32 u] (.str [UInt16.ofNat u.toNat]) := by
  apply evalFn_of_callRel
  apply callRel_of_body (f := codeUnitToStrFn) rfl rfl
  apply stmtsRel_singleton
  exact stmtRel_ret (exprRel_strFromCode (exprRel_var rfl))

end Examples.RefinementDemo
