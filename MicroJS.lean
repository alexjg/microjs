import MicroJS.TCB
import MicroJS.Lib.Lemmas
import MicroJS.Lib.ProofRules
import MicroJS.Lib.DSL
import MicroJS.Lib.ResourceBounds

/-!
# MicroJS

Top-level entry point for `MicroJS`. Importing `MicroJS` and opening `MicroJS`
exposes:

- **Trusted Computing Base (`MicroJS/TCB/`):**
  - `Semantics`: `Val`, `Heap`, `Cost`, `Expr`, `Stmt`, `FnDef`, `Program`,
    `evalExpr`, `evalStmt`, `evalStmts`, `evalCall`, `EvalFn`, `EvalFnCost`.
  - `Print`: `printProgram`, `printProgramChecked`, `Program.wellFormed`.
  - `Encode`: `ToJS`, `encode`.
- **Untrusted Proof Support & DSL (`MicroJS/Lib/`):**
  - `DSL`: `mjs_fn`, `mjs_stmt`, `mjs_expr`.
  - `ProofRules`: fuel-hiding compositional rules (`ExprRel`, `StmtRel`,
    `StmtsRel`, `CallRel`, `stmtRel_whileStmt`) and `Heap`/`Env` lemmas.
  - `Lemmas`: fuel monotonicity (`evalExpr_mono`, `evalStmts_mono`, etc.).
  - `ResourceBounds`: opt-in `closedNoAlloc_sound` and `checkDepthMap_sound`
    (in `MicroJS.Lib.ResourceBounds`).
-/
