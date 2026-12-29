#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"

echo "=== 1. Line Counts: TCB vs Untrusted Proof Library ==="
echo "--- TCB (must be audited) ---"
wc -l MicroJS/TCB/*.lean
echo "--- Untrusted Proof Library & DSL (checked by Lean kernel, not audited) ---"
wc -l MicroJS/Lib/*.lean

echo ""
echo "=== 2. Building & Kernel-Verifying All Proofs ==="
lake build

echo ""
echo "=== 3. Axiom & sorry Audit Gate ==="
AXIOM_OUT=$(lake env lean --stdin <<'EOF'
import Examples
#print axioms Examples.ZeroAllocLimiter.ZeroAllocJS.initBuf_correct
#print axioms Examples.ZeroAllocLimiter.ZeroAllocJS.refillInPlace_correct
#print axioms Examples.ZeroAllocLimiter.ZeroAllocJS.handleReqInPlace_correct
#print axioms Examples.ZeroAllocLimiter.ZeroAllocJS.steady_state_zero_alloc
#print axioms Examples.ZeroAllocLimiter.ZeroAllocJS.processBatchInPlace_stack_bound
#print axioms Examples.RefinementDemo.sumTo_refines_spec
#print axioms Examples.RefinementDemo.sumToProg_wellFormed
#print axioms Examples.RefinementDemo.emojiCodeUnit_high
#print axioms Examples.RefinementDemo.emojiCodeUnit_low
#print axioms Examples.RefinementDemo.sliceStr_correct
#print axioms Examples.RefinementDemo.codeUnitToStr_correct
#print axioms Examples.FloatSignal.FloatBufJS.initF64Buf_correct
#print axioms Examples.FloatSignal.FloatBufJS.dotProductF64_correct
#print axioms Examples.FloatSignal.FloatBufJS.dotProductF64_zero_alloc
#print axioms Examples.FloatSignal.FloatBufJS.emaInPlaceF64_correct
#print axioms Examples.FloatSignal.FloatBufJS.emaInPlaceF64_zero_alloc
EOF
)
echo "$AXIOM_OUT"
if echo "$AXIOM_OUT" | grep -q "sorryAx"; then
  echo "FAIL: sorryAx detected in verified theorems!" >&2
  exit 1
fi
BAD_AXIOMS=$(echo "$AXIOM_OUT" | grep "depends on axioms:" | sed 's/.*\[//; s/\]//' | tr ',' '\n' | sed 's/^[[:space:]]*//; s/[[:space:]]*$//' | grep -vE '^(propext|Classical\.choice|Quot\.sound)?$' || true)
if [ -n "$BAD_AXIOMS" ]; then
  echo "FAIL: unexpected axioms detected: $BAD_AXIOMS" >&2
  exit 1
fi
echo "OK: no sorryAx or unexpected axioms."

echo ""
echo "=== 4. Emitting Verified & Well-Formed JavaScript ES Modules ==="
mkdir -p web/generated
lake exe emit-js > web/generated/zero_alloc.js
lake exe emit-js refinement-demo > web/generated/refinement_demo.js
lake exe emit-js float-buf > web/generated/float_buf.js
echo "Emitted web/generated/zero_alloc.js ($(wc -l < web/generated/zero_alloc.js) lines)"
echo "Emitted web/generated/refinement_demo.js ($(wc -l < web/generated/refinement_demo.js) lines)"
echo "Emitted web/generated/float_buf.js ($(wc -l < web/generated/float_buf.js) lines)"

echo ""
echo "=== 5. Running Smoke Tests in Node.js ==="
node web/driver.mjs
