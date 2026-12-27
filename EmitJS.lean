import MicroJS
import Examples.ZeroAllocLimiter
import Examples.RefinementDemo
import Examples.FloatSignal

open MicroJS
open Examples.ZeroAllocLimiter
open Examples.RefinementDemo
open Examples.FloatSignal

def emitChecked (prog : Program) : IO Unit := do
  match printProgramChecked prog with
  | .ok js => IO.println js
  | .error msg => throw (IO.userError msg)

def main (args : List String) : IO Unit := do
  match args with
  | ["refinement-demo"] => emitChecked sumToProg
  | ["float-buf"] => emitChecked FloatBufJS.jsProg
  | _ => emitChecked ZeroAllocJS.jsProg
