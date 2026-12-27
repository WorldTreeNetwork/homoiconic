import Transform.Fused
import Transform.Meter
import Surface.Read

open Reflect Transform Transform.Fused

#print axioms Transform.Fused.scan_body
#print axioms Transform.Fused.synth
#print axioms Transform.Fused.priced

-- Reification reflects exact term identity. The executable check below
-- binds the parsed source to the term in the proofs via this test.
example (t : Term) (h : Data.same (reify t) (reify fused) = true) : t = fused := by
  have eq := congrArg unreify ((Data.same_iff _ _).mp h)
  simpa only [unreify_reify, Option.some.injEq] using eq

private def words : Nat → List (List Op)
  | 0 => [[]]
  | n+1 =>
    let tails := words n
    let alphabet := (List.range 3).flatMap fun k => [Op.add k, .sub k]
    [] :: alphabet.flatMap (fun op => tails.map (op :: ·))

private def checkRun (t : Term) (ops : List Op) (fuel : Nat) : IO Nat := do
  let (.halted (.value (.data d)), used) := metered fuel (load (compile (call t ops)))
    | throw (IO.userError s!"failed to halt on {repr ops} with {fuel} fuel")
  unless Data.same d (receipt ops) &&
      checkReceipt (reify (program ops)) d == some (compress ops) do
    throw (IO.userError s!"wrong report on {repr ops}")
  return used

private def tight (t : Term) (ops : List Op) (price : Nat) : IO Unit := do
  unless (← checkRun t ops price) == price do
    throw (IO.userError s!"charge changed for {repr ops}")
  let .running .. := runPricedWithin (price - 1) (load (compile (call t ops)))
    | throw (IO.userError s!"expected exhaustion on {repr ops} at {price-1}")

private def check : IO Unit := do
  let t ← IO.ofExcept (Surface.readString (← IO.FS.readFile "../examples/condense-fused.hom"))
  unless Data.same (reify t) (reify fused) do
    throw (IO.userError "parsed condense-fused.hom differs from the proved term")

  -- The largest price in this finite box is attained. One extra operation
  -- takes the witness beyond the box and exhausts that same budget.
  let corpus := words 4
  unless corpus.length == 1555 do throw (IO.userError "wrong corpus size")
  for ops in corpus do
    let _ ← checkRun t ops 745
  let witness := [Op.sub 2, .add 2, .add 2, .add 2]
  tight t witness 745
  let longer := witness ++ [.add 2]
  tight t longer 872
  let .running .. := runPricedWithin 745 (load (compile (call t longer)))
    | throw (IO.userError "expected the fifth operation to exceed 745")

  -- The guest assumes valid input. It treats opcode 2 (multiply) like
  -- subtraction. A plausible receipt is insufficient on a different quote.
  let mul := Term.lam (.prim (.lit (.nat 2)) (.cons (.var 0) (.lit (.arr [.nat 1]))))
  let src := reify mul
  let .halted (.value (.data d)) := runPricedWithin 745
      (load (compile (.app (.app t inferTerm) (.lit src))))
    | throw (IO.userError "unexpected malformed-input behavior")
  unless Data.same d (receipt [.sub 1]) && (checkReceipt src d).isNone do
    throw (IO.userError "lost the out-of-grammar opcode witness")

  -- Even in the grammar, the guest may erase the original quotation and
  -- change which program halts under a fixed execution budget.
  let src := program [.add 0]
  let dst := program (compress [.add 0])
  unless !(Data.same (reify src) (reify dst)) do
    throw (IO.userError "lost the quotation witness")
  let applyZero := fun p => load (compile (.app p (.lit (.nat 0))))
  let (.halted (.value (.data (.nat 0))), cost) := metered 745 (applyZero dst)
    | throw (IO.userError "replacement failed")
  let .running .. := runPricedWithin cost (applyZero src)
    | throw (IO.userError "lost the execution budget witness")
  IO.println s!"PASS fused term, 1555 receipts at 745 fuel, fifth operation at 872, opcode, quote and execution budget ({cost})"

#eval check
