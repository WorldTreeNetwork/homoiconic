# Verified transformations

A program can propose another program, including a replacement for one
of its own tools. The first question is what the caller must still see.
Keep the checker independent of who proposed the change and how fast it
ran. The MetaCoding lab searches and measures. This package supplies
reusable theorems and a checker a recipient can run locally.

From `kernel/` with the pinned Lean toolchain, run

```sh
lake build Transform
lake env lean -DwarningAsError=true TransformContract.lean
lake exe transformCheck
```

`Transform` imports Reflect. The default libraries, interpreter and Zig
host never import it. This is a Lean API for local experiments. It does
not add a host command, an optimizer pass or a network receipt format.

## What the checker accepts

A [balance program](../kernel/Transform/Balance.lean) is a unary lambda
over naturals, with fixed additions and subtractions that stop at zero.
Under Reflect arithmetic its final function is `max(0,x−d)+c`. Each
function has a shortest representative of at most two operations.

- `Transform.certify ops proposal` accepts any equivalent chain encoded
  as exact Reflect data. It decodes the proposal, checks its re-encoding
  and compares final values at zero and a bound covering both programs.
  A source-only bound could mistake subtracting two for subtracting one.
- `Transform.checkReceipt src report` also decodes the source quote.
  It requires the exact canonical replacement and three additional
  naturals, the withdrawal sum B and the results at 0 and B. Starting
  at B covers every withdrawal. The result at B equals the deposit sum
  (`upper_probe`). A synthesizer can exploit that identity instead of
  interpreting the source twice. `receipt_iff` binds all four fields.
  `checked` connects success to the ordinary checker.
- `certify_sound` proves the final observation for all natural arguments
  at every interpreter depth. `certify_priced` establishes equal machine
  readback with sufficient fuel per input and depth. Costs, equal timeout
  behavior, quoted bytes, intermediate events and producer termination
  are outside the claim. The decoder is for small local values, with
  recursive traversals. Do not expose it directly to unbounded input.

## Why quotation helps

[Meaning.lean](../kernel/Transform/Meaning.lean) proves two inverse maps
between programs grouped by agreement on every final balance and pairs
of naturals. Concatenation corresponds to composition. Removing an
addition of zero preserves the class but changes the quote. Indeed no
function of the class can recover the original quote for every program.
This is a quotient construction in Lean. The observation determines
which distinctions can be forgotten. A tool that needs original syntax
should keep the quote alongside the checked replacement.

For signed inventory, [History.lean](../kernel/Transform/History.lean)
characterizes first-shortage answers under all future continuations.
Starting at four, `-4 +4` and `-4 +4 +0` give identical final balances.
Append `-5` to both and the first shortage is at step three versus four.
Use the stronger profile when the step matters.

## A real example

[calc.hom](../examples/calc.hom) uses an exclusive bound of 58 instead
of recomputing the successor of the character 9. `Digit.certify_sound`
covers the isolated function on every natural argument. `transformCheck`
reads the actual example at run time, checks the classifier tree, rejects
a colon-accepting variant and tests the whole calculator output and
charge. The bundled expression costs 7,372 fuel, down from 7,597 in the
original example. Whole-parser equivalence and elapsed speed are not
proved. The experiment remains separate from the kernel semantics.

## Next experiment

Let a metaprogram examine its own quoted implementation and propose a
cheaper successor. Require the same report on each use and keep the old
implementation available for replay. Any proposal to alter what counts
as an answer needs its own observation, witnesses and proof.
