# verified-transforms

## Requirements

### Requirement: Explicit observations for code replacement
An optional Lean library SHALL bind accepted proposals to exact Reflect
data and prove the specified observation under exact arithmetic. It SHALL
leave quotation, machine execution and default targets unchanged.

#### Scenario: A shorter balance program
- GIVEN reified unary chains with fixed natural additions and saturating subtractions
- WHEN the checker accepts the proposed chain
- THEN the final natural results agree at every opening and interpreter depth, including compiled readback with sufficient fuel

#### Scenario: A changed observation
- GIVEN two chains agreeing on final balances
- WHEN a user needs identical first-shortage answers under all continuations
- THEN the library characterizes this stronger requirement separately by equality of signed history profiles

#### Scenario: Calculator example
- GIVEN the example's original digit classifier
- WHEN the optimized lower-bound-first function is used
- THEN its isolated result agrees at all natural inputs and the bundled example still prints 50
