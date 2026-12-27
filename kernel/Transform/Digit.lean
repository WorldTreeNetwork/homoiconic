import Reflect.Arith
import Reflect.Correctness

namespace Transform.Digit
open Reflect

/- The surface reader expands built-in arithmetic into curried lambdas,
   and a case into a binding and a data eliminator. Match that *exact*
   representation. The parser itself is outside this proof. -/
private def lit (n : Nat) : Reflect.Term := .lit (.nat n)

private def binary (op : Nat) (a b : Reflect.Term) : Reflect.Term :=
  let args := Reflect.Term.cons (.var 1) (.cons (.var 0) (.lit (.arr [])))
  .app (.app (.lam (.lam (.prim (lit op) args))) a) b

private def guardZero (condition yes : Reflect.Term) : Reflect.Term :=
  .app (.lam (.dcase (.var 0) yes (lit 0) (lit 0) (lit 0))) condition

def original : Reflect.Term :=
  .lam (guardZero (binary 6 (.var 0) (lit 48))
    (binary 6 (.var 1) (binary 0 (lit 57) (lit 1))))

def lowerFirst : Reflect.Term :=
  .lam (guardZero (binary 6 (.var 0) (lit 48)) (binary 6 (.var 1) (lit 58)))

def upperFirst : Reflect.Term :=
  .lam (guardZero (binary 6 (lit 57) (.var 0)) (binary 6 (lit 47) (.var 1)))

def digit (c : Nat) : Nat := if 48 ≤ c ∧ c ≤ 57 then 1 else 0

private abbrev val (n : Nat) := Outcome.value (.data (.nat n))

private theorem binary_direct {env : Env} {a b : Reflect.Term} {x y : Nat} (op : Nat)
    (ha : Direct env a (val x)) (hb : Direct env b (val y)) :
    Direct env (binary op a b) (.value (.data (arith op (.arr [.nat x, .nat y])))) := by
  exact .appValue (.appValue .lam ha .lam) hb
    (.primData (k := op) (d := .arr [.nat x, .nat y]) .lit
      (.consArr (.varBound rfl) (.consArr (.varBound rfl) .lit)))

private theorem less_direct {env : Env} {a b : Reflect.Term} {x y : Nat}
    (ha : Direct env a (val x)) (hb : Direct env b (val y)) :
    Direct env (binary 6 a b) (val (if x < y then 1 else 0)) := by
  exact binary_direct 6 ha hb

private theorem accept {env : Env} {test branch : Reflect.Term} {out : Nat}
    (h : Direct env test (val 0))
    (hb : Direct (.data (.nat 0) :: env) branch (val out)) :
    Direct env (guardZero test branch) (val out) :=
  .appValue .lam h (.caseZero (.varBound rfl) hb)

private theorem refuse {env : Env} {test branch : Reflect.Term}
    (h : Direct env test (val 1)) :
    Direct env (guardZero test branch) (val 0) :=
  .appValue .lam h (.caseSucc (k := 0) (.varBound rfl) .lit)

private theorem lower_digit (c : Nat) (b : Reflect.Term) (limit : Nat)
    (h : Direct [.data (.nat 0), .data (.nat c)] b (val limit))
    (ok : c < limit ↔ c ≤ 57) :
    Direct [] (.app (.lam (guardZero (binary 6 (.var 0) (lit 48))
      (binary 6 (.var 1) b))) (lit c)) (val (digit c)) := by
  apply Direct.appValue .lam (Direct.lit (d := .nat c))
  have ht := less_direct (env := [.data (.nat c)]) (x := c) (y := 48)
    (a := .var 0) (b := lit 48) (.varBound rfl) .lit
  by_cases hc : c < 48
  · rw [ite_eq_left hc] at ht
    rw [digit, ite_eq_right (by omega)]
    exact refuse ht
  · rw [ite_eq_right hc] at ht
    apply accept ht
    rw [show digit c = (if c < limit then 1 else 0) from by unfold digit; split <;> split <;> omega]
    exact less_direct (x := c) (y := limit) (.varBound rfl) h

theorem source_digit (c : Nat) :
    Direct [] (.app original (lit c)) (val (digit c)) :=
  lower_digit c _ 58 (binary_direct (x := 57) (y := 1) 0 .lit .lit) (by omega)

-- A narrower domain rehabilitates one rejected proposal. The caller
-- would have to establish this precondition at every call.
def allowsColon : Reflect.Term :=
  .lam (guardZero (binary 6 (.var 0) (lit 48)) (binary 6 (.var 1) (lit 59)))

theorem except_colon (c : Nat) (hc : c ≠ 58) :
    Direct [] (.app allowsColon (lit c)) (val (digit c)) :=
  lower_digit c _ 59 .lit (by omega)

private theorem upper_digit (c : Nat) :
    Direct [] (.app upperFirst (lit c)) (val (digit c)) := by
  apply Direct.appValue .lam (Direct.lit (d := .nat c))
  have ht := less_direct (env := [.data (.nat c)]) (x := 57) (y := c)
    (a := lit 57) (b := .var 0) .lit (.varBound rfl)
  by_cases hc : 57 < c
  · rw [ite_eq_left hc] at ht
    rw [digit, ite_eq_right (by omega)]
    exact refuse ht
  · rw [ite_eq_right hc] at ht
    apply accept ht
    rw [show digit c = (if 47 < c then 1 else 0) from by unfold digit; split <;> split <;> omega]
    exact less_direct (x := 47) (y := c) .lit (.varBound rfl)

def certify (src dst : Reflect.Term) : Bool :=
  Data.same (reify src) (reify original) &&
  (Data.same (reify dst) (reify lowerFirst) || Data.same (reify dst) (reify upperFirst))

private theorem reify_eq {s t : Reflect.Term} : reify s = reify t ↔ s = t := by
  constructor
  · intro h
    have h' := congrArg unreify h
    simpa only [unreify_reify, Option.some.injEq] using h'
  · exact congrArg reify

/-- The independent gate recognizes two proven code trees. Unrecognized
    terms are outside its scope, even when they are correct. -/
theorem certify_sound {src dst : Reflect.Term} (h : certify src dst)
    (c : Nat) (o : Outcome) :
    Direct [] (.app src (.lit (.nat c))) o ↔ Direct [] (.app dst (.lit (.nat c))) o := by
  simp only [certify, Bool.and_eq_true, Bool.or_eq_true, Data.same_iff, reify_eq] at h
  rcases h with ⟨rfl, h⟩
  have hv : Direct [] (.app dst (lit c)) (val (digit c)) := by
    rcases h with rfl | rfl
    · exact lower_digit c _ 58 .lit (by omega)
    · exact upper_digit c
  constructor
  · intro h1; exact (direct_deterministic (source_digit c) h1) ▸ hv
  · intro h1; exact (direct_deterministic hv h1) ▸ source_digit c

end Transform.Digit
