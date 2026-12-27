import Transform.Bridge
import Transform.Composition

namespace Transform

/-- Identify programs exactly when they give the same final balance at
    every opening. Quoted syntax and execution cost are separate observations. -/
def finalBalance : Setoid (List Op) where
  r p q := ∀ x, execute p x = execute q x
  iseqv := ⟨fun _ _ => rfl, fun h x => (h x).symm, fun h k x => (h x).trans (k x)⟩

abbrev Meaning := Quotient finalBalance

namespace Meaning

def ofOps (p : List Op) : Meaning := Quotient.mk finalBalance p

theorem ofOps_eq_iff (p q : List Op) :
    ofOps p = ofOps q ↔ ∀ x, execute p x = execute q x :=
  ⟨Quotient.exact, Quotient.sound (s := finalBalance)⟩

def toSummary : Meaning → Summary :=
  Quotient.lift summarize (fun p q h => (summarize_eq_iff p q).mpr h)

def fromSummary (s : Summary) : Meaning := ofOps s.program

/-- The two round trips give an explicit isomorphism. The program
    recovered from a summary need only represent the same class. -/
theorem from_to : Function.LeftInverse fromSummary toSummary := by
  intro m
  refine Quotient.inductionOn m fun p => ?_
  exact (ofOps_eq_iff (compress p) p).mpr (compress_correct p)

theorem to_from : Function.LeftInverse toSummary fromSummary := by
  intro s
  change summarize s.program = s
  let b := max (summarize s.program).debit s.debit
  rw [← recover_correct s.program b (Nat.le_max_left _ _), s.program_correct, s.program_correct]
  exact s.recover_apply b (Nat.le_max_right _ _)

/-- Concatenate arbitrary representatives. The result is independent
    of the choices and agrees with composition of summaries. -/
def thenDo : Meaning → Meaning → Meaning :=
  Quotient.lift₂ (fun p q => ofOps (p ++ q)) (by
    intro p q p' q' hp hq
    apply (ofOps_eq_iff _ _).mpr
    apply (summarize_eq_iff _ _).mp
    rw [summarize_append, summarize_append, (summarize_eq_iff p p').mpr hp,
      (summarize_eq_iff q q').mpr hq])

theorem toSummary_thenDo (a b : Meaning) :
    toSummary (thenDo a b) = (toSummary a).thenDo (toSummary b) :=
  Quotient.inductionOn₂ a b fun p q => summarize_append p q

open Reflect in
theorem ofOps_eq_iff_level (p q : List Op) :
    ofOps p = ofOps q ↔ ∀ (x k : Nat) (o : Outcome),
      Direct [] (level k (.app (program p) (.lit (.nat x)))) o ↔
      Direct [] (level k (.app (program q) (.lit (.nat x)))) o := by
  rw [ofOps_eq_iff]
  constructor
  · intro same x k o
    rw [program_level, program_level, same x]
  · intro same x
    have h := same x 0 (.value (.data (.nat (execute p x))))
    rw [program_level, program_level] at h
    simpa [lift] using h.mp rfl

theorem quotes_differ :
    ofOps [.add 0] = ofOps [] ∧
    Reflect.reify (program [.add 0]) ≠ Reflect.reify (program []) := by
  constructor
  · exact (ofOps_eq_iff _ _).mpr fun _ => rfl
  · intro eq
    have h := congrArg Reflect.unreify eq
    rw [Reflect.unreify_reify, Reflect.unreify_reify] at h
    simp [program, body, lower] at h

/-- An observer of the class can quote a canonical representative,
    but cannot recover the original quotation for every representative. -/
theorem no_original_quote :
    ¬ ∃ f : Meaning → Reflect.Data, ∀ p, f (ofOps p) = Reflect.reify (program p) := by
  rintro ⟨f,h⟩
  exact quotes_differ.2 ((h _).symm.trans ((congrArg f quotes_differ.1).trans (h _)))

end Meaning
end Transform
