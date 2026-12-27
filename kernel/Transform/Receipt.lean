import Transform.Certify
namespace Transform
def deposits : List Op → Nat
  | [] => 0
  | .add n :: rest => n + deposits rest
  | .sub _ :: rest => deposits rest

theorem funded (ops : List Op) (x : Nat) :
    execute ops (withdrawals ops + x) = deposits ops + x := by
  induction ops generalizing x with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | add n =>
      change execute ops (withdrawals ops + x + n) = n + deposits ops + x
      rw [Nat.add_assoc, ih]; omega
    | sub n =>
      change execute ops (n + withdrawals ops + x - n) = deposits ops + x
      rw [show n + withdrawals ops + x - n = withdrawals ops + x by omega, ih]

theorem upper_probe (ops : List Op) : execute ops (withdrawals ops) = deposits ops := funded ops 0

open Reflect

/-- The observable output of a balance synthesizer includes its supporting
    measurements as well as the exact canonical replacement. -/
def receipt (ops : List Op) : Data :=
  .arr [reify (program (compress ops)), .nat (withdrawals ops),
        .nat (execute ops 0), .nat (deposits ops)]

/-- Bind the original quote and the proposed report before use. A proposal
    can be checked without running the synthesizer or its output. -/
def checkReceipt (src report : Data) : Option (List Op) := do
  let ops ← decode src
  if Data.same report (receipt ops) then some (compress ops) else none

theorem receipt_iff (src report : Data) (out : List Op) :
    checkReceipt src report = some out ↔
    ∃ ops, src = reify (program ops) ∧ out = compress ops ∧
      report = .arr [reify (program out), .nat (withdrawals ops),
        .nat (execute ops 0), .nat (execute ops (withdrawals ops))] := by
  constructor
  · intro h
    cases he : decode src with
    | none => simp [checkReceipt, he] at h
    | some ops =>
      simp only [checkReceipt, he, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · rename_i same
        cases h
        exact ⟨ops, decode_sound he, rfl, by rw [upper_probe]; exact (Data.same_iff _ _).mp same⟩
      · contradiction
  · rintro ⟨ops,rfl,rfl,rfl⟩
    simp [checkReceipt, decode_complete, receipt, upper_probe, Data.same_iff]

theorem checked (ops out : List Op) (report : Data)
    (h : checkReceipt (reify (program ops)) report = some out) :
    certify ops (reify (program out)) = some out := by
  have : out = compress ops := by
    simp only [checkReceipt, decode_complete, Option.bind_eq_bind, Option.bind_some] at h
    split at h <;> simp_all
  subst out
  exact certify_complete fun x => (compress_correct ops x).symm

end Transform
