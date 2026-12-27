import Transform.Receipt
import Reflect.SpaceProof

/-!
The fused balance synthesizer in Reflect's core language. The contract checks
that reading `examples/condense-fused.hom` produces exactly `fused`. The reader
is outside the proof. The proof runs the fixed point, case trees and emitter
of that term with the arithmetic table and the supplied inference lambda.

The natural numbers in `evalFuel_sound` bound local derivation heights. Only
`priced` concerns the fuel the compiled machine spends.
-/
namespace Transform.Fused
open Reflect

def pair (a b : Term) := Term.cons a (.cons b (.lit (.arr [])))
def inferBody : Term :=
  let sum := Term.prim (.lit (.nat 0)) (pair (.var 2) (.var 1))
  let debit := Term.prim (.lit (.nat 1)) (pair sum (.var 0))
  .lam (.lam (pair debit (.var 1)))

/-- Given B, f(0), f(B) at indices 2, 1, 0, return [B + f(0) − f(B), f(0)]. -/
def inferTerm : Term := .lam inferBody

def call (t : Term) (ops : List Op) : Term :=
  .app (.app t inferTerm) (.lit (reify (program ops)))

-- The reader compiles a failed pattern to an application of data.
-- A successful array case binds the tail at 0 and the head at 1.
def triple (a b c : Term) := Term.cons a (pair b c)
def bad := Term.app (.lit (.nat 0)) (.lit (.nat 0))
def unpack (t b : Term) := Term.dcase t bad bad bad b
def finish (b : Term) := Term.dcase (.var 0) bad bad b bad

def second := unpack (.var 0) (unpack (.var 0) (.var 1))

def bin (k i j : Nat) : Term :=
  let op := Term.lam (.lam (.prim (.lit (.nat k)) (pair (.var 1) (.var 0))))
  .app (.app op (.var i)) (.var j)

-- The wildcard of the opcode case is copied into three arms. The offset
-- accounts for each arm's fresh binders (successor, nil, cons).
def debit (i : Nat) := triple (bin 0 (8+i) (2+i)) (bin 1 (6+i) (2+i)) (.var (4+i))
def branch := Term.dcase (.var 0) (triple (.var 8) (bin 0 6 2) (bin 0 4 2))
  (debit 1) (debit 0) (debit 2)
def surfaceStep := Term.app (.lam branch) (.app (.var 22) (.var 17))
def update (u : Term) := unpack (.app (.var 20) (.var 7)) (finish u)
def three (t b : Term) := unpack t (unpack (.var 0) (unpack (.var 0) (finish b)))
def scan (u : Term) := Term.dcase (.var 0) (triple (.lit (.nat 0)) (.lit (.nat 0)) (.lit (.nat 0))) bad bad
  (unpack (.var 0) (unpack (.var 0) (finish <|
    three (.var 1) (three (.app (.var 13) (.var 3)) (update u)))))
-- The call-by-value fixed point generated for the recursive definition.
def recBody := Term.app (.app (.var 1) (.var 1)) (.var 0)
def delta := Term.app (.var 1) (.lam recBody)
def fix := Term.lam (.app (.lam delta) (.lam delta))
def cap := [Value.closure second []]
def recCap (u : Term) :=
  let env := Value.closure (.lam (scan u)) cap :: cap
  Value.closure delta env :: env
def scanCap (u : Term) := Value.closure recBody (recCap u) :: cap

def Scanned (u : Term) (src : Data) (b lo hi : Nat) :=
  Direct (.data src :: scanCap u) (scan u) (.value (.data (.arr [.nat b, .nat lo, .nat hi])))

-- The reader's array patterns leave a head and a tail for each cell.
private def bindCells : List Data → Env → Env
  | [], env => env
  | x :: xs, env => bindCells xs (.data (.arr xs) :: .data x :: env)

/-- The obligation for replacing the opcode dispatch. The branch must update
    all three fields in the actual environment of the recursive scan. -/
def Updates (u : Term) : Prop :=
  ∀ (op : Op) (b lo hi : Nat) (prev : Data) (self : Value),
    let (k, n) := match op with
      | .add n => (0, n)
      | .sub n => (1, n)
    let args := [Data.nat 4, prev, .arr [.nat 2, .arr [.nat n]]]
    let body := [Data.nat 6, .arr [.nat 2, .nat k], .arr args]
    let frames := bindCells body (.data (.arr body) :: self :: cap)
    Direct (bindCells [.nat n] (bindCells [.nat b, .nat lo, .nat hi] (bindCells args frames)))
      u (.value (.data (.arr [.nat (b + withdrawals [op]), .nat (Transform.step lo op),
                               .nat (hi + deposits [op])])))

theorem surface_updates : Updates surfaceStep := by
  intro op b lo hi prev self
  cases op <;> exact evalFuel_sound (n := 20) rfl

/-- Peel the outermost primitive and its argument pair. Calling the recursive
    closure on the preceding body restores exactly the environment in `h`. -/
theorem scan_step {u : Term} (hu : Updates u) (prev : Term) (b lo hi : Nat)
    (h : Scanned u (reify prev) b lo hi) (op : Op) :
    Scanned u (reify (lower prev op)) (b + withdrawals [op]) (Transform.step lo op)
      (hi + deposits [op]) := by
  cases op <;> unfold Scanned <;> (
    refine .caseCons (.varBound rfl) ?_
    refine .caseCons (.varBound rfl) ?_
    refine .caseCons (.varBound rfl) ?_
    refine .caseNil (.varBound rfl) ?_
    refine .caseCons (.varBound rfl) ?_
    refine .caseCons (.varBound rfl) ?_
    refine .caseCons (.varBound rfl) ?_
    refine .caseNil (.varBound rfl) ?_
    refine .caseCons (.appValue (.varBound rfl) (.varBound rfl)
      (.appValue (.appValue (.varBound rfl) (.varBound rfl)
        (.appValue (.varBound rfl) .lam .lam)) (.varBound rfl) h)) ?_
    refine .caseCons (.varBound rfl) ?_
    refine .caseCons (.varBound rfl) ?_
    refine .caseNil (.varBound rfl) ?_
    rename_i n
    refine .caseCons (x := .nat n) (xs := []) (evalFuel_sound (n := 8) rfl) ?_
    refine .caseNil (.varBound rfl) ?_)
  · exact hu (.add _) b lo hi (reify prev) (.closure recBody (recCap u))
  · exact hu (.sub _) b lo hi (reify prev) (.closure recBody (recCap u))

theorem totals (a b : List Op) :
    withdrawals (a ++ b) = withdrawals a + withdrawals b ∧
    deposits (a ++ b) = deposits a + deposits b := by
  induction a with
  | nil => simp [deposits, withdrawals]
  | cons op _ ih => cases op <;> simp [deposits, withdrawals, ih, Nat.add_assoc]

theorem scan_body {u : Term} (hu : Updates u) (ops : List Op) :
    Scanned u (reify (body ops)) (withdrawals ops) (execute ops 0) (deposits ops) := by
  rw [← List.reverse_reverse ops]
  generalize ops.reverse = xs
  induction xs with
  | nil => exact evalFuel_sound (n := 8) rfl
  | cons op xs ih =>
    rw [List.reverse_cons, (totals xs.reverse [op]).1, (totals xs.reverse [op]).2]
    simp only [body, execute, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact scan_step hu _ _ _ _ ih op

def emitValue (i : Nat) : Term :=
  let lit := fun (v : Term) => pair (.lit (.nat 2)) v
  let amount := Term.cons (.var (i+1)) (.lit (.arr []))
  triple (.lit (.nat 6)) (lit (.var (i+3))) (triple (.lit (.nat 4)) (.var (i+2)) (lit amount))

def emitBody := Term.lam (.lam (.app (.lam (.dcase (.var 0) (.var 2)
    (emitValue 1) (emitValue 0) (emitValue 2))) (.var 0)))
def emit := Term.lam emitBody

def report : Term :=
  let sub := Term.app (.app (.app (.var 12) (.lit (.nat 1))) (.lit (.nat 0))) (.var 3)
  let add := Term.app (.app (.app (.var 12) (.lit (.nat 0))) sub) (.var 1)
  .app (.lam (.cons (.var 0) (triple (.var 10) (.var 8) (.var 6)))) (pair (.lit (.nat 1)) add)

def mainBody : Term :=
  let args := Term.app (.app (.app (.var 7) (.var 5)) (.var 3)) (.var 1)
  three (.app (.var 3) (.app (.var 4) (.var 0))) (unpack args (unpack (.var 0) (finish report)))

def builder (u : Term) : Term :=
  .app (.lam (.app (.lam (.app (.lam (.lam (.lam mainBody))) emit))
    (.app fix (.lam (.lam (scan u)))))) (.lam second)

def fused := builder surfaceStep

def mainCap (u : Term) := [Value.closure inferBody [],
  .closure emitBody (.closure (scan u) (scanCap u) :: cap),
  .closure (scan u) (scanCap u), .closure second []]

/-- The guest produces the complete receipt for every finite balance program,
    including zero amounts. No proposal or answer is supplied to the guest. -/
theorem synth_with {u : Term} (hu : Updates u) (ops : List Op) :
    Direct [] (call (builder u) ops) (.value (.data (receipt ops))) := by
  refine .appValue (b := mainBody) (cap := mainCap u) (evalFuel_sound (n := 16) rfl) .lit ?_
  refine .caseCons (.appValue (.varBound rfl) (evalFuel_sound (n := 8) rfl) (scan_body hu ops)) ?_
  refine .caseCons (.varBound rfl) ?_
  refine .caseCons (.varBound rfl) ?_
  refine .caseNil (.varBound rfl) ?_
  let b := withdrawals ops
  let lo := execute ops 0
  let hi := deposits ops
  have eq : summarize ops = recover b lo hi := by
    unfold b lo hi
    rw [← upper_probe]
    exact (recover_correct ops _ (debit_le_withdrawals ops)).symm
  unfold receipt compress
  rw [eq]
  refine .caseCons (x := .nat (b + lo - hi)) (xs := [.nat lo])
    (evalFuel_sound (n := 16) rfl) ?_
  refine .caseCons (.varBound rfl) ?_
  refine .caseNil (.varBound rfl) ?_
  change Direct _ report (.value (.data (.arr [
    reify (program (Summary.mk (b + lo - hi) lo).program), .nat b, .nat lo, .nat hi])))
  -- Each of the two emit calls skips exactly the zero case.
  generalize b + lo - hi = d
  unfold lo
  generalize execute ops 0 = c
  cases d <;> cases c <;> exact evalFuel_sound (n := 30) rfl

theorem synth (ops : List Op) :
    Direct [] (call fused ops) (.value (.data (receipt ops))) :=
  synth_with surface_updates ops

private theorem threshold {n : Nat} {s : State} {w : MOutcome}
    (h : run n s = .halted w) :
    ∃ price, ∀ fuel out, runPriced fuel s = .halted out ↔ price ≤ fuel ∧ out = w := by
  have terminal : ∃ price, ∀ fuel out, runPriced fuel (.halted w) = .halted out ↔
      price ≤ fuel ∧ out = w := by
    refine ⟨0, fun fuel out => ?_⟩
    cases fuel <;> rw [runPriced] <;> simp [eq_comm]
  induction n generalizing s with
  | zero =>
    change s = .halted w at h
    exact h.symm ▸ terminal
  | succ n ih =>
    cases s with
    | halted o =>
      rw [run_halted] at h
      cases h
      exact terminal
    | fault => rw [run_fault] at h; cases h
    | running c e stk fr =>
      obtain ⟨p, hp⟩ := ih (s := Reflect.step (.running c e stk fr)) h
      refine ⟨max 1 (stepCost (.running c e stk fr)) + p, fun fuel out => ?_⟩
      cases fuel with
      | zero => rw [runPriced]; simp
      | succ f =>
        rw [runPriced_running]
        split
        · rw [hp]; exact and_congr_left fun _ => by omega
        · simp; omega

/-- A finite, input-dependent price separates all budgets that halt from
    those that do not. Every halting answer is the exact accepted receipt.
    The original and replacement may still differ in quotation and cost. -/
theorem priced_with {u : Term} (hu : Updates u) (ops : List Op) :
    checkReceipt (reify (program ops)) (receipt ops) = some (compress ops) ∧
    ∃ price, ∀ fuel out,
      runPricedWithin fuel (load (compile (call (builder u) ops))) = .halted out ↔
        price ≤ fuel ∧ out = .value (.data (receipt ops)) := by
  constructor
  · exact (receipt_iff _ _ _).mpr ⟨ops, rfl, rfl, by rw [upper_probe]; rfl⟩
  · obtain ⟨n, w, hw, _⟩ := (machine_correct _ _).mp (synth_with hu ops)
    obtain ⟨o, hd, rfl⟩ := machine_exact _ _ _ hw
    rw [direct_deterministic hd (synth_with hu ops)] at hw
    rw [← runPriced_eq_within]
    exact threshold hw

theorem priced (ops : List Op) :
    checkReceipt (reify (program ops)) (receipt ops) = some (compress ops) ∧
    ∃ price, ∀ fuel out,
      runPricedWithin fuel (load (compile (call fused ops))) = .halted out ↔
        price ≤ fuel ∧ out = .value (.data (receipt ops)) :=
  priced_with surface_updates ops

end Transform.Fused
