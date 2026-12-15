import Mathlib.Algebra.Group.Basic

namespace ArithmeticJet.Tower

variable {G : Type*} [Monoid G] (p : ℕ) (S : ℕ → G → Prop)
  (oneStep : ∀ k g, S (k + 1) (g ^ p) ↔ S k g)
include oneStep

/-- Iterate power reflection: taking a p^n-th power moves exactly n levels. -/
theorem iterate (k n : ℕ) (g : G) :
    S (k + n) (g ^ (p ^ n)) ↔ S k g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show k + (n + 1) = (k + n) + 1 by omega, Nat.pow_succ p n, pow_mul, oneStep, ih]

/-- A surviving element that is a p^n-th power comes from a survivor n levels below. -/
theorem power_preimage (k n : ℕ) (f : G) :
    (S (k + n) f ∧ ∃ g, g ^ (p ^ n) = f) ↔
      ∃ g, S k g ∧ g ^ (p ^ n) = f := by
  constructor
  · rintro ⟨hf, g, rfl⟩
    exact ⟨g, (iterate p S oneStep k n g).mp hf, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨(iterate p S oneStep k n g).mpr hg, g, rfl⟩

end ArithmeticJet.Tower
