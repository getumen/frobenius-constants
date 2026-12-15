import LocalizedModel
import TowerReflection
import TowerIteration

namespace ArithmeticJet.LocalizedModel
open ArithmeticJet.Reflection

variable (σ : Type*) (p : ℕ) [Fact p.Prime]

/-- Membership in the manuscript's S_k. The witness is a unit, as required in the manuscript. -/
def SolvesAt (Φ : R σ p →+* R σ p) (k : ℕ) (g : K σ p) : Prop :=
  ∃ F : R σ p, IsUnit F ∧ reduction σ p F = g ∧
    (p : R σ p) ^ k ∣ Φ F - F ^ p

theorem solvesAt_iff (Φ : R σ p →+* R σ p) (k : ℕ) (g : K σ p) (hg : g ≠ 0) :
    SolvesAt σ p Φ k g ↔ Sol p (reduction σ p) Φ k g := by
  constructor
  · rintro ⟨F, _, hF, hsol⟩
    exact ⟨F, hF, hsol⟩
  · rintro ⟨F, hF, hsol⟩
    have hu : IsUnit F :=
      (IsLocalRing.residue_ne_zero_iff_isUnit F).mp (by simpa [hF] using hg)
    exact ⟨F, hu, hF, hsol⟩

/-- The manuscript's power-reflection theorem on the actual localized polynomial ring. -/
theorem localized_power_reflection (Φ : R σ p →+* R σ p)
    (hΦ : ∀ F, reduction σ p (Φ F) = reduction σ p F ^ p)
    (n : ℕ) (g : K σ p) (hg : g ≠ 0) :
    SolvesAt σ p Φ (n + 2) (g ^ p) ↔ SolvesAt σ p Φ (n + 1) g := by
  rw [solvesAt_iff σ p Φ _ _ (pow_ne_zero _ hg), solvesAt_iff σ p Φ _ _ hg]
  exact power_reflection (Fact.out : p.Prime) (prime_ne_zero σ p)
    (reduction σ p) Φ (reduction_surjective σ p) (reduction_eq_zero σ p) hΦ n g hg

/-- The iterated power-reflection identity on the residue multiplicative group. -/
theorem localized_iterated_power_reflection (Φ : R σ p →+* R σ p)
    (hΦ : ∀ F, reduction σ p (Φ F) = reduction σ p F ^ p)
    (k n : ℕ) (g : (K σ p)ˣ) :
    SolvesAt σ p Φ (k + n + 1) (↑(g ^ (p ^ n)) : K σ p) ↔
      SolvesAt σ p Φ (k + 1) (g : K σ p) := by
  apply ArithmeticJet.Tower.iterate p (fun k (u : (K σ p)ˣ) =>
    SolvesAt σ p Φ (k + 1) (u : K σ p))
  intro k u
  simpa only [Units.val_pow_eq_pow_val] using
    localized_power_reflection σ p Φ hΦ k (u : K σ p) u.ne_zero

/-- Power reflection for a lift originally defined on the polynomial ring. -/
theorem polynomial_frobenius_power_reflection
    (f : A σ p →+* A σ p)
    (hf : ∀ x, baseReduction σ p (f x) = baseReduction σ p x ^ p)
    (n : ℕ) (g : K σ p) (hg : g ≠ 0) :
    SolvesAt σ p (localizedLift σ p f hf) (n + 2) (g ^ p) ↔
      SolvesAt σ p (localizedLift σ p f hf) (n + 1) g :=
  localized_power_reflection σ p _ (localizedLift_residue σ p f hf) n g hg

#print axioms polynomial_frobenius_power_reflection
#print axioms localized_power_reflection
#print axioms localized_iterated_power_reflection

end ArithmeticJet.LocalizedModel
