import PaperTower
import PolynomialLiftUniqueness

namespace ArithmeticJet.LocalizedModel
open ArithmeticJet.GroupTower ArithmeticJet.Reflection

variable {σ : Type*} {p : ℕ} [Fact p.Prime]

/-- Every nonzero residue has a lift at precision one. -/
theorem solvesAt_one (f : R σ p →+* R σ p)
    (hf : ∀ x, reduction σ p (f x) = reduction σ p x ^ p)
    (g : K σ p) (hg : g ≠ 0) : SolvesAt σ p f 1 g := by
  obtain ⟨a,ha⟩ := reduction_surjective σ p g
  have hu : IsUnit a := (IsLocalRing.residue_ne_zero_iff_isUnit a).mp (ha.symm ▸ hg)
  refine ⟨a,hu,ha,?_⟩
  rw [pow_one, ← reduction_eq_zero, map_sub, map_pow, hf, sub_self]

theorem all_residue_powers_survive (f : R σ p →+* R σ p)
    (hf : ∀ x, reduction σ p (f x) = reduction σ p x ^ p)
    (n : ℕ) (g : (K σ p)ˣ) :
    g^(p^n) ∈ SolvesSubgroup σ p f n := by
  apply (solvesSubgroup_iff σ p f n _).mpr
  rw [show n+1=0+n+1 by omega]
  exact (localized_iterated_power_reflection σ p f hf 0 n g).mpr
    (solvesAt_one f hf (g : K σ p) g.ne_zero)

/-- The zero residue admits only the zero solution class at each precision,
even before requiring witnesses to be units. -/
theorem localized_zero_only (f : R σ p →+* R σ p)
    (hf : ∀ x, reduction σ p (f x) = reduction σ p x ^ p)
    (n : ℕ) (F : R σ p)
    (hF : (p : R σ p)^(n+1) ∣ f F - F^p) (h0 : reduction σ p F = 0) :
    (p : R σ p)^(n+1) ∣ F := by
  have hzero : (p : R σ p)^(n+1) ∣ f 0 - 0^p := by
    simp [zero_pow (Fact.out : p.Prime).ne_zero]
  simpa only [sub_zero] using uniqueness (Fact.out : p.Prime) (prime_ne_zero σ p)
    (reduction σ p) f (reduction_eq_zero σ p) hf n hF hzero
    (h0.trans (map_zero _).symm)

theorem polynomial_zero_only (f : A σ p →+* A σ p)
    (hf : ∀ x, baseReduction σ p (f x) = baseReduction σ p x ^ p)
    (n : ℕ) (F : A σ p)
    (hF : (p : A σ p)^(n+1) ∣ f F - F^p) (h0 : baseReduction σ p F = 0) :
    (p : A σ p)^(n+1) ∣ F := by
  have hzero : (p : A σ p)^(n+1) ∣ f 0 - 0^p := by
    simp [zero_pow (Fact.out : p.Prime).ne_zero]
  simpa only [sub_zero] using polynomial_lift_unique n f hf F 0 hF hzero
    (h0.trans (map_zero _).symm)

/-- The subgroup identity S_(k+1) ∩ K^p = S_k^p. -/
theorem localized_reflection_subgroups (f : R σ p →+* R σ p)
    (hf : ∀ x, reduction σ p (f x) = reduction σ p x ^ p) (n : ℕ) :
    (SolvesSubgroup σ p f n).map (powMonoidHom p) =
      SolvesSubgroup σ p f (n+1) ⊓ (powMonoidHom p : (K σ p)ˣ →* (K σ p)ˣ).range := by
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨(solvesSubgroup_reflect σ p f hf n g).mpr hg,⟨g,rfl⟩⟩
  · rintro ⟨hx,g,rfl⟩
    exact ⟨g,(solvesSubgroup_reflect σ p f hf n g).mp hx,rfl⟩

#print axioms localized_reflection_subgroups
#print axioms all_residue_powers_survive
#print axioms localized_zero_only
#print axioms polynomial_zero_only

end ArithmeticJet.LocalizedModel
