import FirstLayerMatrix
import FirstLayerLift
import FirstLayerRational
import RationalReduction
import PaperTower

namespace ArithmeticJet.FirstLayer
open MvPolynomial ArithmeticJet.LocalizedModel

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {p : ℕ} [Fact p.Prime]

/-- The manuscript's first-layer criterion over the rational residue field. -/
theorem rational_first_layer_iff
    (B : σ → A σ p) (g : K σ p) (hg : g ≠ 0) :
    let P := ResiduePolys σ p
    let e := algebraMap P (FractionRing P)
    let f := residueFieldEquiv σ p g
    let C := fun i => MvPolynomial.map (PadicInt.toZMod (p := p)) (B i)
    let u := fun i => fractionPDeriv (p := p) i f / f
    SolvesAt σ p (localizedLift σ p (polynomialLift p B) (general_lift_frobenius B)) 2 g ↔
      ∀ j, ∑ i, e (obstructionMatrix C j i) * (u i)^p = u j := by
  classical
  dsimp only
  let Φ : R σ p →+* R σ p := localizedLift σ p (polynomialLift p B) (general_lift_frobenius B)
  let E := residueFieldEquiv σ p
  obtain ⟨H,N,hH,hN,hprod⟩ := clear_denominator g hg p (Fact.out : p.Prime).pos
  let G := Units.mk0 g hg
  let U := Units.mk0 (baseReduction σ p N) hN
  have hU₀ : SolvesAt σ p Φ 1 (U : K σ p) := by
    obtain ⟨a,ha⟩ := reduction_surjective σ p (U : K σ p)
    have hu : IsUnit a := (IsLocalRing.residue_ne_zero_iff_isUnit a).mp (ha.symm ▸ U.ne_zero)
    refine ⟨a,hu,ha,?_⟩
    rw [pow_one,← reduction_eq_zero, map_sub, map_pow,
      localizedLift_residue σ p (polynomialLift p B) (general_lift_frobenius B),sub_self]
  have hU : U^p ∈ SolvesSubgroup σ p Φ 1 := by
    apply (solvesSubgroup_reflect σ p Φ
      (localizedLift_residue σ p (polynomialLift p B) (general_lift_frobenius B)) 0 U).mpr
    exact (solvesSubgroup_iff σ p Φ 0 U).mpr hU₀
  have hmem : G ∈ SolvesSubgroup σ p Φ 1 ↔ G * U^p ∈ SolvesSubgroup σ p Φ 1 := by
    constructor
    · intro hh
      exact (SolvesSubgroup σ p Φ 1).mul_mem hh hU
    · intro hh
      have ht := (SolvesSubgroup σ p Φ 1).mul_mem hh ((SolvesSubgroup σ p Φ 1).inv_mem hU)
      rwa [mul_inv_cancel_right] at ht
  have hP : SolvesAt σ p Φ 2 g ↔ SolvesAt σ p Φ 2 (baseReduction σ p H) := by
    rw [solvesSubgroup_iff,solvesSubgroup_iff,Units.val_mul,Units.val_pow_eq_pow_val] at hmem
    change SolvesAt σ p Φ 2 g ↔ SolvesAt σ p Φ 2 (g * baseReduction σ p N ^ p) at hmem
    rwa [hprod] at hmem
  obtain ⟨D,hD⟩ := general_lift_level_one B H
  have hc := polynomial_log_matrix_iff B (general_lift_frobenius B) H D hH hD
  dsimp only at hc
  rw [hP,hc]
  let P := ResiduePolys σ p
  let e := algebraMap P (FractionRing P)
  let a := E g
  let b := E (baseReduction σ p N)
  let f : P := MvPolynomial.map PadicInt.toZMod H
  have ha : a ≠ 0 := (map_ne_zero_iff _ E.injective).mpr hg
  have hb : b ≠ 0 := (map_ne_zero_iff _ E.injective).mpr hN
  have he : a * b^p = e f := by
    change E g * E (baseReduction σ p N)^p =
      algebraMap (ResiduePolys σ p) (FractionRing (ResiduePolys σ p))
        (MvPolynomial.map PadicInt.toZMod H)
    rw [← residueFieldEquiv_baseReduction H]
    simpa only [map_mul,map_pow] using congrArg E hprod
  have hz (i : σ) : fractionPDeriv (p := p) i (b^p) = 0 :=
    (fractionPDeriv_kernel (p := p) (b^p)).2 ⟨b,rfl⟩ i
  have hlog (i : σ) : e (pderiv i f) / e f = fractionPDeriv (p := p) i a / a := by
    rw [← fractionPDeriv_algebraMap, ← he, fractionPDeriv_mul, hz,mul_zero,add_zero]
    exact mul_div_mul_right _ _ (pow_ne_zero _ hb)
  let C (i : σ) : P := MvPolynomial.map PadicInt.toZMod (B i)
  change (∀ j, ∑ i, e (obstructionMatrix C j i) * (e (pderiv i f) / e f)^p =
      e (pderiv j f) / e f) ↔
    (∀ j, ∑ i, e (obstructionMatrix C j i) * (fractionPDeriv (p := p) i a / a)^p =
      fractionPDeriv (p := p) j a / a)
  simp_rw [hlog]

#print axioms rational_first_layer_iff

end ArithmeticJet.FirstLayer
