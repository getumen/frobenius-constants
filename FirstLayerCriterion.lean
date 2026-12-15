import FirstLayerGeneral
import DiagonalRealization
import PaperDescent

namespace ArithmeticJet.FirstLayer
open MvPolynomial ArithmeticJet.Diagonal ArithmeticJet.Reflection ArithmeticJet.LocalizedModel

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {p : ℕ} [Fact p.Prime]

omit [Fintype σ] [DecidableEq σ] in
theorem polynomial_derivatives_zero_iff (F : MvPolynomial σ (ZMod p)) :
    (∀ i, pderiv i F = 0) ↔ ∃ H : MvPolynomial σ (ZMod p), H ^ p = F := by
  constructor
  · intro h
    classical
    let Q (s : σ →₀ ℕ) : σ →₀ ℕ := Finsupp.mapRange (fun z : ℕ => z / p) (by simp) s
    let H : MvPolynomial σ (ZMod p) := ∑ s ∈ F.support, monomial (Q s) (F.coeff s)
    have hs (s : σ →₀ ℕ) (hsF : s ∈ F.support) : p • Q s = s := by
      ext i
      have hc := congrArg (coeff s)
        (show X i * pderiv i F = 0 by rw [h, mul_zero])
      rw [coeff_euler,coeff_zero,mul_eq_zero] at hc
      have hd : p ∣ s i := (ZMod.natCast_eq_zero_iff _ _).mp
        (hc.resolve_right (mem_support_iff.mp hsF))
      change p * (s i / p) = s i
      rw [Nat.mul_comm,Nat.div_mul_cancel hd]
    refine ⟨H,?_⟩
    rw [← expand_zmod]
    conv_rhs => rw [F.as_sum]
    simp only [H,map_sum]
    apply Finset.sum_congr rfl
    intro s hsF
    rw [expand_monomial_exponents,hs s hsF]
  · rintro ⟨H,rfl⟩ i
    exact pderiv_pow_zmod_zero i H

omit [Fintype σ] [DecidableEq σ] in
theorem polynomial_first_layer_test
    (B : σ → A σ p)
    (hf : ∀ x : A σ p, baseReduction σ p (polynomialLift p B x) = baseReduction σ p x ^ p)
    (H D : A σ p) (hH : baseReduction σ p H ≠ 0)
    (hD : polynomialLift p B H - H^p = (p : A σ p)*D) :
    SolvesAt σ p (localizedLift σ p (polynomialLift p B) hf) 2 (baseReduction σ p H) ↔
      ∀ i, pderiv i (MvPolynomial.map PadicInt.toZMod D) = 0 := by
  let a : A σ p →+* R σ p := algebraMap _ _
  let Φ := localizedLift σ p (polynomialLift p B) hf
  have hl : Φ (a H) = a (polynomialLift p B H) :=
    Localization.localRingHom_to_map _ _ _ _ _
  have hD' : Φ (a H) - (a H)^p = (p : R σ p)^(0+1) * a D := by
    rw [hl]
    simpa only [pow_one,Nat.zero_add,map_sub,map_pow,map_mul,map_natCast] using congrArg a hD
  have hc := correction (Fact.out : p.Prime) (prime_ne_zero σ p) (reduction σ p) Φ
    (reduction_surjective σ p) (reduction_eq_zero σ p)
    (localizedLift_residue σ p (polynomialLift p B) hf) 0 (a H) (a D) hD'
  change Sol p (reduction σ p) Φ 2 (baseReduction σ p H) ↔
      ∃ z : K σ p, z^p = baseReduction σ p D at hc
  rw [solvesAt_iff σ p Φ _ _ hH,hc,polynomial_derivatives_zero_iff]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨G,hG⟩ := polynomial_root_descent σ p D z hz
    refine ⟨MvPolynomial.map PadicInt.toZMod G,IsFractionRing.injective (MvPolynomial σ (ZMod p)) (FractionRing (MvPolynomial σ (ZMod p))) ?_⟩
    have he := congrArg (residueFieldEquiv σ p) (show (baseReduction σ p G)^p =
        baseReduction σ p D by rw [hG,hz])
    simpa only [map_pow, residueFieldEquiv_baseReduction] using he
  · rintro ⟨h,hh⟩
    have hsurj : Function.Surjective (MvPolynomial.map (σ := σ) (PadicInt.toZMod (p := p))) :=
      MvPolynomial.map_surjective _ (ZMod.ringHom_surjective _)
    obtain ⟨G,hG⟩ := hsurj h
    refine ⟨baseReduction σ p G,(residueFieldEquiv σ p).injective ?_⟩
    rw [map_pow,residueFieldEquiv_baseReduction,residueFieldEquiv_baseReduction,hG,← map_pow,hh]

#print axioms polynomial_derivatives_zero_iff
#print axioms polynomial_first_layer_test

end ArithmeticJet.FirstLayer
