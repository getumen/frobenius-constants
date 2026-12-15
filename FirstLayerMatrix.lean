import FirstLayerCriterion

namespace ArithmeticJet.FirstLayer
open MvPolynomial ArithmeticJet.LocalizedModel

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {p : ℕ} [Fact p.Prime]

abbrev ResiduePolys (σ : Type*) (p : ℕ) := MvPolynomial σ (ZMod p)

noncomputable def obstructionMatrix (B : σ → ResiduePolys σ p) (j i : σ) :
    ResiduePolys σ p :=
  (if j=i then X i ^ (p-1) else 0) + pderiv j (B i)

theorem polynomial_log_matrix_iff
    (B : σ → A σ p)
    (hf : ∀ x : A σ p, baseReduction σ p (polynomialLift p B x) = baseReduction σ p x ^ p)
    (H D : A σ p) (hH : baseReduction σ p H ≠ 0)
    (hD : polynomialLift p B H - H^p = (p : A σ p)*D) :
    let P := ResiduePolys σ p
    let f := MvPolynomial.map PadicInt.toZMod H
    let e := algebraMap P (FractionRing P)
    let C := fun i => MvPolynomial.map (PadicInt.toZMod (p := p)) (B i)
    let u := fun i => e (pderiv i f) / e f
    SolvesAt σ p (localizedLift σ p (polynomialLift p B) hf) 2 (baseReduction σ p H) ↔
      ∀ j, ∑ i, e (obstructionMatrix C j i) * (u i)^p = u j := by
  classical
  dsimp only
  let P := ResiduePolys σ p
  let f : P := MvPolynomial.map PadicInt.toZMod H
  let e := algebraMap P (FractionRing P)
  let C (i : σ) : P := MvPolynomial.map PadicInt.toZMod (B i)
  have hne : e f ≠ 0 := by
    intro he
    apply hH
    apply (residueFieldEquiv σ p).injective
    rw [residueFieldEquiv_baseReduction,map_zero]
    exact he
  have hpPow : e f ^ (p-1) * e f = e f ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
  have hfPow (j : σ) : (e (pderiv j f) / e f) * (e f)^p =
      (e f)^(p-1) * e (pderiv j f) := by
    rw [← hpPow, mul_comm (e f ^ (p-1)) (e f), ← mul_assoc,
      div_mul_cancel₀ _ hne, mul_comm]
  have hJ (j : σ) :
      pderiv j (MvPolynomial.map PadicInt.toZMod D) =
       (∑ i, obstructionMatrix C j i * (pderiv i f)^p) - f^(p-1)*pderiv j f := by
    rw [general_defect_derivative B j H D hD]
    change _ = (∑ i, obstructionMatrix C j i * (pderiv i f)^p) - _
    have hs : (∑ i, (if j=i then X i^(p-1) else 0 : P) * (pderiv i f)^p) =
        X j^(p-1)*(pderiv j f)^p := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · simp
    simp only [obstructionMatrix,add_mul,Finset.sum_add_distrib,hs,C]
    ring
  rw [polynomial_first_layer_test B hf H D hH hD]
  apply forall_congr'
  intro j
  rw [hJ]
  let E := ∑ i, obstructionMatrix C j i * (pderiv i f)^p
  change E - f^(p-1)*pderiv j f = 0 ↔
    ∑ i, e (obstructionMatrix C j i) * (e (pderiv i f) / e f)^p = e (pderiv j f) / e f
  simp_rw [div_pow, ← mul_div_assoc]
  have hsum : (∑ i, e (obstructionMatrix C j i) * e (pderiv i f)^p) = e E := by
    simp [E]
  have halg : (∑ i, (e (obstructionMatrix C j i) * e (pderiv i f)^p) / e f ^ p) =
      e E / e f ^ p := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, hsum]
  rw [halg,div_eq_iff (pow_ne_zero _ hne),hfPow,sub_eq_zero]
  change E = f^(p-1)*pderiv j f ↔ e E = e f^(p-1)*e (pderiv j f)
  constructor
  · intro h
    rw [h,map_mul,map_pow]
  · intro h
    apply IsFractionRing.injective P (FractionRing P)
    simpa only [map_mul,map_pow] using h

#print axioms polynomial_log_matrix_iff

end ArithmeticJet.FirstLayer
