import DiagonalDerivative

namespace ArithmeticJet.FirstLayer
open MvPolynomial

private theorem first_order_mul {R : Type*} [CommRing R]
    (p a a₀ da b b₀ db : R)
    (ha : p^2 ∣ a - a₀ - p*da) (hb : p^2 ∣ b - b₀ - p*db) :
    p^2 ∣ a*b - a₀*b₀ - p*(da*b₀+a₀*db) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  have ha' : a = a₀ + p*da + p^2*u := by linear_combination hu
  have hb' : b = b₀ + p*db + p^2*v := by linear_combination hv
  refine ⟨u*b + (a₀+p*da)*v + da*db, ?_⟩
  rw [ha', hb']
  ring

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

noncomputable def polynomialLift (p : ℕ) (B : σ → MvPolynomial σ R) :
    MvPolynomial σ R →+* MvPolynomial σ R :=
  eval₂Hom C (fun i => X i ^ p + (p : MvPolynomial σ R) * B i)

noncomputable def correctionTerm (p : ℕ) (B : σ → MvPolynomial σ R) (F : MvPolynomial σ R) :
    MvPolynomial σ R := ∑ i, B i * expand p (pderiv i F)

/-- First-order expansion of a polynomial Frobenius lift at the standard
substitution. Written with no dividing by p, so it holds over any base ring. -/
theorem polynomialLift_first_order (p : ℕ) (B : σ → MvPolynomial σ R)
    (F : MvPolynomial σ R) :
    (p : MvPolynomial σ R)^2 ∣ polynomialLift p B F - expand p F -
      (p : MvPolynomial σ R) * correctionTerm p B F := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp [correctionTerm,polynomialLift]
  | add F G hF hG =>
    have hc : correctionTerm p B (F+G) = correctionTerm p B F + correctionTerm p B G := by
      simp [correctionTerm, mul_add, Finset.sum_add_distrib]
    rw [map_add,map_add,hc]
    have hr : polynomialLift p B F + polynomialLift p B G - (expand p F + expand p G) -
        (p : MvPolynomial σ R) * (correctionTerm p B F + correctionTerm p B G) =
      (polynomialLift p B F - expand p F - (p : MvPolynomial σ R)*correctionTerm p B F) +
        (polynomialLift p B G - expand p G - (p : MvPolynomial σ R)*correctionTerm p B G) := by ring
    rw [hr]
    exact dvd_add hF hG
  | mul_X F j hF =>
    have hc : correctionTerm p B (F*X j) =
        correctionTerm p B F * expand p (X j) + expand p F * B j := by
      simp only [correctionTerm,pderiv_mul,map_add,map_mul,mul_add,Finset.sum_add_distrib]
      rw [Finset.sum_mul]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        ring
      · rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro i _ hij
          simp [pderiv_X_of_ne (Ne.symm hij)]
        · simp
    rw [map_mul,map_mul,hc]
    refine first_order_mul _ _ _ _ _ _ _ hF ?_
    simp [polynomialLift]

#print axioms polynomialLift_first_order

end ArithmeticJet.FirstLayer
