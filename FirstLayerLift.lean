import FirstLayerCriterion

namespace ArithmeticJet.FirstLayer
open MvPolynomial ArithmeticJet.LocalizedModel
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime]

theorem general_lift_level_one (B : σ → A σ p) (H : A σ p) :
    (p : A σ p) ∣ polynomialLift p B H - H^p := by
  have hp2 : (p : A σ p) ∣ (p : A σ p)^2 := by
    rw [pow_two]; exact dvd_mul_right _ _
  have h := ((hp2.trans (polynomialLift_first_order p B H)).add
    (dvd_mul_right (p : A σ p) (correctionTerm p B H))).add (ArithmeticJet.padic_base H)
  convert h using 1
  ring

theorem general_lift_frobenius (B : σ → A σ p) (H : A σ p) :
    baseReduction σ p (polynomialLift p B H) = baseReduction σ p H ^ p := by
  have hn := (baseReduction_dvd σ p _).2 (general_lift_level_one B H)
  simpa only [map_sub,map_pow,sub_eq_zero] using hn

#print axioms general_lift_frobenius

end ArithmeticJet.FirstLayer
