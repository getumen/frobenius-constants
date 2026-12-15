
import ArithmeticJet
import PaperDescent
import PaperDiagonal
import DiagonalDerivative

namespace ArithmeticJet.LocalizedModel
open MvPolynomial ArithmeticJet.Diagonal
variable {σ : Type*} {p : ℕ} [Fact p.Prime]

/-- The k=2 polynomial normal form for diagonal perturbations starting at p². -/
theorem diagonal_base_polynomial (order : MonomialOrder σ)
    (m : σ → ℕ) (hm : ∀ i, 2 ≤ m i) (active : σ → Bool)
    (B : A σ p) (hB : baseReduction σ p B ≠ 0)
    (h : SolvesAt σ p (diagonalLocal m (fun i => by have := hm i; omega) active) 2
      (baseReduction σ p B)) :
    ∃ (r : σ →₀ ℕ) (H : A σ p), (∀ i, r i < p) ∧
      baseReduction σ p B = baseReduction σ p (monomial r 1 * H^p) := by
  let hm0 : ∀ i, 0 < m i := fun i => by have := hm i; omega
  let f : A σ p →+* A σ p := diagonalPhi p m active
  obtain ⟨F, hF, hsol⟩ := (polynomial_descent σ p f
    (diagonal_base_reduction m hm0 active) B hB 1).1 h
  have hC : ∀ c : ℤ_[p], f (C c) = C c := by
    intro c
    simp [f,diagonalPhi]
  have hx : ∀ i, (p : A σ p)^2 ∣ f (X i) - X i^p := by
    intro i
    change (p : A σ p)^2 ∣ diagonalPhi p m active (X i) - X i^p
    rw [diagonalPhi_X,add_sub_cancel_left]
    split
    · exact (pow_dvd_pow (p : A σ p) (hm i)).mul_right _
    · simp
  have hclose := lift_sub_expand_dvd p f hC hx F
  have hstd : (p : A σ p)^2 ∣ expand p F-F^p := by
    rw [show expand p F-F^p=(f F-F^p)-(f F-expand p F) by ring]
    exact hsol.sub hclose
  obtain ⟨r,H,hr,hFH⟩ := (ArithmeticJet.padic_classification order 1 F).1 hstd
  have hh : (p : A σ p) ∣ F - monomial r 1 * H^p := by
    simpa using (pow_dvd_pow (p : A σ p) (by decide : 1≤1+1)).trans hFH
  have he := (baseReduction_dvd σ p _).2 hh
  rw [map_sub,sub_eq_zero] at he
  refine ⟨r,H,?_,hF.symm.trans he⟩
  intro i
  simpa using hr i

theorem diagonal_base_coeff_polynomial (order : MonomialOrder σ) [Fintype σ]
    (m : σ → ℕ) (hm : ∀ i, 2 ≤ m i) (active : σ → Bool)
    (B : A σ p) (hB : baseReduction σ p B ≠ 0)
    (h : SolvesAt σ p (diagonalLocal m (fun i => by have := hm i; omega) active) 2
      (baseReduction σ p B)) :
    ∃ (b : σ → ℕ) (H : MvPolynomial σ (ZMod p)), (∀ i, b i < p) ∧
      map PadicInt.toZMod B =
        (∏ i, (X i : MvPolynomial σ (ZMod p))^(b i)) * H^p := by
  classical
  obtain ⟨r,H,hr,hred⟩ := diagonal_base_polynomial order m hm active B hB h
  have hh := congrArg (residueFieldEquiv σ p) hred
  rw [residueFieldEquiv_baseReduction,residueFieldEquiv_baseReduction] at hh
  have hcoeff := (IsFractionRing.injective (MvPolynomial σ (ZMod p)) _ hh)
  simp only [map_mul,map_pow,map_monomial,map_one] at hcoeff
  have hmono : monomial r (1 : ZMod p) = ∏ i : σ, (X i : MvPolynomial σ (ZMod p))^r i := by
    rw [← prod_X_pow_eq_monomial]
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi,pow_zero]
  rw [hmono] at hcoeff
  exact ⟨r,map PadicInt.toZMod H,hr,hcoeff⟩

#print axioms diagonal_base_polynomial
#print axioms diagonal_base_coeff_polynomial

end ArithmeticJet.LocalizedModel

