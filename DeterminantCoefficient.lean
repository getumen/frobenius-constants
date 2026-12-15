import DeterminantNonzero

namespace ArithmeticJet.Determinant
open MvPolynomial
open scoped Matrix
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime]
local notation "B" => MvPolynomial σ (ZMod p)

/-- The exact coefficient asserted in the manuscript's proof of nonvanishing. -/
theorem firstLayer_det_coeff (H : σ → B) :
    coeff (∑ i : σ, Finsupp.single i (p-1)) (firstLayerMatrix H).det = 1 := by
  classical
  have hz := firstLayer_scaled_det_coeff H
  change coeff _ (Matrix.of (fun i j => X j * (firstLayerMatrix H)ᵀ i j)).det = 1 at hz
  rw [Matrix.det_mul_row,Matrix.det_transpose] at hz
  have hm : (∏ i : σ, (X i : B)) = monomial (∑ i : σ, Finsupp.single i 1) 1 := by
    rw [monomial_sum_one]
    rfl
  rw [hm] at hz
  have he : (∑ i : σ, Finsupp.single i p) =
      (∑ i : σ, Finsupp.single i 1) + (∑ i : σ, Finsupp.single i (p-1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finsupp.single_add, Nat.add_comm, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
  simpa only [he,coeff_monomial_mul,one_mul] using hz

#print axioms firstLayer_det_coeff
end ArithmeticJet.Determinant
