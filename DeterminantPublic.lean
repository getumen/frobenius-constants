import DeterminantLinearSystem
import DeterminantCoefficient
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

namespace ArithmeticJet.Determinant
open MvPolynomial ArithmeticJet.FirstLayer ArithmeticJet.LocalizedModel
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime]
local notation "B" => MvPolynomial σ (ZMod p)
local notation "L" => FractionRing B

/-- The choice of normalized factors requires no extra mathematical
hypothesis on the residue polynomial ring. -/
noncomputable abbrev residueNormalization : NormalizationMonoid B :=
  UniqueFactorizationMonoid.normalizationMonoid

/-- The first layer for a polynomial Frobenius lift is exactly reconstructed
from the kernel of a prime-field linear map on its determinant factors. -/
theorem paper_determinant_linear_reconstruction
    (T : σ → A σ p) (g : ArithmeticJet.LocalizedModel.K σ p) (hg : g ≠ 0) :
    letI : NormalizationMonoid B := residueNormalization
    let H := fun i => MvPolynomial.map (PadicInt.toZMod (p:=p)) (T i)
    SolvesAt σ p (localizedLift σ p (polynomialLift p T) (general_lift_frobenius T)) 2 g ↔
      ∃ (a : {P // P ∈ determinantFactors H} → ZMod p) (z : L),
        determinantLinearSystem H a = 0 ∧
        residueFieldEquiv σ p g = determinantRepresentative H (determinantExtend H a) * z^p := by
  letI : NormalizationMonoid B := residueNormalization
  exact paper_first_layer_finite_linear_reconstruction T g hg

/-- The exact coefficient of the obstruction determinant, in the same
matrix convention used for the first-layer equation. -/
theorem obstructionMatrix_det_coeff (H : σ → B) :
    coeff (∑ i : σ, Finsupp.single i (p-1))
      (show Matrix σ σ B from obstructionMatrix H).det = 1 := by
  have he : (show Matrix σ σ B from obstructionMatrix H) = firstLayerMatrix H := by
    apply Matrix.ext
    intro j i
    simp [obstructionMatrix,firstLayerMatrix,eq_comm]
  rw [he]
  exact firstLayer_det_coeff H


/-- Compress the rational-vector equations to a finite matrix over the
prime field by taking coordinates in their finite-dimensional image. -/
noncomputable def determinantPrimeFieldMatrix (H : σ → B) :
    letI : NormalizationMonoid B := residueNormalization
    Matrix (Fin (Module.finrank (ZMod p) (LinearMap.range (determinantLinearSystem H))))
      {P // P ∈ determinantFactors H} (ZMod p) := by
  classical
  letI : NormalizationMonoid B := residueNormalization
  let f := determinantLinearSystem H
  exact LinearMap.toMatrix'
    ((Module.finBasis (ZMod p) (LinearMap.range f)).equivFun.toLinearMap.comp f.rangeRestrict)

theorem determinantPrimeFieldMatrix_kernel (H : σ → B) :
    letI : NormalizationMonoid B := residueNormalization
    ∀ a : {P // P ∈ determinantFactors H} → ZMod p,
      (determinantPrimeFieldMatrix H).mulVec a = 0 ↔ determinantLinearSystem H a = 0 := by
  classical
  letI : NormalizationMonoid B := residueNormalization
  intro a
  change (LinearMap.toMatrix'
    ((Module.finBasis (ZMod p) (LinearMap.range (determinantLinearSystem H))).equivFun.toLinearMap.comp
      (determinantLinearSystem H).rangeRestrict)).mulVec a = 0 ↔ _
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix', LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
  constructor
  · exact fun h => congrArg Subtype.val h
  · exact fun h => Subtype.ext h

theorem paper_determinant_prime_field_reconstruction
    (T : σ → A σ p) (g : ArithmeticJet.LocalizedModel.K σ p) (hg : g ≠ 0) :
    letI : NormalizationMonoid B := residueNormalization
    let H := fun i => MvPolynomial.map (PadicInt.toZMod (p:=p)) (T i)
    SolvesAt σ p (localizedLift σ p (polynomialLift p T) (general_lift_frobenius T)) 2 g ↔
      ∃ (a : {P // P ∈ determinantFactors H} → ZMod p) (z : L),
        (determinantPrimeFieldMatrix H).mulVec a = 0 ∧
        residueFieldEquiv σ p g = determinantRepresentative H (determinantExtend H a) * z^p := by
  letI : NormalizationMonoid B := residueNormalization
  dsimp only
  simp_rw [determinantPrimeFieldMatrix_kernel]
  exact paper_determinant_linear_reconstruction T g hg

#print axioms paper_determinant_prime_field_reconstruction
#print axioms paper_determinant_linear_reconstruction
#print axioms obstructionMatrix_det_coeff
end ArithmeticJet.Determinant
