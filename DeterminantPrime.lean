import DeterminantNonzero
import FirstLayerMatrix
import FirstLayerRational

namespace ArithmeticJet.Determinant
open MvPolynomial ArithmeticJet.FirstLayer
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime]
local notation "B" => MvPolynomial σ (ZMod p)
local notation "K" => FractionRing B

omit [Fintype σ] in
theorem irreducible_has_primitive_derivative (P : B) (hP : Irreducible P) :
    ∃ i, ¬ P ∣ pderiv i P := by
  classical
  have h : ∃ i, pderiv i P ≠ 0 := by
    by_contra hh
    push_neg at hh
    obtain ⟨Q,hQ⟩ := (polynomial_derivatives_zero_iff P).1 hh
    exact not_irreducible_pow (Fact.out : p.Prime).ne_one (hQ.symm ▸ hP)
  obtain ⟨i,hi⟩ := h
  refine ⟨i,?_⟩
  intro hd
  let S := ArithmeticJet.Diagonal.splitCoordinate (R := ZMod p) i
  have hd' := map_dvd S hd
  change S P ∣ S (pderiv i P) at hd'
  have hS : S (pderiv i P) = Polynomial.derivative (S P) :=
    ArithmeticJet.Diagonal.splitCoordinate_pderiv i P
  rw [hS] at hd'
  have hn : Polynomial.derivative (S P) ≠ 0 := by
    rw [← hS]
    exact (map_ne_zero_iff _ S.injective).2 hi
  have hp0 : (S P).natDegree ≠ 0 := by
    intro hzero
    apply hn
    rw [Polynomial.eq_C_of_natDegree_eq_zero hzero,Polynomial.derivative_C]
  exact (not_lt_of_ge (Polynomial.natDegree_le_of_dvd hd' hn))
    (Polynomial.natDegree_derivative_lt hp0)

theorem determinant_support_irreducible
    (M : Matrix σ σ B) (P F G : B) (hP : Irreducible P) (hF : F ≠ 0) (hG : G ≠ 0)
    (hc : ((multiplicity P F : ZMod p) - (multiplicity P G : ZMod p)) ≠ 0)
    (h : let ι := algebraMap B K
      ∀ j, fracLog F G j = ∑ l, ι (M j l) * (fracLog F G l)^p) : P ∣ M.det := by
  obtain ⟨i,hi⟩ := irreducible_has_primitive_derivative P hP
  apply determinant_support_multiplicity M P F G hP.prime hF hG _ i hi h
  intro hz
  apply hc
  apply C_injective (σ := σ) (R := ZMod p)
  simpa only [map_sub,map_natCast,map_zero] using hz

theorem obstructionMatrix_det_ne_zero (H : σ → B) :
    (show Matrix σ σ B from obstructionMatrix H).det ≠ 0 := by
  have he : (show Matrix σ σ B from obstructionMatrix H) = firstLayerMatrix H := by
    apply Matrix.ext
    intro j i
    simp [obstructionMatrix,firstLayerMatrix,eq_comm]
  rw [he]
  exact firstLayer_det_ne_zero H

#print axioms determinant_support_irreducible
#print axioms obstructionMatrix_det_ne_zero
end ArithmeticJet.Determinant
