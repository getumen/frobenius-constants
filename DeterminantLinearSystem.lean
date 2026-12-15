import DeterminantReconstruction

namespace ArithmeticJet.Determinant
open MvPolynomial ArithmeticJet.FirstLayer ArithmeticJet.LocalizedModel UniqueFactorizationMonoid
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime]
local notation "B" => MvPolynomial σ (ZMod p)
local notation "L" => FractionRing B
local notation "ι" => algebraMap B L

noncomputable def determinantFactors [NormalizationMonoid B] (H : σ → B) : Finset B := by
  classical
  exact (normalizedFactors (show Matrix σ σ B from obstructionMatrix H).det).toFinset

noncomputable def determinantCombinationLinear [NormalizationMonoid B] (H : σ → B) :
    ({P // P ∈ determinantFactors H} → ZMod p) →ₗ[ZMod p] (σ → L) where
  toFun a j := ∑ P, (a P) • dlog j (ι P.1)
  map_add' a b := by
    funext j
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c a := by
    funext j
    simp only [RingHom.id_apply,Pi.smul_apply,Finset.smul_sum,mul_smul,smul_eq_mul]

theorem determinantCombinationLinear_extend [NormalizationMonoid B]
    (H : σ → B) (a : B → ZMod p) (j : σ) :
    determinantCombinationLinear H (fun P => a P.1) j = determinantCombination H a j := by
  classical
  change (∑ P : {P // P ∈ determinantFactors H}, a P.1 • dlog j (ι P.1)) = _
  simp only [Algebra.smul_def]
  exact Finset.sum_coe_sort (determinantFactors H)
    (fun P => algebraMap (ZMod p) L (a P) * dlog j (ι P))

/-- The divided Frobenius semilinear operator is prime-field linear. -/
noncomputable def primeLinearFrobenius (H : σ → B) : (σ → L) →ₗ[ZMod p] (σ → L) where
  toFun u j := ∑ i, ι (obstructionMatrix H j i) * (u i)^p
  map_add' u v := by
    funext j
    simp only [Pi.add_apply,add_pow_char,mul_add,Finset.sum_add_distrib]
  map_smul' c u := by
    funext j
    simp only [RingHom.id_apply,Pi.smul_apply,Algebra.smul_def,mul_pow,← map_pow,
      ZMod.pow_card,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- The exact finite linear system on the irreducible determinant factors. -/
noncomputable def determinantLinearSystem [NormalizationMonoid B] (H : σ → B) :
    ({P // P ∈ determinantFactors H} → ZMod p) →ₗ[ZMod p] (σ → L) :=
  (primeLinearFrobenius H).comp (determinantCombinationLinear H) - determinantCombinationLinear H

theorem determinantLinearSystem_iff [NormalizationMonoid B]
    (H : σ → B) (a : B → ZMod p) :
    determinantLinearSystem H (fun P => a P.1) = 0 ↔
      ∀ j, determinantCombination H a j =
        ∑ i, ι (obstructionMatrix H j i) * (determinantCombination H a i)^p := by
  rw [determinantLinearSystem,LinearMap.sub_apply,sub_eq_zero]
  rw [funext_iff]
  simp only [LinearMap.comp_apply]
  constructor
  · intro h j
    have hj := h j
    change (∑ i, ι (obstructionMatrix H j i) * (determinantCombinationLinear H (fun P => a P.1) i)^p) =
      determinantCombinationLinear H (fun P => a P.1) j at hj
    simpa only [determinantCombinationLinear_extend] using hj.symm
  · intro h j
    change (∑ i, ι (obstructionMatrix H j i) * (determinantCombinationLinear H (fun P => a P.1) i)^p) =
      determinantCombinationLinear H (fun P => a P.1) j
    simpa only [determinantCombinationLinear_extend] using (h j).symm

noncomputable def determinantExtend [NormalizationMonoid B] (H : σ → B)
    (a : {P // P ∈ determinantFactors H} → ZMod p) : B → ZMod p := by
  classical
  exact fun P => if hP : P ∈ determinantFactors H then a ⟨P,hP⟩ else 0

theorem determinantExtend_eq [NormalizationMonoid B] (H : σ → B)
    (a : {P // P ∈ determinantFactors H} → ZMod p)
    (P : {P // P ∈ determinantFactors H}) : determinantExtend H a P.1 = a P := by
  simp [determinantExtend,P.2]

theorem determinantRepresentative_extend [NormalizationMonoid B] (H : σ → B)
    (a : B → ZMod p) :
    determinantRepresentative H (determinantExtend H (fun P => a P.1)) =
      determinantRepresentative H a := by
  classical
  unfold determinantRepresentative
  apply Finset.prod_congr rfl
  intro P hP
  rw [show determinantExtend H (fun Q => a Q.1) P = a P from
    determinantExtend_eq H (fun Q => a Q.1) ⟨P,hP⟩]

/-- Exact finite-dimensional coefficient search for the first quotient. -/
theorem paper_first_layer_finite_linear_reconstruction [NormalizationMonoid B]
    (T : σ → A σ p) (g : ArithmeticJet.LocalizedModel.K σ p) (hg : g ≠ 0) :
    let H := fun i => MvPolynomial.map (PadicInt.toZMod (p:=p)) (T i)
    SolvesAt σ p (localizedLift σ p (polynomialLift p T) (general_lift_frobenius T)) 2 g ↔
      ∃ (a : {P // P ∈ determinantFactors H} → ZMod p) (z : L),
        determinantLinearSystem H a = 0 ∧
        residueFieldEquiv σ p g = determinantRepresentative H (determinantExtend H a) * z^p := by
  classical
  dsimp only
  have hh := paper_first_layer_determinant_reconstruction T g hg
  dsimp only at hh
  rw [hh]
  let H := fun i => MvPolynomial.map (PadicInt.toZMod (p:=p)) (T i)
  constructor
  · rintro ⟨a,z,hz,ha⟩
    exact ⟨fun P => a P.1,z,(determinantLinearSystem_iff H a).2 ha,
      (determinantRepresentative_extend H a).symm ▸ hz⟩
  · rintro ⟨a,z,ha,hz⟩
    refine ⟨determinantExtend H a,z,hz,(determinantLinearSystem_iff H _).1 ?_⟩
    simpa only [determinantExtend_eq] using ha

#print axioms determinantLinearSystem_iff
#print axioms paper_first_layer_finite_linear_reconstruction
end ArithmeticJet.Determinant
