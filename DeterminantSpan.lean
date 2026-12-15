import DeterminantPrime
import FirstLayerPaper
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ArithmeticJet.Determinant
open MvPolynomial ArithmeticJet.FirstLayer ArithmeticJet.LocalizedModel UniqueFactorizationMonoid
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime]
local notation "B" => MvPolynomial σ (ZMod p)
local notation "L" => FractionRing B
local notation "ι" => algebraMap B L

noncomputable def dlog (i : σ) (x : L) : L := fractionPDeriv (p := p) i x / x

omit [Fintype σ] [DecidableEq σ] in
theorem dlog_mul (i : σ) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    dlog i (x*y) = dlog i x + dlog i y := by
  unfold dlog
  rw [fractionPDeriv_mul]
  field_simp

omit [Fintype σ] [DecidableEq σ] in
theorem dlog_one (i : σ) : dlog i (1 : L) = 0 := by
  unfold dlog
  rw [← map_one ι, fractionPDeriv_algebraMap,pderiv_one]
  simp

omit [Fintype σ] [DecidableEq σ] in
theorem dlog_pow (i : σ) {x : L} (hx : x ≠ 0) (n : ℕ) :
    dlog i (x^n) = (n : L) * dlog i x := by
  induction n with
  | zero => simp [dlog_one]
  | succ n ih =>
    rw [pow_succ,dlog_mul i (pow_ne_zero _ hx) hx,ih,Nat.cast_succ,add_mul,one_mul]

omit [Fintype σ] [DecidableEq σ] in
theorem dlog_prod {α : Type*} (i : σ) (s : Finset α) (f : α → L)
    (hf : ∀ a ∈ s, f a ≠ 0) : dlog i (∏ a ∈ s, f a) = ∑ a ∈ s, dlog i (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dlog_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,dlog_mul,ih]
    · exact fun b hb => hf b (Finset.mem_insert_of_mem hb)
    · exact hf a (Finset.mem_insert_self a s)
    · exact Finset.prod_ne_zero_iff.mpr fun b hb => hf b (Finset.mem_insert_of_mem hb)

omit [Fintype σ] [DecidableEq σ] in
theorem dlog_div (i : σ) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    dlog i (x/y) = dlog i x - dlog i y := by
  rw [eq_sub_iff_add_eq,← dlog_mul i (div_ne_zero hx hy) hy,div_mul_cancel₀ _ hy]

omit [Fintype σ] [DecidableEq σ] in
theorem dlog_fracLog (i : σ) (F G : B) (hG : ι G ≠ 0) :
    dlog i (ι F / ι G) = fracLog F G i := by
  unfold dlog fracLog
  dsimp only
  rw [fractionPDeriv_div i F G hG,map_sub,map_mul,map_mul,map_mul]
  by_cases hF : ι F = 0
  · simp [hF]
  · field_simp

omit [Fintype σ] in
theorem dlog_normalizedFactors [NormalizationMonoid B]
    (i : σ) (F : B) (hF : F ≠ 0) (s : Finset B)
    (hs : (normalizedFactors F).toFinset ⊆ s)
    (hn : ∀ P ∈ s, P ≠ 0) :
    dlog i (ι F) = ∑ P ∈ s, ((normalizedFactors F).count P : L) * dlog i (ι P) := by
  classical
  have hA := (prod_normalizedFactors hF).symm
  obtain ⟨u,hu⟩ := hA
  have hU : IsUnit (u : B) := u.isUnit
  obtain ⟨z,hz,heu⟩ := (isUnit_iff_eq_C_of_isReduced).1 hU
  have hprod : (normalizedFactors F).prod ≠ 0 := by
    intro hz
    have hh := hu
    rw [hz] at hh
    exact (mul_ne_zero hF u.ne_zero) hh
  have hFu : ι F ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L)).2 hF
  have hUu : ι (u : B) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L)).2 u.ne_zero
  have hlogu : dlog i (ι (u : B)) = 0 := by
    rw [heu,dlog,fractionPDeriv_algebraMap,pderiv_C,map_zero,zero_div]
  have hlog := congrArg (fun x => dlog i (ι x)) hu
  change dlog i (ι (F * (u : B))) = dlog i (ι (normalizedFactors F).prod) at hlog
  rw [map_mul,dlog_mul i hFu hUu,hlogu,add_zero] at hlog
  rw [hlog,Finset.prod_multiset_count_of_subset _ _ hs, map_prod,dlog_prod]
  · apply Finset.sum_congr rfl
    intro P hP
    rw [map_pow,dlog_pow i ((map_ne_zero_iff _ (IsFractionRing.injective B L)).2 (hn P hP))]
  · intro P hP
    rw [map_pow]
    exact pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective B L)).2 (hn P hP))

/-- The finite family of candidate logarithmic derivatives. -/
noncomputable def determinantCombination [NormalizationMonoid B]
    (H : σ → B) (a : B → ZMod p) (i : σ) : L := by
  classical
  exact ∑ P ∈ (normalizedFactors (show Matrix σ σ B from obstructionMatrix H).det).toFinset,
    algebraMap (ZMod p) L (a P) * dlog i (ι P)

/-- A fixed logarithmic derivative lies in the finite span of the
logarithmic derivatives of the irreducible factors of the determinant. -/
theorem dlog_in_determinant_span [NormalizationMonoid B]
    (H : σ → B) (g : L) (hg : g ≠ 0)
    (h : ∀ j, dlog j g = ∑ l, ι (obstructionMatrix H j l) * (dlog l g)^p) :
    ∃ a : B → ZMod p, ∀ j, dlog j g = determinantCombination H a j := by
  classical
  let M : Matrix σ σ B := obstructionMatrix H
  obtain ⟨F,G,hG,rfl⟩ := IsFractionRing.div_surjective (A := B) g
  have hnG : G ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hG
  have hnF : F ≠ 0 := by
    intro hz
    exact hg (by simp [hz])
  have hFG (x : B) : ι x ≠ 0 ↔ x ≠ 0 := map_ne_zero_iff ι (IsFractionRing.injective B L)
  have hfixed : ∀ j, fracLog F G j = ∑ l, ι (M j l) * (fracLog F G l)^p := by
    simpa only [M,dlog_fracLog _ _ _ ((hFG G).2 hnG)] using h
  let fn := normalizedFactors F
  let gn := normalizedFactors G
  let dn := normalizedFactors M.det
  let s := fn.toFinset ∪ gn.toFinset ∪ dn.toFinset
  let a (P : B) : ZMod p := (fn.count P : ZMod p) - (gn.count P : ZMod p)
  have hFsub : fn.toFinset ⊆ s := fun P hP =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hP)
  have hGsub : gn.toFinset ⊆ s := fun P hP =>
    Finset.mem_union_left _ (Finset.mem_union_right _ hP)
  have hDsub : dn.toFinset ⊆ s := fun P hP => Finset.mem_union_right _ hP
  have hirr (P : B) (hP : P ∈ s) : Irreducible P := by
    rcases Finset.mem_union.1 hP with hfg | hd
    · rcases Finset.mem_union.1 hfg with hf | hg
      · exact irreducible_of_normalized_factor P (Multiset.mem_toFinset.1 hf)
      · exact irreducible_of_normalized_factor P (Multiset.mem_toFinset.1 hg)
    · exact irreducible_of_normalized_factor P (Multiset.mem_toFinset.1 hd)
  have hne (P : B) (hP : P ∈ s) : P ≠ 0 := (hirr P hP).ne_zero
  refine ⟨a,?_⟩
  intro j
  rw [dlog_div _ ((hFG F).2 hnF) ((hFG G).2 hnG),
    dlog_normalizedFactors j F hnF s hFsub hne,
    dlog_normalizedFactors j G hnG s hGsub hne,← Finset.sum_sub_distrib]
  change _ = ∑ P ∈ dn.toFinset, algebraMap (ZMod p) L (a P) * dlog j (ι P)
  conv_lhs =>
    enter [2,P]
    rw [← sub_mul]
    change ((fn.count P : L) - (gn.count P : L)) * dlog j (ι P)
    rw [← map_natCast (algebraMap (ZMod p) L),← map_natCast (algebraMap (ZMod p) L),← map_sub]
  symm
  apply Finset.sum_subset hDsub
  intro P hsP hdP
  suffices a P = 0 by rw [this,map_zero,zero_mul]
  by_contra ha
  have hi := hirr P hsP
  have hnorm : normalize P = P := by
    rcases Finset.mem_union.1 hsP with hfG | hD
    · rcases Finset.mem_union.1 hfG with hF | hG
      · exact normalize_normalized_factor P (Multiset.mem_toFinset.1 hF)
      · exact normalize_normalized_factor P (Multiset.mem_toFinset.1 hG)
    · exact normalize_normalized_factor P (Multiset.mem_toFinset.1 hD)
  have hca : a P = (multiplicity P F : ZMod p) - (multiplicity P G : ZMod p) := by
    have hc (x : B) (hx : x ≠ 0) : (normalizedFactors x).count P = multiplicity P x :=
      count_normalizedFactors_eq hi hnorm (pow_multiplicity_dvd _ _)
        ((FiniteMultiplicity.of_prime_left hi.prime hx).not_pow_dvd_of_multiplicity_lt (by omega))
    simp only [a,fn,gn,hc F hnF,hc G hnG]
  have hdvd : P ∣ M.det := determinant_support_irreducible M P F G hi hnF hnG
    (hca ▸ ha) hfixed
  apply hdP
  exact Multiset.mem_toFinset.2 ((mem_normalizedFactors_iff' (obstructionMatrix_det_ne_zero H)).2
    ⟨hi,hnorm,hdvd⟩)

/-- Manuscript-level determinant support, for any evaluation of the
rational residue as a quotient of nonzero polynomials. -/
theorem paper_determinant_support
    (T : σ → A σ p) (g : ArithmeticJet.LocalizedModel.K σ p) (hg : g ≠ 0)
    (hs : SolvesAt σ p (localizedLift σ p (polynomialLift p T) (general_lift_frobenius T)) 2 g)
    (P F G : B) (hP : Irreducible P) (hF : F ≠ 0) (hG : G ≠ 0)
    (hfrac : residueFieldEquiv σ p g = ι F / ι G)
    (hval : ((multiplicity P F : ZMod p) - (multiplicity P G : ZMod p)) ≠ 0) :
    P ∣ (show Matrix σ σ B from obstructionMatrix
      (fun i => MvPolynomial.map (PadicInt.toZMod (p:=p)) (T i))).det := by
  have h := (rational_first_layer_iff T g hg).1 hs
  dsimp only at h
  change (∀ j, ∑ i, _ * (dlog i (residueFieldEquiv σ p g))^p = dlog j (residueFieldEquiv σ p g)) at h
  simp_rw [hfrac, dlog_fracLog _ _ _
    ((map_ne_zero_iff _ (IsFractionRing.injective B L)).2 hG)] at h
  exact determinant_support_irreducible _ P F G hP hF hG hval (fun j => (h j).symm)

#print axioms dlog_normalizedFactors
#print axioms paper_determinant_support
#print axioms dlog_in_determinant_span
end ArithmeticJet.Determinant
