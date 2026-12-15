import DeterminantLog

namespace ArithmeticJet.Determinant
open MvPolynomial
open scoped Matrix
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime]
local notation "B" => MvPolynomial σ (ZMod p)

theorem determinant_monomial_row_expansion
    {α : σ → Type*} [∀ i, Fintype (α i)]
    (e : ∀ i, α i → σ →₀ ℕ) (c : ∀ i, α i → ZMod p) (v : ∀ i, α i → σ → ZMod p) :
    let M : Matrix σ σ B := fun i j => ∑ t : α i, monomial (e i t) (c i t) * C (v i t j)
    M.det = ∑ f : ∀ i, α i,
      monomial (∑ i, e i (f i)) ((∏ i, c i (f i)) *
        (show Matrix σ σ (ZMod p) from fun i j => v i (f i) j).det) := by
  classical
  dsimp only
  let V (i : σ) (t : α i) : σ → B := fun j => monomial (e i t) (c i t) * C (v i t j)
  have hV : (fun i j => ∑ t : α i, V i t j) = (fun i => ∑ t : α i, V i t) := by
    funext i j
    simp only [Finset.sum_apply]
  change (show Matrix σ σ B from fun i j => ∑ t : α i, V i t j).det = _
  rw [hV]
  change Matrix.detRowAlternating.toMultilinearMap (fun i => ∑ t : α i, V i t) = _
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro f _
  change (show Matrix σ σ B from fun i j => monomial (e i (f i)) (c i (f i)) *
    C (v i (f i) j)).det = _
  let A : Matrix σ σ (ZMod p) := fun i j => v i (f i) j
  change (Matrix.of fun i j => monomial (e i (f i)) (c i (f i)) * (C.mapMatrix A) i j).det = _
  rw [Matrix.det_mul_column, ← RingHom.map_det]
  have hprod (s : Finset σ) :
      (∏ i ∈ s, monomial (e i (f i)) (c i (f i)) : B) =
         monomial (∑ i ∈ s, e i (f i)) (∏ i ∈ s, c i (f i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp only [Finset.prod_insert hi,Finset.sum_insert hi,ih,
        monomial_mul]
  rw [hprod, mul_comm _ (C A.det), C_mul_monomial, mul_comm]

private noncomputable def detChoiceExp (H : σ → B) (i : σ)
    (x : Option {k // k ∈ (H i).support}) : σ →₀ ℕ :=
  match x with
  | none => Finsupp.single i p
  | some k => k.1

private noncomputable def detChoiceCoeff (H : σ → B) (i : σ)
    (x : Option {k // k ∈ (H i).support}) : ZMod p :=
  match x with
  | none => 1
  | some k => coeff k.1 (H i)

private noncomputable def detChoiceVec (H : σ → B) (i : σ)
    (x : Option {k // k ∈ (H i).support}) (j : σ) : ZMod p :=
  match x with
  | none => if i=j then 1 else 0
  | some k => k.1 j

omit [Fintype σ] in
private theorem detChoice_cast (H : σ → B) (i j : σ)
    (x : Option {k // k ∈ (H i).support}) :
    ((detChoiceExp H i x j : ℕ) : ZMod p) =
      (if x = none then 0 else 1) * detChoiceVec H i x j := by
  cases x with
  | none =>
    by_cases hij : i=j <;> simp [detChoiceExp,detChoiceVec,hij]
  | some k => simp [detChoiceExp,detChoiceVec]

private theorem detChoice_dead (H : σ → B)
    (f : ∀ i, Option {k // k ∈ (H i).support})
    (h : (∑ i, detChoiceExp H i (f i)) = ∑ i, Finsupp.single i p)
    (hf : f ≠ fun _ => none) :
    (show Matrix σ σ (ZMod p) from fun i j => detChoiceVec H i (f i) j).det = 0 := by
  let A : Matrix σ σ (ZMod p) := fun i j => detChoiceVec H i (f i) j
  let w : σ → ZMod p := fun i => if f i = none then 0 else 1
  have hsum (j : σ) : ∑ i, w i * A i j = 0 := by
    have hj := congrArg (fun e : σ →₀ ℕ => (e j : ZMod p)) h
    change (((∑ i, detChoiceExp H i (f i)) j : ℕ) : ZMod p) =
      (((∑ i, Finsupp.single i p) j : ℕ) : ZMod p) at hj
    simp only [Finsupp.finset_sum_apply,Nat.cast_sum] at hj
    simp_rw [detChoice_cast H] at hj
    have he (i : σ) : ((Finsupp.single i p j : ℕ) : ZMod p) = 0 := by
      by_cases hij : i=j <;> simp [hij]
    simpa only [he, Finset.sum_const_zero] using hj
  have he : Matrix.vecMul w A = 0 := by
    ext j
    exact hsum j
  by_contra hn
  have hw := Matrix.eq_zero_of_vecMul_eq_zero hn he
  apply hf
  funext i
  by_contra hne
  have hi := congrFun hw i
  simp [w,hne] at hi

/-- The divided Frobenius matrix on the polynomial differentials. -/
noncomputable def firstLayerMatrix (H : σ → B) : Matrix σ σ B :=
  fun j i => (if i=j then (X i : B)^(p-1) else 0) + pderiv j (H i)

/-- Multiplying the rows by the variables shifts the special coefficient
to the monomial with every exponent p. Its coefficient is one. -/
theorem firstLayer_scaled_det_coeff (H : σ → B) :
    coeff (∑ i : σ, Finsupp.single i p)
      (Matrix.of (fun i j => X j * firstLayerMatrix H j i)).det = 1 := by
  classical
  let α (i : σ) := Option {k // k ∈ (H i).support}
  let e := detChoiceExp H
  let c := detChoiceCoeff H
  let v := detChoiceVec H
  have he (i j : σ) : X j * firstLayerMatrix H j i =
      ∑ t : α i, monomial (e i t) (c i t) * C (v i t j) := by
    rw [Fintype.sum_option]
    simp only [e,c,v,detChoiceExp,detChoiceCoeff,detChoiceVec,firstLayerMatrix,mul_add]
    congr 1
    · by_cases hij : i = j
      · subst j
        simp only [if_true,map_one,mul_one]
        rw [← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_le, X_pow_eq_monomial]
      · simp [hij]
    · have hB := (H i).as_sum
      nth_rw 1 [hB]
      simp only [map_sum,Finset.mul_sum,X_mul_pderiv_monomial,nsmul_eq_mul]
      rw [Finset.sum_coe_sort (H i).support
        (fun k => monomial k (coeff k (H i)) * C (k j : ZMod p))]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_comm _ (C _), map_natCast (C : ZMod p →+* B)]
  have he' : (Matrix.of (fun i j => X j * firstLayerMatrix H j i) : Matrix σ σ B) =
      (show Matrix σ σ B from fun i j => ∑ t : α i, monomial (e i t) (c i t) * C (v i t j)) := by
    apply Matrix.ext
    exact he
  rw [he',determinant_monomial_row_expansion e c v,coeff_sum]
  let f₀ : (i : σ) → α i := fun _ => none
  rw [Finset.sum_eq_single f₀]
  · simp only [f₀,e,c,v,detChoiceExp,detChoiceCoeff,detChoiceVec,Finset.prod_const_one,
      one_mul,coeff_monomial]
    have hm : (show Matrix σ σ (ZMod p) from fun i j => if i=j then 1 else 0) = 1 := by
      apply Matrix.ext
      intro i j
      simp [Matrix.one_apply]
    simp only [hm,Matrix.det_one, if_true]
  · intro f _ hf
    rw [coeff_monomial]
    split_ifs with hh
    · rw [detChoice_dead H f hh hf, mul_zero]
    · rfl
  · simp

theorem firstLayer_det_ne_zero (H : σ → B) : (firstLayerMatrix H).det ≠ 0 := by
  intro h
  have hz := firstLayer_scaled_det_coeff H
  change coeff _ (Matrix.of (fun i j => X j * (firstLayerMatrix H)ᵀ i j)).det = 1 at hz
  rw [Matrix.det_mul_row,Matrix.det_transpose,h,mul_zero,coeff_zero] at hz
  exact zero_ne_one hz

#print axioms determinant_monomial_row_expansion
#print axioms firstLayer_det_ne_zero
#print axioms detChoice_dead
end ArithmeticJet.Determinant
