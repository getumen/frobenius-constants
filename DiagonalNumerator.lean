import DiagonalDerivative
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot

namespace ArithmeticJet.Diagonal
open MvPolynomial

section
variable {σ : Type*} {p : ℕ} [Fact p.Prime]

theorem pderiv_pow_zmod_zero (i : σ) (F : MvPolynomial σ (ZMod p)) :
    pderiv i (F ^ p) = 0 := by
  have hzero : (p : MvPolynomial σ (ZMod p)) = 0 := by
    rw [← map_natCast C p, CharP.cast_eq_zero (ZMod p) p, map_zero]
  rw [pderiv_pow,hzero,zero_mul,zero_mul]

/-- Denominator-cleared obstruction: Q is the product of other coordinate pth powers,
and A is the contribution not supported at the tested coordinate. -/
theorem numerator_defect_derivative 
    (i : σ) (c : ZMod p) (Q H D A V : MvPolynomial σ (ZMod p))
    (hQ : pderiv i Q = 0) (hA : pderiv i A = 0) 
    (hQ0 : Q ≠ 0) (hH0 : H ≠ 0)
    (hV : (C c * X i * Q + A) * (H^p)^2 + D * H^p * (X i)^p * Q +
      (if p=2 then D^2 * (X i)^p * Q else 0) = V^p) :
    C c * H^p + (X i)^p * pderiv i D = 0 := by
  have h := congrArg (pderiv i) hV
  have heps : pderiv i (if p=2 then D^2 * (X i)^p * Q else 0) = 0 := by
    split
    · rename_i he
      have hD : pderiv i (D^2) = 0 := by
        rw [← he]
        exact pderiv_pow_zmod_zero i D
      simp only [pderiv_mul,hD,pderiv_pow_zmod_zero,hQ,zero_mul,mul_zero,zero_add]
    · exact map_zero _
  simp only [map_add,pderiv_mul,pderiv_C,pderiv_X_self,pderiv_pow_zmod_zero,
    hA,hQ,heps,zero_mul,mul_zero,mul_one,zero_add,add_zero] at h
  rw [← pow_mul, Nat.mul_comm p 2, pow_mul, pderiv_pow_zmod_zero, mul_zero, add_zero] at h
  have hf : Q * H^p * (C c * H^p + (X i)^p * pderiv i D) = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp hf).resolve_left (mul_ne_zero hQ0 (pow_ne_zero _ hH0))
end


section
variable {σ : Type*} {p : ℕ} [Fact p.Prime]
local notation "B" => MvPolynomial σ (ZMod p)

theorem pow_numerator_descends [IsIntegrallyClosed B] (N : B) (v : FractionRing B)
    (h : algebraMap B (FractionRing B) N = v^p) :
    ∃ V : B, N = V^p := by
  have hi : IsIntegral B (v^p) := by
    rw [← h]
    exact isIntegral_algebraMap
  obtain ⟨V,hV⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := B) (K := FractionRing B) (Fact.out : p.Prime).pos hi
  refine ⟨V, IsFractionRing.injective B (FractionRing B) ?_⟩
  rw [h,map_pow,hV]

theorem prod_coordinate_powers_pderiv_zero (s : Finset σ) (i : σ) :
    pderiv i (∏ j ∈ s, (X j : B)^p) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj,pderiv_mul,ih,pderiv_pow_zmod_zero,zero_mul,mul_zero,add_zero]

theorem finite_numerator_derivative [Fintype σ] [DecidableEq σ]
    (i : σ) (c : σ → ZMod p) (H D V : B) (hH : H ≠ 0)
    (hV : let P := ∏ j, (X j : B)^p
          let U := ∑ j, C (c j) * X j * ∏ l ∈ Finset.univ.erase j, (X l : B)^p
          U * (H^p)^2 + D * H^p * P + (if p=2 then D^2 * P else 0) = V^p) :
    C (c i) * H^p + (X i)^p * pderiv i D = 0 := by
  classical
  let Q := ∏ j ∈ Finset.univ.erase i, (X j : B)^p
  let term (j : σ) := C (c j) * X j * ∏ l ∈ Finset.univ.erase j, (X l : B)^p
  let A := ∑ j ∈ Finset.univ.erase i, term j
  have hQ : pderiv i Q = 0 := prod_coordinate_powers_pderiv_zero _ _
  have hQn : Q ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun j _ => pow_ne_zero _ (X_ne_zero j))
  have hA : pderiv i A = 0 := by
    simp only [A,map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    simp only [term,pderiv_mul,pderiv_C,pderiv_X_of_ne hji,prod_coordinate_powers_pderiv_zero,
      zero_mul,mul_zero,zero_add]
  have hP : (∏ j, (X j : B)^p) = (X i)^p * Q := by
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hU : (∑ j, term j) = C (c i) * X i * Q + A := by
    change (∑ j, term j) = term i + A
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  dsimp only at hV
  change (∑ j, term j) * (H^p)^2 + D * H^p * (∏ j, (X j : B)^p) +
    (if p=2 then D^2 * (∏ j, (X j : B)^p) else 0) = V^p at hV
  rw [hP,hU,← mul_assoc (D * H^p)] at hV
  have hv' : (C (c i) * X i * Q + A) * (H^p)^2 + D * H^p * (X i)^p * Q +
      (if p=2 then D^2 * (X i)^p * Q else 0) = V^p := by
    simpa only [mul_assoc] using hV
  exact numerator_defect_derivative i (c i) Q H D A V hQ hA hQn hH hv'
end


section
variable {σ : Type*} {p : ℕ} [Fact p.Prime]
local notation "B" => MvPolynomial σ (ZMod p)
local notation "L" => FractionRing B
local notation "ι" => algebraMap B L

theorem fraction_obstruction_numerator [Fintype σ] [DecidableEq σ]
    (c : σ → ZMod p) (H D : B) (hH : H ≠ 0) (v : L)
    (hv : v^p = (∑ j, ι (C (c j)) * (ι (X j) / (ι (X j))^p)) +
      ι D / (ι H)^p + (if p=2 then (ι D / (ι H)^p)^2 else 0)) :
    let P := ∏ j, (X j : B)^p
    let U := ∑ j, C (c j) * X j * ∏ l ∈ Finset.univ.erase j, (X l : B)^p
    ι (U * (H^p)^2 + D * H^p * P + (if p=2 then D^2 * P else 0)) =
      (v * ι ((∏ j, (X j : B)) * H^2))^p := by
  classical
  dsimp only
  let P := ∏ j, (X j : B)^p
  let R := ∏ j, (X j : B)
  let U (j : σ) := C (c j) * X j * ∏ l ∈ Finset.univ.erase j, (X l : B)^p
  change ι ((∑ j, U j) * (H^p)^2 + D * H^p * P +
      (if p=2 then D^2 * P else 0)) = (v * ι (R * H^2))^p
  have hι := IsFractionRing.injective B L
  have hHn : ι H ≠ 0 := (map_ne_zero_iff ι hι).2 hH
  have hXn (j : σ) : ι (X j) ≠ 0 := (map_ne_zero_iff ι hι).2 (X_ne_zero j)
  have hR : R^p = P := by
    simp only [R,P,Finset.prod_pow]
  have hpow : (ι (R * H^2))^p = (ι H ^ p)^2 * ι P := by
    rw [← map_pow,mul_pow,hR,← pow_mul, Nat.mul_comm 2 p,pow_mul,mul_comm,map_mul,map_pow,map_pow]
  have hterm (j : σ) : (ι (C (c j)) * (ι (X j) / ι (X j)^p)) * ι P = ι (U j) := by
    have he : P = (X j)^p * ∏ l ∈ Finset.univ.erase j, (X l : B)^p :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    rw [he]
    simp only [U,map_mul,map_pow]
    field_simp
  have hs : (∑ j, ι (C (c j)) * (ι (X j) / ι (X j)^p)) *
      ((ι H^p)^2 * ι P) = ι (∑ j, U j) * (ι H^p)^2 := by
    rw [mul_comm ((ι H^p)^2) (ι P), ← mul_assoc]
    simp only [Finset.sum_mul,map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    linear_combination congrArg (fun x : L => x * (ι H^p)^2) (hterm j)
  have hD1 : (ι D / (ι H)^p) * ((ι H^p)^2 * ι P) = ι (D * H^p * P) := by
    simp only [map_mul,map_pow]
    field_simp
  have hD2 : (ι D / (ι H)^p)^2 * ((ι H^p)^2 * ι P) = ι (D^2 * P) := by
    simp only [map_mul,map_pow]
    field_simp
  rw [mul_pow,hpow,hv,add_mul,add_mul,hs,hD1]
  by_cases he : p=2
  · rw [if_pos he,if_pos he,map_add,map_add,hD2]
    simp only [map_mul,map_pow]
  · simp only [if_neg he,zero_mul,add_zero,map_add,map_mul,map_pow]

/-- Differential constraint forced by the existence of a correcting pth root. -/
theorem fraction_obstruction_derivative [Fintype σ] [DecidableEq σ]
    (i : σ) (c : σ → ZMod p) (H D : B) (hH : H ≠ 0)
    (h : ∃ v : L, v^p = (∑ j, ι (C (c j)) * (ι (X j) / (ι (X j))^p)) +
      ι D / (ι H)^p + (if p=2 then (ι D / (ι H)^p)^2 else 0)) :
    C (c i) * H^p + (X i)^p * pderiv i D = 0 := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨V,hV⟩ := pow_numerator_descends _ _ (fraction_obstruction_numerator c H D hH v hv)
  exact finite_numerator_derivative i c H D V hH hV
end

#print axioms fraction_obstruction_numerator
#print axioms fraction_obstruction_derivative
end ArithmeticJet.Diagonal

