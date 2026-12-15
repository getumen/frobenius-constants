
import TowerReflection

/-! The exact normalized coefficient of the diagonal induction. -/
namespace ArithmeticJet.Diagonal
open ArithmeticJet.Reflection

section Normalized
variable {R K : Type*} [CommRing R] [Field K] {p : ℕ}
variable (hp : p.Prime) (rho : R →+* K)
variable (ker : ∀ x, rho x = 0 ↔ (p:R) ∣ x)

include hp ker in
theorem normalized_one_iterate (j : ℕ) (hj : 0 < j) (E : R) (t : ℕ) :
    ∃ D : R, (1 + (p:R)^j * E)^(p^t) = 1 + (p:R)^(j+t)*D ∧
      rho D = rho E + (if p=2 ∧ j=1 ∧ t≠0 then rho E^2 else 0) := by
  induction t with
  | zero => exact ⟨E, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨D,hD,hDred⟩ := ih
    obtain ⟨W,hW,hWred⟩ := normalized_power hp rho ker (j+t) (by omega) 1 D
    refine ⟨W, ?_, ?_⟩
    · rw [pow_succ, pow_mul, hD]
      have heq : j + (t + 1) = j + t + 1 := by omega
      rw [heq]
      have hh := eq_add_of_sub_eq hW
      simpa only [one_pow, add_comm] using hh
    · rw [map_one, one_pow, one_mul] at hWred
      rw [hWred,hDred]
      by_cases hz : t=0
      · subst t
        simp
      · have hjt : j+t ≠ 1 := by omega
        simp [hjt,hz]

include ker in
theorem normalized_nat_pow (j : ℕ) (hj : 0<j) (E : R) (b : ℕ) :
    ∃ D, (1 + (p:R)^j * E)^b = 1 + (p:R)^j * D ∧ rho D = (b:K) * rho E := by
  have hzero : rho (p:R) = 0 := (ker _).2 dvd_rfl
  induction b with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ b ih =>
    obtain ⟨D,hD,hDred⟩ := ih
    refine ⟨D+E+(p:R)^j*D*E, ?_, ?_⟩
    · rw [pow_succ,hD]
      ring
    · simp only [map_add,map_mul,map_pow,hzero,zero_pow hj.ne',zero_mul,add_zero,
        hDred,Nat.cast_succ]
      ring

include hp ker in
theorem normalized_coordinate (k m t b : ℕ) (hm : 2 ≤ m)
    (hprecision : k ≤ m+t) (E : R) :
    ∃ D, (1 + (p:R)^m * E)^(p^t*b) = 1+(p:R)^k*D ∧
      rho D = if m+t=k then (b:K)*rho E else 0 := by
  have hzero : rho (p:R) = 0 := (ker _).2 dvd_rfl
  obtain ⟨G,hG,hGred⟩ := normalized_one_iterate hp rho ker m (by omega) E t
  have he : rho G = rho E := by simpa [show m ≠ 1 by omega] using hGred
  obtain ⟨U,hU,hUred⟩ := normalized_nat_pow rho ker (m+t) (by omega) G b
  refine ⟨(p:R)^(m+t-k)*U, ?_, ?_⟩
  · rw [pow_mul,hG,hU,← mul_assoc,← pow_add, show k+(m+t-k)=m+t by omega]
  · change rho ((p:R)^(m+t-k)*U) = _
    by_cases hh : m+t=k
    · simp [hh,hUred,he]
    · have h' : m+t-k ≠ 0 := by omega
      simp [hh,h',hzero]

include ker in
theorem normalized_family {I : Type*} (S : Finset I) (k : ℕ) (hk : 0<k)
    (E : I → R) :
    ∃ D : R, (∏ i ∈ S, (1 + (p:R)^k * E i)) = 1+(p:R)^k*D ∧
      rho D = ∑ i ∈ S, rho (E i) := by
  classical
  have hzero : rho (p:R) = 0 := (ker _).2 dvd_rfl
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨D,hD,hDred⟩ := ih
    refine ⟨E i+D+(p:R)^k*E i*D, ?_, ?_⟩
    · rw [Finset.prod_insert hi,hD]
      ring
    · simp only [map_add,map_mul,map_pow,hzero,zero_pow hk.ne',zero_mul,add_zero,
        hDred,Finset.sum_insert hi]

include hp ker in
/-- Exact formula for the diagonal obstruction, retaining the crucial square
in characteristic two. The parameters are those in the candidate ratio
Phi(F)/F^p: the final factor corresponds to H and t_i = max(0,k-m_i). -/
theorem normalized_diagonal_defect {I : Type*} [Fintype I]
    (k : ℕ) (hk : 2 ≤ k) (m t b : I → ℕ) (hm : ∀ i, 2 ≤ m i)
    (hprecision : ∀ i, k ≤ m i + t i) (E : I → R) (W : R) :
    ∃ D : R,
      (∏ i, (1+(p:R)^(m i)*E i)^(p^(t i)*b i)) * (1+(p:R)*W)^(p^(k-1)) =
        1+(p:R)^k*D ∧
      rho D = (∑ i, if m i+t i=k then (b i:K)*rho (E i) else 0) +
        rho W + (if p=2 then rho W^2 else 0) := by
  classical
  have hzero : rho (p:R) = 0 := (ker _).2 dvd_rfl
  choose A hA hAred using (fun i : I =>
    normalized_coordinate hp rho ker k (m i) (t i) (b i) (hm i) (hprecision i) (E i))
  obtain ⟨D,hD,hDred⟩ := normalized_family rho ker Finset.univ k (by omega) A
  obtain ⟨U,hU,hUred⟩ := normalized_one_iterate hp rho ker 1 (by decide) W (k-1)
  refine ⟨D+U+(p:R)^k*D*U, ?_, ?_⟩
  · simp_rw [hA]
    rw [hD]
    have hU' : (1+(p:R)*W)^(p^(k-1)) = 1+(p:R)^k*U := by
      simpa only [pow_one, show 1+(k-1)=k by omega] using hU
    rw [hU']
    ring
  · have hk' : k-1 ≠ 0 := by omega
    have hk0 : k ≠ 0 := by omega
    simp only [map_add,map_mul,map_pow,hzero,zero_pow hk0,zero_mul,add_zero,
      hDred,hAred,hUred,true_and]
    by_cases hp2 : p = 2 <;> simp [hp2, hk', add_assoc]
#print axioms normalized_diagonal_defect

end Normalized

end ArithmeticJet.Diagonal

