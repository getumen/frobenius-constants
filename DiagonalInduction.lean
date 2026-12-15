
import DiagonalIntegration

namespace ArithmeticJet.Diagonal
open MvPolynomial

/-- Numerical exponent update: when the new scalar obstruction vanishes,
each old exponent gains the additional required p-factor. The next digit
contributed by an Euler normal form is divisible by that factor already. -/
theorem exponent_update {p k m b r : ℕ} (hm : 2 ≤ m) (h : m ≤ k → p ∣ b) :
    ∃ b' : ℕ, p ^ (k - m) * b + p ^ (k - 1) * r = p ^ (k+1-m) * b' := by
  have hq : p ^ (k+1-m) ∣ p ^ (k-1) := pow_dvd_pow p (by omega)
  have hb : p ^ (k+1-m) ∣ p ^ (k-m) * b := by
    by_cases hm' : m ≤ k
    · have ht : k + 1 - m = k - m + 1 := by omega
      rw [ht,pow_succ]
      exact mul_dvd_mul_left _ (h hm')
    · have ht : k + 1 - m = 0 := by omega
      simp [ht]
  exact dvd_add hb (hq.mul_right r)

/-- Algebraic normal-form update for the polynomial residue. -/
theorem update_polynomial_normal_form {σ : Type*} [Fintype σ] {p k : ℕ}
    [Fact p.Prime] (hk : 2 ≤ k) (m b : σ → ℕ) (hm : ∀ i, 2 ≤ m i)
    (active : σ → Bool) (r : σ →₀ ℕ) (H J : MvPolynomial σ (ZMod p))
    (hen : H = monomial r 1 * J^p)
    (h : ∀ i, active i = true → m i ≤ k → (b i : ZMod p) = 0) :
    ∃ b' : σ → ℕ,
      (∏ i, (X i : MvPolynomial σ (ZMod p)) ^
        (p^(if active i then k-m i else 0)*b i)) * H^(p^(k-1)) =
      (∏ i, (X i : MvPolynomial σ (ZMod p)) ^
        (p^(if active i then k+1-m i else 0)*b' i)) * J^(p^k) := by
  classical
  let q := p^(k-1)
  have hb (i : σ) : ∃ b', p^(if active i then k-m i else 0)*b i + q*r i =
      p^(if active i then k+1-m i else 0)*b' := by
    cases ha : active i with
    | false => exact ⟨b i+q*r i,by simp⟩
    | true =>
      simp only [if_true]
      exact exponent_update (hm i) (fun hmi => (ZMod.natCast_eq_zero_iff _ _).mp (h i ha hmi))
  choose B hB using hb
  refine ⟨B,?_⟩
  change (∏ i, (X i : MvPolynomial σ (ZMod p)) ^
     (p^(if active i then k-m i else 0)*b i)) * H^q = _
  rw [hen,mul_pow, ←mul_assoc]
  have hmono : monomial r (1 : ZMod p) =
      ∏ i : σ, (X i : MvPolynomial σ (ZMod p)) ^ r i := by
    rw [←prod_X_pow_eq_monomial]
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi,pow_zero]
  rw [hmono,←Finset.prod_pow,←Finset.prod_mul_distrib]
  have hexp : p * q = p^k := by
    dsimp only [q]
    rw [mul_comm,←pow_succ,Nat.sub_add_cancel (by omega : 1≤k)]
  rw [←pow_mul,hexp]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [←pow_mul,Nat.mul_comm (r i) q,← pow_add,hB i]

#print axioms update_polynomial_normal_form
end ArithmeticJet.Diagonal

