
import ArithmeticJet
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp

/-!
# Diagonal Frobenius lifts: explicit existence and the pole test

These lemmas address the existence direction in the diagonal realization
theorem and the evaluation argument at a coordinate divisor.
-/

namespace ArithmeticJet.Diagonal

theorem gain_from_precision {R : Type*} [CommRing R] {p m : ℕ}
    (hp : Nat.Prime p) (hm : 0 < m) {a b : R}
    (h : (p : R) ^ m ∣ a - b) (t : ℕ) :
    (p : R) ^ (m + t) ∣ a ^ (p ^ t) - b ^ (p ^ t) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have h1 : m + t - 1 + 1 = m + t := by omega
    have h2 : m + t - 1 + 2 = m + (t + 1) := by omega
    have h' : (p : R) ^ (m + t - 1 + 1) ∣
        a ^ (p ^ t) - b ^ (p ^ t) := by simpa only [h1] using ih
    simpa only [h2, pow_succ p t, pow_mul] using power_gain hp h'

theorem approx_mul {R : Type*} [CommRing R] {p k : ℕ}
    {Φ : R →+* R} {A B : R}
    (ha : Approx p k Φ A) (hb : Approx p k Φ B) :
    Approx p k Φ (A * B) := by
  change (p : R) ^ k ∣ Φ A - A ^ p at ha
  change (p : R) ^ k ∣ Φ B - B ^ p at hb
  unfold Approx
  rw [map_mul, mul_pow]
  have h := dvd_add (ha.mul_right (Φ B)) (hb.mul_left (A ^ p))
  convert h using 1
  ring

theorem approx_pow {R : Type*} [CommRing R] {p k : ℕ}
    {Φ : R →+* R} {A : R} (ha : Approx p k Φ A) (e : ℕ) :
    Approx p k Φ (A ^ e) := by
  induction e with
  | zero => simp [Approx]
  | succ e ih =>
    rw [pow_succ]
    exact approx_mul ih ha

theorem approx_prod {R I : Type*} [CommRing R] {p k : ℕ}
    {Φ : R →+* R} (g : I → R) (S : Finset I)
    (h : ∀ i ∈ S, Approx p k Φ (g i)) :
    Approx p k Φ (∏ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Approx]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    refine approx_mul (h i (Finset.mem_insert_self i S)) (ih ?_)
    intro j hj
    exact h j (Finset.mem_insert_of_mem hj)

theorem gain_approx {R : Type*} [CommRing R] {p m : ℕ}
    (hp : Nat.Prime p) (hm : 0 < m) (Φ : R →+* R) (A : R)
    (h : Approx p m Φ A) (t : ℕ) :
    Approx p (m + t) Φ (A ^ (p ^ t)) := by
  unfold Approx at h ⊢
  rw [map_pow, ← pow_mul, Nat.mul_comm (p ^ t) p, pow_mul]
  exact gain_from_precision hp hm h t

theorem approx_at_lower_precision {R : Type*} [CommRing R] {p j k : ℕ}
    (hjk : j ≤ k) {Φ : R →+* R} {A : R}
    (h : Approx p k Φ A) : Approx p j Φ A :=
  (pow_dvd_pow (p : R) hjk).trans h

/-- The explicit solution occurring in every allowed diagonal normal form. -/
theorem diagonal_explicit {R I : Type*} [CommRing R] [Fintype I] {p k : ℕ}
    (hp : Nat.Prime p) (hk : 0 < k) (Φ : R →+* R)
    (x : I → R) (m t b : I → ℕ) (H : R)
    (hm : ∀ i, 0 < m i) (ht : ∀ i, k ≤ m i + t i)
    (hx : ∀ i, Approx p (m i) Φ (x i)) (hH : Approx p 1 Φ H) :
    Approx p k Φ ((∏ i, x i ^ (p ^ t i * b i)) * H ^ (p ^ (k - 1))) := by
  apply approx_mul
  · apply approx_prod
    intro i _
    rw [pow_mul]
    exact approx_pow (approx_at_lower_precision (ht i)
      (gain_approx hp (hm i) Φ (x i) (hx i) (t i))) (b i)
  · have hh := gain_approx hp Nat.one_pos Φ H hH (k - 1)
    have he : 1 + (k - 1) = k := by omega
    simpa only [he] using hh

open MvPolynomial

noncomputable def diagonalPhi {σ R : Type*} [CommRing R]
    (p : ℕ) (m : σ → ℕ) (active : σ → Bool) :
    MvPolynomial σ R →+* MvPolynomial σ R :=
  eval₂Hom C (fun i => X i ^ p +
    if active i then (p : MvPolynomial σ R) ^ (m i) * X i else 0)

theorem diagonalPhi_X {σ R : Type*} [CommRing R]
    (p : ℕ) (m : σ → ℕ) (active : σ → Bool) (i : σ) :
    diagonalPhi (R := R) p m active (X i) = X i ^ p +
      if active i then (p : MvPolynomial σ R) ^ (m i) * X i else 0 := by
  simp [diagonalPhi]

theorem diagonalPhi_coordinate {σ R : Type*} [CommRing R]
    (p : ℕ) (m : σ → ℕ) (active : σ → Bool) (i : σ) :
    Approx p (m i) (diagonalPhi (R := R) p m active) (X i) := by
  unfold Approx
  rw [diagonalPhi_X]
  split <;> simp

/-- If a regular function satisfies the normalized coordinate obstruction,
evaluation at the coordinate divisor kills the scalar term. -/
theorem coordinate_pole_test {R K : Type*} [CommRing R] [CommRing K]
    (ε : R →+* K) {p : ℕ} (hp : 1 < p)
    {x a s : R} (hx : ε x = 0)
    (h : x ^ (p - 1) * (a ^ p - a) + s = 0) :
    ε s = 0 := by
  have hh := congrArg ε h
  simpa only [map_add, map_mul, map_sub, map_zero, map_pow, hx,
    zero_pow (show p - 1 ≠ 0 by omega), zero_mul, zero_add] using hh

/-- In an integral coefficient ring, after the scalar obstruction vanishes,
the remaining regular expression is fixed by absolute Frobenius. -/
theorem coordinate_fixed_after_pole_test {R : Type*} [CommRing R] [IsDomain R]
    {p : ℕ} {x a : R} (hx : x ≠ 0)
    (h : x ^ (p - 1) * (a ^ p - a) = 0) : a ^ p = a := by
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hx))



/-- Reduction of the diagonal substitution is ordinary coordinate Frobenius. -/
theorem diagonalPhi_reduce {σ : Type*} {p : ℕ} [Fact p.Prime]
    (m : σ → ℕ) (hm : ∀ i, 0 < m i) (active : σ → Bool)
    (F : MvPolynomial σ ℤ_[p]) :
    map PadicInt.toZMod (diagonalPhi p m active F) =
      expand p (map PadicInt.toZMod F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [diagonalPhi]
  | add A B hA hB => simp only [map_add, hA, hB]
  | mul_X A i hA =>
    simp only [map_mul, hA, diagonalPhi_X, map_add, map_pow,
      map_X, expand_X]
    have hp0 : (p : MvPolynomial σ (ZMod p)) = 0 := by
      rw [← map_natCast C p, ZMod.natCast_self, map_zero]
    congr 1
    split
    · simp only [map_mul, map_pow, map_natCast, map_X, hp0,
        zero_pow (Nat.ne_of_gt (hm i)), zero_mul, add_zero]
    · simp

theorem diagonalPhi_base {σ : Type*} {p : ℕ} [Fact p.Prime]
    (m : σ → ℕ) (hm : ∀ i, 0 < m i) (active : σ → Bool)
    (H : MvPolynomial σ ℤ_[p]) :
    Approx p 1 (diagonalPhi p m active) H := by
  have hc : C (p : ℤ_[p]) = (p : MvPolynomial σ ℤ_[p]) := map_natCast C p
  have hker : ∀ x : ℤ_[p], PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
    intro x
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
  unfold Approx
  rw [pow_one, ← hc, C_dvd_iff_map_hom_eq_zero PadicInt.toZMod _ hker,
    map_sub, map_pow, diagonalPhi_reduce m hm active H, expand_zmod, sub_self]

/-- The explicit candidate in the manuscript. Standard coordinates may
be encoded as inactive and m_i at least k. -/
theorem padic_diagonal_explicit {σ : Type*} [Fintype σ] {p k : ℕ} [Fact p.Prime]
    (hk : 0 < k) (m : σ → ℕ) (hm : ∀ i, 0 < m i)
    (active : σ → Bool) (b : σ → ℕ) (H : MvPolynomial σ ℤ_[p]) :
    Approx p k (diagonalPhi p m active)
      ((∏ i, (X i : MvPolynomial σ ℤ_[p]) ^ (p ^ (k - m i) * b i)) *
        H ^ (p ^ (k - 1))) :=
  diagonal_explicit (Fact.out : p.Prime) hk _ X m (fun i => k - m i) b H hm
    (fun i => by change k ≤ m i + (k - m i); omega) (diagonalPhi_coordinate p m active)
    (diagonalPhi_base m hm active H)

/-- Coordinate valuations distinguish the monomial classes mod q-th powers. -/
theorem monomial_classes_distinct {G I : Type*} [CommGroup G] [Fintype I] [DecidableEq I]
    (x : I → G) (v : I → G →* Multiplicative ℤ)
    (hv : ∀ i j, (v j (x i)).toAdd = if i = j then 1 else 0)
    {a b : I → ℕ} {q : ℕ} {g : G}
    (h : (∏ i, x i ^ (a i)) / (∏ i, x i ^ (b i)) = g ^ q) (j : I) :
    Int.ModEq (q : ℤ) (b j : ℤ) (a j : ℤ) := by
  classical
  have value (c : I → ℕ) : (v j (∏ i, x i ^ c i)).toAdd = (c j : ℤ) := by
    rw [map_prod]
    have aux (s : Finset I) :
        (∏ i ∈ s, v j (x i ^ c i)).toAdd =
          ∑ i ∈ s, (v j (x i ^ c i)).toAdd := by
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, toAdd_mul, ih]
    rw [aux]
    simp only [map_pow, toAdd_pow, hv, Int.nsmul_eq_mul]
    simp [mul_ite]
  have hh := congrArg (fun z : G => (v j z).toAdd) h
  simp only [div_eq_mul_inv, map_mul, map_inv, map_pow, toAdd_mul,
    toAdd_inv, toAdd_pow, Int.nsmul_eq_mul, value] at hh
  apply Int.modEq_iff_dvd.mpr
  refine ⟨(v j g).toAdd, ?_⟩
  simpa only [sub_eq_add_neg] using hh


/-- Removing the powers of X from numerator and denominator makes the
coordinate-scaled logarithmic derivative manifestly regular at X = 0. -/
theorem logarithmic_polynomial_numerator {R : Type*} [CommRing R]
    (A B : Polynomial R) (n m : ℕ) :
    let N := Polynomial.X ^ n * A
    let D := Polynomial.X ^ m * B
    Polynomial.X * (Polynomial.derivative N * D - N * Polynomial.derivative D) =
      Polynomial.X ^ (n+m) *
        (((n : Polynomial R) - (m : Polynomial R)) * A * B +
          Polynomial.X * (Polynomial.derivative A * B - A * Polynomial.derivative B)) := by
  dsimp only
  have hmul (j : ℕ) :
      Polynomial.X * Polynomial.derivative (Polynomial.X ^ j : Polynomial R) =
        (j : Polynomial R) * Polynomial.X ^ j := by
    cases j with
    | zero => simp
    | succ j =>
        rw [Polynomial.derivative_X_pow, map_natCast]
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
  rw [Polynomial.derivative_mul, Polynomial.derivative_mul, pow_add]
  calc
    _ = ((Polynomial.X * Polynomial.derivative (Polynomial.X ^ n)) * A +
             Polynomial.X * Polynomial.X ^ n * Polynomial.derivative A) *
           (Polynomial.X ^ m * B) -
         (Polynomial.X ^ n * A) *
           ((Polynomial.X * Polynomial.derivative (Polynomial.X ^ m)) * B +
             Polynomial.X * Polynomial.X ^ m * Polynomial.derivative B) := by ring
    _ = _ := by rw [hmul, hmul]; ring

/-- The field identity used to reduce the derivative obstruction to the
regular-coordinate pole test. -/
theorem multiply_obstruction_by_coordinate {K : Type*} [Field K]
    {p : ℕ} (hp : 0 < p) {x u s : K} (hx : x ≠ 0)
    (h : s / x ^ p + x ^ (p - 1) * u ^ p - u = 0) :
    x ^ (p - 1) * ((x * u) ^ p - x * u) + s = 0 := by
  have hprod := congrArg (fun z : K => x ^ p * z) h
  have hs : x ^ (p - 1) * x = x ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hp' : x ^ p ≠ 0 := pow_ne_zero _ hx
  calc
    x ^ (p - 1) * ((x * u) ^ p - x * u) + s =
      x ^ p * (s / x ^ p + x ^ (p - 1) * u ^ p - u) := by
        rw [mul_sub, mul_pow, ← mul_assoc _ x u, hs, mul_sub, mul_add,
          mul_div_cancel₀ _ hp']
        ring
    _ = 0 := by rw [h, mul_zero]


/-- Factor a polynomial into a power of the coordinate and a polynomial
invertible at the coordinate divisor. -/
theorem factor_coordinate_power {R : Type*} [CommRing R] {N : Polynomial R}
    (hN : N ≠ 0) :
    ∃ n : ℕ, ∃ A : Polynomial R,
      N = Polynomial.X ^ n * A ∧ Polynomial.eval 0 A ≠ 0 := by
  let n := N.natTrailingDegree
  have hd : Polynomial.X ^ n ∣ N := by
    rw [Polynomial.X_pow_dvd_iff]
    intro j hj
    exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj
  obtain ⟨A, hA⟩ := hd
  refine ⟨n, A, hA, ?_⟩
  have h := (Polynomial.coeff_natTrailingDegree_ne_zero (p := N)).mpr hN
  change Polynomial.coeff N n ≠ 0 at h
  have hcoeff : (Polynomial.X ^ n * A).coeff n = A.coeff 0 := by
    simpa only [zero_add] using Polynomial.coeff_X_pow_mul A n 0
  rw [hA, hcoeff, Polynomial.coeff_zero_eq_eval_zero] at h
  exact h


/-- A denominator nonvanishing at the coordinate divisor makes the
cleared rational obstruction evaluate to a nonzero multiple of its scalar. -/
theorem coordinate_obstruction_vanishes {K L : Type*} [Field K] [Field L]
    [Algebra (Polynomial K) L] [IsFractionRing (Polynomial K) L]
    {p : ℕ} (hp : 1 < p) (A B : Polynomial K) (s : K)
    (hB : B.eval 0 ≠ 0)
    (h : (algebraMap (Polynomial K) L Polynomial.X) ^ (p - 1) *
       ((algebraMap (Polynomial K) L A / algebraMap (Polynomial K) L B) ^ p -
          algebraMap (Polynomial K) L A / algebraMap (Polynomial K) L B) +
       algebraMap (Polynomial K) L (Polynomial.C s) = 0) : s = 0 := by
  let ι := algebraMap (Polynomial K) L
  have hι := IsFractionRing.injective (Polynomial K) L
  have hBn : B ≠ 0 := by
    intro hh
    exact hB (by simp [hh])
  have hBL : ι B ≠ 0 := fun hz => hBn (hι (hz.trans (map_zero ι).symm))
  change ι Polynomial.X ^ (p - 1) * ((ι A / ι B) ^ p - ι A / ι B) +
    ι (Polynomial.C s) = 0 at h
  have hpow : ι B ^ p = ι B ^ (p - 1) * ι B := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hh : ι (Polynomial.X ^ (p - 1) * (A ^ p - A * B ^ (p - 1)) +
    Polynomial.C s * B ^ p) = 0 := by
    simp only [map_add, map_mul, map_sub, map_pow]
    calc
      _ = ι B ^ p * (ι Polynomial.X ^ (p - 1) * ((ι A / ι B) ^ p - ι A / ι B) +
        ι (Polynomial.C s)) := by
          have h1 : ι B ^ p * (ι A / ι B) ^ p = ι A ^ p := by
            rw [← mul_pow, mul_div_cancel₀ _ hBL]
          have h2 : ι B ^ p * (ι A / ι B) = ι A * ι B ^ (p - 1) := by
            rw [hpow, mul_assoc, mul_div_cancel₀ _ hBL, mul_comm]
          calc
            _ = ι Polynomial.X ^ (p - 1) *
                  (ι B ^ p * (ι A / ι B) ^ p - ι B ^ p * (ι A / ι B)) +
                    ι B ^ p * ι (Polynomial.C s) := by rw [h1, h2]; ring
            _ = _ := by ring
      _ = 0 := by rw [h, mul_zero]
  have hz := hι (hh.trans (map_zero ι).symm)
  have he := congrArg (fun P : Polynomial K => P.eval 0) hz
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero,
    zero_pow (show p - 1 ≠ 0 by omega), zero_mul, zero_add,
    mul_eq_zero, pow_ne_zero _ hB, or_false] at he
  exact he


/-- The logarithmic Euler operators act diagonally on monomials. -/
theorem coeff_euler {σ R : Type*} [CommRing R] (i : σ) (e : σ →₀ ℕ)
    (F : MvPolynomial σ R) :
    coeff e (X i * pderiv i F) = (e i : R) * coeff e F := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [X_mul_pderiv_monomial, nsmul_eq_mul, ← map_natCast C (a i), coeff_C_mul]
    by_cases h : a = e
    · subst a
      simp
    · rw [coeff_monomial, if_neg h]
      simp
  | add A B hA hB =>
      rw [map_add, mul_add, coeff_add, coeff_add, hA, hB, mul_add]

/-- The polynomial form of the last stage of the diagonal induction:
being an eigenvector of each logarithmic Euler operator forces the
remaining factor to be a monomial times a p-th power. -/
theorem euler_eigen_normal_form {σ : Type*} {p : ℕ} [Fact p.Prime]
    (F : MvPolynomial σ (ZMod p)) (c : σ → ZMod p)
    (h : ∀ i, X i * pderiv i F = C (c i) * F) :
    ∃ r : σ →₀ ℕ, ∃ H : MvPolynomial σ (ZMod p),
      (∀ i, r i < p) ∧ F = monomial r 1 * H ^ p := by
  classical
  have hp : p.Prime := Fact.out
  have hc (s : σ →₀ ℕ) (hs : s ∈ F.support) (i : σ) :
      ((s i : ℕ) : ZMod p) = c i := by
    have he := congrArg (coeff s) (h i)
    rw [coeff_euler, coeff_C_mul] at he
    exact mul_right_cancel₀ (mem_support_iff.mp hs) he
  by_cases he : F.support.Nonempty
  · obtain ⟨a, ha⟩ := he
    let r : σ →₀ ℕ := Finsupp.mapRange (fun z : ℕ => z % p) (by simp) a
    let D (s : σ →₀ ℕ) : σ →₀ ℕ := Finsupp.mapRange (fun z : ℕ => z / p) (by simp) s
    let H : MvPolynomial σ (ZMod p) := ∑ s ∈ F.support, monomial (D s) (F.coeff s)
    have hr (i : σ) : r i < p := Nat.mod_lt _ hp.pos
    have hdec (s) (hs : s ∈ F.support) : r + p • D s = s := by
      ext i
      change a i % p + p * (s i / p) = s i
      have hm := (ZMod.natCast_eq_natCast_iff' (a i) (s i) p).mp
        ((hc a ha i).trans (hc s hs i).symm)
      rw [hm]
      exact Nat.mod_add_div _ _
    refine ⟨r, H, hr, ?_⟩
    rw [← expand_zmod]
    conv_lhs => rw [F.as_sum]
    simp only [H, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [expand_monomial_exponents, monomial_mul, one_mul, hdec s hs]
  · have hz : F = 0 := support_eq_empty.1 (Finset.not_nonempty_iff_eq_empty.1 he)
    exact ⟨0, 0, fun _ => hp.pos, by simp [hz, zero_pow hp.ne_zero]⟩

#print axioms padic_diagonal_explicit
#print axioms monomial_classes_distinct
#print axioms coordinate_obstruction_vanishes
#print axioms logarithmic_polynomial_numerator
#print axioms euler_eigen_normal_form

end ArithmeticJet.Diagonal

