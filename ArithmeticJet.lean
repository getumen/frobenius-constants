
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.Tactic.Ring
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.RingTheory.Int.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Finite precision of a polynomial Frobenius lift

The checked statements below include power precision improvement, the
explicit construction, and uniqueness for multivariable polynomials over ℤ.
-/

namespace ArithmeticJet

theorem power_gain {R : Type*} [CommRing R] {p s : ℕ}
    (hp : Nat.Prime p) {a b : R} (h : (p : R) ^ (s + 1) ∣ a - b) :
    (p : R) ^ (s + 2) ∣ a ^ p - b ^ p := by
  obtain ⟨c, hc⟩ := h
  have hab : a = (p : R) ^ (s + 1) * c + b := by
    rw [← hc]
    ring
  rw [hab]
  apply Nat.Prime.dvd_add_pow_sub_pow_of_dvd _ _ hp
  · rw [mul_pow, ← pow_mul]
    have hs : s + 2 ≤ (s + 1) * p := by
      calc
        s + 2 ≤ (s + 1) * 2 := by omega
        _ ≤ (s + 1) * p := Nat.mul_le_mul_left _ hp.two_le
    exact (pow_dvd_pow (p : R) hs).mul_right _
  · refine ⟨c, ?_⟩
    rw [show s + 2 = s + 1 + 1 by omega, pow_succ (p : R) (s + 1)]
    ring

theorem iterated_power_gain {R : Type*} [CommRing R] {p : ℕ}
    (hp : Nat.Prime p) {a b : R} (h : (p : R) ∣ a - b) (n : ℕ) :
    (p : R) ^ (n + 1) ∣ a ^ (p ^ n) - b ^ (p ^ n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simpa only [pow_succ p n, pow_mul] using power_gain hp ih

def Approx {R : Type*} [CommRing R] (p k : ℕ) (φ : R →+* R) (F : R) : Prop :=
  (p : R) ^ k ∣ φ F - F ^ p

theorem explicit_solution {R : Type*} [CommRing R] {p : ℕ}
    (hp : Nat.Prime p) (φ : R →+* R) (M H : R)
    (hM : φ M = M ^ p) (hH : (p : R) ∣ φ H - H ^ p) (n : ℕ) :
    Approx p (n + 1) φ (M * H ^ (p ^ n)) := by
  have hh := iterated_power_gain hp hH n
  have hexp : (H ^ (p ^ n)) ^ p = (H ^ p) ^ (p ^ n) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm (p ^ n) p]
  unfold Approx
  rw [map_mul, map_pow, hM, mul_pow, hexp, ← mul_sub]
  exact hh.mul_left _

open MvPolynomial

theorem expand_monomial_exponents {σ A : Type*} [CommSemiring A]
    (p : ℕ) (r : σ →₀ ℕ) (a : A) :
    expand p (monomial r a) = monomial (p • r) a := by
  classical
  rw [expand_monomial]
  have hpow : (∏ i ∈ r.support, ((X i : MvPolynomial σ A) ^ p) ^ r i) =
      (∏ i ∈ r.support, (X i : MvPolynomial σ A) ^ r i) ^ p := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul, ← pow_mul, Nat.mul_comm p (r i)]
  rw [hpow, prod_X_pow_eq_monomial, monomial_pow, one_pow, C_mul_monomial, mul_one]

theorem coeff_expand_at_scaled {σ A : Type*} [CommSemiring A]
    {p : ℕ} (hp : 0 < p) (F : MvPolynomial σ A) (r : σ →₀ ℕ) :
    coeff (p • r) (expand p F) = coeff r F := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [expand_monomial_exponents, coeff_monomial, coeff_monomial]
    have hiff : p • s = p • r ↔ s = r := by
      constructor
      · intro h
        ext i
        have hi := congrArg (fun d : σ →₀ ℕ => d i) h
        simp only [Finsupp.smul_apply, nsmul_eq_mul] at hi
        exact Nat.eq_of_mul_eq_mul_left hp hi
      · intro h
        rw [h]
    simp only [hiff]
  | add F G hF hG =>
    simp only [map_add, coeff_add, hF, hG]

theorem int_base {σ : Type*} {p : ℕ} (hp : Nat.Prime p) (H : MvPolynomial σ ℤ) :
    (p : MvPolynomial σ ℤ) ∣ expand p H - H ^ p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hc : C (p : ℤ) = (p : MvPolynomial σ ℤ) := map_natCast C p
  rw [← hc, C_dvd_iff_zmod, map_sub, map_pow, map_expand, expand_zmod, sub_self]

theorem int_polynomial_explicit {σ : Type*} {p : ℕ} (hp : Nat.Prime p)
    (r : σ →₀ ℕ) (H : MvPolynomial σ ℤ) (n : ℕ) :
    (p : MvPolynomial σ ℤ) ^ (n + 1) ∣
      expand p (monomial r 1 * H ^ (p ^ n)) -
        (monomial r 1 * H ^ (p ^ n)) ^ p := by
  have hm : expand p (monomial r (1 : ℤ)) = (monomial r 1) ^ p := by
    rw [expand_monomial_exponents, monomial_pow, one_pow]
  exact explicit_solution hp (expand p).toRingHom _ H hm (int_base hp H) n

theorem reflect_expand {σ A : Type*} [CommRing A] {p : ℕ} (hp : 0 < p)
    (c : A) (F : MvPolynomial σ A) (h : C c ∣ expand p F) :
    C c ∣ F := by
  rw [C_dvd_iff_dvd_coeff] at h ⊢
  intro r
  simpa only [coeff_expand_at_scaled hp] using h (p • r)

theorem solution_unique {R : Type*} [CommRing R] {p : ℕ} (hp : Nat.Prime p)
    (φ : R →+* R)
    (reflect : ∀ (k : ℕ) (z : R), (p : R) ^ k ∣ φ z → (p : R) ^ k ∣ z)
    (n : ℕ) {F G : R}
    (hF : Approx p (n + 1) φ F) (hG : Approx p (n + 1) φ G)
    (hFG : (p : R) ∣ F - G) :
    (p : R) ^ (n + 1) ∣ F - G := by
  induction n with
  | zero => simpa using hFG
  | succ n ih =>
    have hprec : (p : R) ^ (n + 1) ∣ (p : R) ^ (n + 2) :=
      pow_dvd_pow _ (by omega)
    have hF' : Approx p (n + 1) φ F := hprec.trans hF
    have hG' : Approx p (n + 1) φ G := hprec.trans hG
    have hpow := power_gain hp (ih hF' hG')
    apply reflect
    rw [map_sub, show φ F - φ G =
      (φ F - F ^ p) + (F ^ p - G ^ p) - (φ G - G ^ p) by ring]
    exact (dvd_add hF hpow).sub hG

theorem polynomial_unique {σ A : Type*} [CommRing A] {p : ℕ} (hp : Nat.Prime p)
    (n : ℕ) {F G : MvPolynomial σ A}
    (hF : (p : MvPolynomial σ A) ^ (n + 1) ∣ expand p F - F ^ p)
    (hG : (p : MvPolynomial σ A) ^ (n + 1) ∣ expand p G - G ^ p)
    (hFG : (p : MvPolynomial σ A) ∣ F - G) :
    (p : MvPolynomial σ A) ^ (n + 1) ∣ F - G := by
  refine @solution_unique (MvPolynomial σ A) _ p hp (expand p).toRingHom ?_ n F G hF hG hFG
  intro k Z hz
  have hc : (p : MvPolynomial σ A) ^ k = C ((p : A) ^ k) := by
    rw [map_pow, map_natCast]
  rw [hc] at hz ⊢
  exact reflect_expand hp.pos _ _ hz

#print axioms power_gain
#print axioms int_polynomial_explicit
#print axioms polynomial_unique



theorem padic_base {σ : Type*} {p : ℕ} [Fact p.Prime] (H : MvPolynomial σ ℤ_[p]) :
    (p : MvPolynomial σ ℤ_[p]) ∣ expand p H - H ^ p := by
  have hc : C (p : ℤ_[p]) = (p : MvPolynomial σ ℤ_[p]) := map_natCast C p
  have hker : ∀ x : ℤ_[p], PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
    intro x
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
  rw [← hc, C_dvd_iff_map_hom_eq_zero PadicInt.toZMod _ hker,
    map_sub, map_pow, map_expand, expand_zmod, sub_self]

theorem padic_polynomial_explicit {σ : Type*} {p : ℕ} [Fact p.Prime]
    (r : σ →₀ ℕ) (H : MvPolynomial σ ℤ_[p]) (n : ℕ) :
    (p : MvPolynomial σ ℤ_[p]) ^ (n + 1) ∣
      expand p (monomial r 1 * H ^ (p ^ n)) -
        (monomial r 1 * H ^ (p ^ n)) ^ p := by
  have hm : expand p (monomial r (1 : ℤ_[p])) = (monomial r 1) ^ p := by
    rw [expand_monomial_exponents, monomial_pow, one_pow]
  exact explicit_solution (Fact.out : p.Prime) (expand p).toRingHom _ H hm (padic_base H) n

theorem expand_comp_apply {σ A : Type*} [CommSemiring A] (a b : ℕ)
    (F : MvPolynomial σ A) : expand a (expand b F) = expand (a * b) F := by
  have hf : (expand a : MvPolynomial σ A →ₐ[A] MvPolynomial σ A).comp (expand b) =
      expand (a * b) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [pow_mul]
  exact DFunLike.congr_fun hf F

theorem expand_iterate {σ A : Type*} [CommRing A] {p k : ℕ}
    (F : MvPolynomial σ A)
    (h : (p : MvPolynomial σ A) ^ k ∣ expand p F - F ^ p) (n : ℕ) :
    (p : MvPolynomial σ A) ^ k ∣ expand (p ^ n) F - F ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmap := map_dvd (expand (p ^ n)).toRingHom h
    change expand (p ^ n) ((p : MvPolynomial σ A) ^ k) ∣
      expand (p ^ n) (expand p F - F ^ p) at hmap
    rw [map_pow, map_natCast, map_sub, map_pow, expand_comp_apply] at hmap
    have hpow := ih.trans (sub_dvd_pow_sub_pow (expand (p ^ n) F) (F ^ (p ^ n)) p)
    rw [pow_succ p n, pow_mul, show expand (p ^ n * p) F - (F ^ (p ^ n)) ^ p =
      (expand (p ^ n * p) F - (expand (p ^ n) F) ^ p) +
        ((expand (p ^ n) F) ^ p - (F ^ (p ^ n)) ^ p) by ring]
    exact dvd_add hmap hpow

theorem coeff_expand_outside {σ A : Type*} [CommSemiring A] (p : ℕ)
    (F : MvPolynomial σ A) (r : σ →₀ ℕ) (hr : ¬ ∃ s : σ →₀ ℕ, p • s = r) :
    coeff r (expand p F) = 0 := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [expand_monomial_exponents, coeff_monomial, if_neg (fun he => hr ⟨s, he⟩)]
  | add F G hF hG =>
    simp only [map_add, coeff_add, hF, hG, add_zero]

/-- The single potentially offending coefficient, once identified, cannot
    vanish at the required precision. -/
theorem scalar_coefficient_obstruction {R : Type*} [CommRing R] [IsDomain R]
    {π a b : R} (hp : Prime π) (ha : ¬ π ∣ a) (hb : ¬ π ∣ b) (n m : ℕ) :
    ¬ π ^ (n + 1) ∣ π ^ n * a ^ m * b := by
  intro h
  have h' : π ^ n * π ∣ π ^ n * (a ^ m * b) := by
    simpa only [pow_succ, mul_assoc] using h
  have hd := (mul_dvd_mul_iff_left (pow_ne_zero n hp.ne_zero)).mp h'
  exact (hp.dvd_mul.mp hd).elim (fun hh => ha (hp.dvd_of_dvd_pow hh)) hb

/-- A verified interface to the minimal-exponent argument in the paper.
    The calculation of the exact coefficient `hc` is the remaining step
    to formalize in the full general necessity direction. -/
theorem forbidden_coefficient {σ A : Type*} [CommRing A] [IsDomain A]
    {p n m : ℕ} (hp : p.Prime) (hpA : Prime (p : A))
    (F U : MvPolynomial σ A) (r : σ →₀ ℕ)
    (hr : ¬ ∃ s : σ →₀ ℕ, (p ^ n) • s = r)
    (hab : (p : MvPolynomial σ A) ∣ F - U)
    (hF : (p : MvPolynomial σ A) ^ (n + 1) ∣ expand p F - F ^ p)
    {a b : A} (ha : ¬ (p : A) ∣ a) (hb : ¬ (p : A) ∣ b)
    (hc : coeff r (U ^ (p ^ n)) = (p : A) ^ n * a ^ m * b) : False := by
  have hi := expand_iterate F hF n
  have hu := iterated_power_gain hp hab n
  have hd : (p : MvPolynomial σ A) ^ (n + 1) ∣ expand (p ^ n) F - U ^ (p ^ n) := by
    rw [show expand (p ^ n) F - U ^ (p ^ n) =
      (expand (p ^ n) F - F ^ (p ^ n)) + (F ^ (p ^ n) - U ^ (p ^ n)) by ring]
    exact dvd_add hi hu
  have hcast : (p : MvPolynomial σ A) ^ (n + 1) = C ((p : A) ^ (n + 1)) := by
    rw [map_pow, map_natCast]
  rw [hcast, C_dvd_iff_dvd_coeff] at hd
  have hd' := hd r
  rw [coeff_sub, coeff_expand_outside _ _ _ hr, zero_sub, dvd_neg, hc] at hd'
  exact scalar_coefficient_obstruction hpA ha hb n m hd'

#print axioms padic_polynomial_explicit
#print axioms expand_iterate
#print axioms forbidden_coefficient


theorem prod_monomial_coeff {σ A I : Type*} [CommSemiring A]
    (s : Finset I) (f : I → σ →₀ ℕ) (a : I → A) :
    (∏ j ∈ s, monomial (f j) (a j)) =
      monomial (∑ j ∈ s, f j) (∏ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj, Finset.sum_insert hj, ih, monomial_mul]

/-- Count the exact coefficient contributed by one occurrence of `b` and
    `q-1` occurrences of `a`, assuming these are the contributing tuples. -/
theorem coeff_of_single_exception_tuples {σ A : Type*} [CommSemiring A]
    (U : MvPolynomial σ A) (q : ℕ) (r : σ →₀ ℕ)
    (a b : U.support) (hab : a ≠ b)
    (hdesc : ∀ f : Fin q → U.support,
      (∑ i, ((f i : U.support) : σ →₀ ℕ)) = r ↔
      ∃ j : Fin q, f = fun i => if i = j then b else a) :
    coeff r (U ^ q) =
      (q : A) * coeff ↑a U ^ (q - 1) * coeff ↑b U := by
  classical
  let pick (j : Fin q) (i : Fin q) : U.support := if i = j then b else a
  have hinj : Function.Injective pick := by
    intro j k h
    by_contra hjk
    have hval := congrFun h j
    simp only [pick, if_pos rfl, if_neg hjk] at hval
    exact hab hval.symm
  have hU : U = ∑ s : U.support, monomial s.val (coeff s.val U) := by
    exact U.as_sum.trans (Finset.sum_coe_sort U.support (fun e => monomial e (coeff e U))).symm
  have hsum : coeff r (U ^ q) =
      ∑ f : Fin q → U.support, if ∃ j : Fin q, f = pick j then ∏ i, coeff ↑(f i) U else 0 := by
    conv_lhs => rw [hU, Fintype.sum_pow]
    simp_rw [coeff_sum, prod_monomial_coeff, coeff_monomial, hdesc]
    rfl
  rw [hsum]
  have hpow (j : Fin q) :
      (∏ i, coeff ↑(pick j i) U) = coeff ↑a U ^ (q - 1) * coeff ↑b U := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    have hprod : (∏ i ∈ (Finset.univ.erase j), coeff ↑(pick j i) U) =
        ∏ _i ∈ (Finset.univ.erase j), coeff ↑a U := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [pick, (Finset.mem_erase.1 hi).1]
    rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j)]
    simp [pick]
  calc
    (∑ f : Fin q → U.support, if ∃ j : Fin q, f = pick j then ∏ i, coeff ↑(f i) U else 0) =
      ∑ f ∈ Finset.univ.image pick,
        if ∃ j : Fin q, f = pick j then ∏ i, coeff ↑(f i) U else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro f _ hf
      have hnot : ¬ ∃ j : Fin q, f = pick j := by
        rintro ⟨j, rfl⟩
        exact hf (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)
      simp [hnot]
    _ = ∑ j : Fin q, coeff ↑a U ^ (q - 1) * coeff ↑b U := by
      rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
      apply Finset.sum_congr rfl
      intro j _
      rw [if_pos ⟨j, rfl⟩, hpow]
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

#print axioms coeff_of_single_exception_tuples


/-- The contributing tuples at the first off-residue exponent. -/
theorem first_off_residue_tuples {σ A : Type*} [CommSemiring A]
    (order : MonomialOrder σ) (U : MvPolynomial σ A) {q : ℕ} (hq : 0 < q)
    (a b : U.support) (x : σ)
    (hmin : ∀ s : U.support, order.toSyn a.val ≤ order.toSyn s.val)
    (hres : ∀ s : U.support, order.toSyn s.val < order.toSyn b.val →
      Nat.ModEq q (s.val x) (a.val x))
    (hbad : ¬ Nat.ModEq q (b.val x) (a.val x))
    (f : Fin q → U.support) :
    (∑ i, (f i).val) = (q - 1) • a.val + b.val ↔
      ∃ j : Fin q, f = fun i => if i = j then b else a := by
  classical
  let pick (j : Fin q) (i : Fin q) : U.support := if i = j then b else a
  have hpick (j : Fin q) : (∑ i, (pick j i).val) = (q - 1) • a.val + b.val := by
    rw [← Finset.sum_erase_add _ (fun i => (pick j i).val) (Finset.mem_univ j)]
    have hconst : (∑ i ∈ Finset.univ.erase j, (pick j i).val) =
        ∑ _i ∈ Finset.univ.erase j, a.val := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [pick, (Finset.mem_erase.1 hi).1]
    rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j)]
    simp [pick]
  constructor
  · intro he
    have hsome : ∃ j : Fin q, order.toSyn b.val ≤ order.toSyn (f j).val := by
      by_contra hnone
      have hlt (i : Fin q) : order.toSyn (f i).val < order.toSyn b.val :=
        lt_of_not_ge (fun h => hnone ⟨i, h⟩)
      have hsmod (S : Finset (Fin q)) :
          Nat.ModEq q (∑ i ∈ S, (f i).val x) (∑ _i ∈ S, a.val x) := by
        induction S using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact Nat.ModEq.rfl
        | insert i T hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi]
          exact (hres (f i) (hlt i)).add ih
      have hx := congrArg (fun v : σ →₀ ℕ => v x) he
      simp only [Finsupp.finset_sum_apply, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul] at hx
      have hsumconst : (∑ _i : Fin q, a.val x) = (q - 1) * a.val x + a.val x := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hh : q = (q - 1) + 1 := by omega
        exact (congrArg (fun n : ℕ => n * a.val x) hh).trans (by simp [Nat.add_mul])
      have hh := hsmod Finset.univ
      rw [hx, hsumconst] at hh
      exact hbad (Nat.ModEq.add_left_cancel' _ hh)
    obtain ⟨j, hj⟩ := hsome
    refine ⟨j, ?_⟩
    change f = pick j
    have hs : (∑ i, order.toSyn (pick j i).val) =
        (∑ i, order.toSyn (f i).val) := by
      rw [← map_sum, ← map_sum, hpick, he]
    have hle (i : Fin q) (_ : i ∈ Finset.univ) :
        order.toSyn (pick j i).val ≤ order.toSyn (f i).val := by
      by_cases hi : i = j
      · subst i
        simpa [pick] using hj
      · simpa [pick, hi] using hmin (f i)
    funext i
    apply Subtype.ext
    apply order.toSyn.injective
    apply le_antisymm _ (hle i (Finset.mem_univ i))
    by_contra hni
    have hstrict := Finset.sum_lt_sum hle ⟨i, Finset.mem_univ i, lt_of_not_ge hni⟩
    exact (ne_of_lt hstrict) hs
  · rintro ⟨j, rfl⟩
    exact hpick j

#print axioms first_off_residue_tuples


/-- Necessary same-residue criterion for the full multivariate classification,
    with U any representative of the reduction whose nonzero coefficients are p-units. -/
theorem necessary_support_of_representative {σ A : Type*} [CommRing A] [IsDomain A]
    (order : MonomialOrder σ) {p n : ℕ} (hp : p.Prime) (hpA : Prime (p : A))
    (F U : MvPolynomial σ A)
    (hclose : (p : MvPolynomial σ A) ∣ F - U)
    (hU : ∀ d ∈ U.support, ¬ (p : A) ∣ U.coeff d)
    (hF : (p : MvPolynomial σ A) ^ (n + 1) ∣ expand p F - F ^ p) :
    ∀ s ∈ U.support, ∀ t ∈ U.support, ∀ x : σ, Nat.ModEq (p ^ n) (s x) (t x) := by
  classical
  intro s hs t ht x
  obtain ⟨amin, ha, hmin⟩ :=
    U.support.exists_min_image (fun d => order.toSyn d) ⟨s, hs⟩
  let a : U.support := ⟨amin, ha⟩
  let q := p ^ n
  have hq : 0 < q := pow_pos hp.pos n
  have hall (d : U.support) : Nat.ModEq q (d.val x) (a.val x) := by
    by_contra hcontra
    let bad := U.support.filter (fun e => ¬ Nat.ModEq q (e x) (a.val x))
    obtain ⟨bmin, hb', hminbad⟩ :=
      bad.exists_min_image (fun e => order.toSyn e) ⟨d.val, Finset.mem_filter.2 ⟨d.property, hcontra⟩⟩
    have hb'' : bmin ∈ U.support ∧ ¬ Nat.ModEq q (bmin x) (a.val x) := Finset.mem_filter.1 hb'
    let b : U.support := ⟨bmin, hb''.1⟩
    have hbad : ¬ Nat.ModEq q (b.val x) (a.val x) := hb''.2
    have hne : a ≠ b := by
      intro he
      exact hbad (by rw [← he])
    have hres (e : U.support) (he : order.toSyn e.val < order.toSyn b.val) :
        Nat.ModEq q (e.val x) (a.val x) := by
      by_contra hfalse
      exact (not_le_of_gt he) (hminbad e.val (Finset.mem_filter.2 ⟨e.property, hfalse⟩))
    let r := (q - 1) • a.val + b.val
    have hr : ¬ ∃ z : σ →₀ ℕ, q • z = r := by
      rintro ⟨z, hz⟩
      have hx := congrArg (fun w : σ →₀ ℕ => w x) hz
      change (q • z) x = ((q - 1) • a.val + b.val) x at hx
      simp only [Finsupp.smul_apply, Finsupp.add_apply, nsmul_eq_mul] at hx
      change q * z x = (q - 1) * a.val x + b.val x at hx
      have hh : Nat.ModEq q (q * z x) (q * a.val x) := by simp [Nat.ModEq]
      have hconst : q * a.val x = (q - 1) * a.val x + a.val x := by
        have hq' : q = (q - 1) + 1 := by omega
        exact (congrArg (fun w : ℕ => w * a.val x) hq').trans (by simp [Nat.add_mul])
      rw [hx, hconst] at hh
      exact hbad (Nat.ModEq.add_left_cancel' _ hh)
    have hc := coeff_of_single_exception_tuples U q r a b hne
      (first_off_residue_tuples order U hq a b x (fun e => hmin e.val e.property) hres hbad)
    have hcast : (q : A) = (p : A) ^ n := by exact Nat.cast_pow p n
    rw [hcast] at hc
    exact forbidden_coefficient hp hpA F U r hr hclose hF
      (hU a.val a.property) (hU b.val b.property) hc
  exact (hall ⟨s, hs⟩).trans (hall ⟨t, ht⟩).symm

/-- Necessity stated directly in terms of the nonzero coefficients modulo p. -/
theorem necessary_residues {σ A : Type*} [CommRing A] [IsDomain A]
    (order : MonomialOrder σ) {p n : ℕ} (hp : p.Prime) (hpA : Prime (p : A))
    (F : MvPolynomial σ A)
    (hF : (p : MvPolynomial σ A) ^ (n + 1) ∣ expand p F - F ^ p)
    (s t : σ →₀ ℕ) (hs : ¬ (p : A) ∣ F.coeff s) (ht : ¬ (p : A) ∣ F.coeff t)
    (x : σ) : Nat.ModEq (p ^ n) (s x) (t x) := by
  classical
  let U : MvPolynomial σ A := Finsupp.filter (fun r => ¬ (p : A) ∣ F.coeff r) F
  have hu (r) : U.coeff r = if ¬ (p : A) ∣ F.coeff r then F.coeff r else 0 := by
    rfl
  have hcast : (p : MvPolynomial σ A) = C (p : A) := (map_natCast C p).symm
  have hclose : (p : MvPolynomial σ A) ∣ F - U := by
    rw [hcast, C_dvd_iff_dvd_coeff]
    intro r
    rw [coeff_sub, hu]
    by_cases hd : (p : A) ∣ F.coeff r
    · simp [hd]
    · simp [hd]
  have hmem (r) : r ∈ U.support ↔ ¬ (p : A) ∣ F.coeff r := by
    rw [mem_support_iff, hu]
    by_cases hd : (p : A) ∣ F.coeff r
    · simp [hd]
    · have hn : F.coeff r ≠ 0 := fun he => hd (he ▸ dvd_zero _)
      simp [hd, hn]
  have hU (r) (hr : r ∈ U.support) : ¬ (p : A) ∣ U.coeff r := by
    have h := (hmem r).1 hr
    rwa [hu, if_pos h]
  exact necessary_support_of_representative order hp hpA F U hclose hU hF
    s ((hmem s).2 hs) t ((hmem t).2 ht) x

#print axioms necessary_residues

theorem example_no_lift_mod_sixteen {F : MvPolynomial Unit ℤ}
    (hred : (2 : MvPolynomial Unit ℤ) ∣ F - (1 + X () ^ 4))
    (hex : (2 : MvPolynomial Unit ℤ) ^ (3 + 1) ∣ expand 2 F - F ^ 2) :
    False := by
  let U : MvPolynomial Unit ℤ := 1 + X () ^ 4
  have hp : Nat.Prime 2 := Nat.prime_two
  have hpZ : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
  have hr : ¬ ∃ s : Unit →₀ ℕ, (2 ^ 3 : ℕ) • s = Finsupp.single () 4 := by
    rintro ⟨s, hs⟩
    have he := congrArg (fun f : Unit →₀ ℕ => f ()) hs
    simp only [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.single_eq_same] at he
    omega
  have hc : coeff (Finsupp.single () 4) (U ^ (2 ^ 3 : ℕ)) = (2 : ℤ) ^ 3 * 1 ^ 7 * 1 := by
    change coeff (Finsupp.single () 4) (U ^ 8) = _
    have hpower : U ^ 8 =
      C 1 + C 8 * X () ^ 4 + C 28 * X () ^ 8 + C 56 * X () ^ 12 +
       C 70 * X () ^ 16 + C 56 * X () ^ 20 + C 28 * X () ^ 24 +
       C 8 * X () ^ 28 + C 1 * X () ^ 32 := by
      simp only [U, map_ofNat, map_one]
      ring
    rw [hpower]
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, Finsupp.single_eq_single_iff]
    norm_num [Finsupp.single_eq_zero]
    intro hzero
    have hz := congrArg (fun f : Unit →₀ ℕ => f ()) hzero
    simp at hz
  exact forbidden_coefficient hp hpZ F U _ hr hred hex hpZ.not_dvd_one hpZ.not_dvd_one hc

#print axioms example_no_lift_mod_sixteen


theorem padic_necessary_residues {σ : Type*} (order : MonomialOrder σ)
    {p n : ℕ} [Fact p.Prime] (F : MvPolynomial σ ℤ_[p])
    (hF : (p : MvPolynomial σ ℤ_[p]) ^ (n + 1) ∣ expand p F - F ^ p)
    (s t : σ →₀ ℕ) (hs : ¬ (p : ℤ_[p]) ∣ F.coeff s) (ht : ¬ (p : ℤ_[p]) ∣ F.coeff t)
    (x : σ) : Nat.ModEq (p ^ n) (s x) (t x) :=
  necessary_residues order (Fact.out : p.Prime) PadicInt.prime_p F hF s t hs ht x

theorem approx_of_congruent {R : Type*} [CommRing R]
    (p k : ℕ) (φ : R →+* R) (F G : R)
    (hFG : (p : R) ^ k ∣ F - G) (hG : Approx p k φ G) :
    Approx p k φ F := by
  have hi := map_dvd φ hFG
  rw [map_pow, map_natCast, map_sub] at hi
  have hpow := hFG.trans (sub_dvd_pow_sub_pow F G p)
  unfold Approx
  rw [show φ F - F ^ p =
    (φ F - φ G) + (φ G - G ^ p) - (F ^ p - G ^ p) by ring]
  exact (hi.add hG).sub hpow

/-- Complete canonical form, including the zero case through H = 0.
    Here n corresponds to k-1 in the paper. -/
theorem padic_classification {σ : Type*} (order : MonomialOrder σ)
    {p : ℕ} [Fact p.Prime] (n : ℕ) (F : MvPolynomial σ ℤ_[p]) :
    ((p : MvPolynomial σ ℤ_[p]) ^ (n + 1) ∣ expand p F - F ^ p) ↔
      ∃ (r : σ →₀ ℕ) (H : MvPolynomial σ ℤ_[p]), (∀ x : σ, r x < p ^ n) ∧
        (p : MvPolynomial σ ℤ_[p]) ^ (n + 1) ∣ F - monomial r 1 * H ^ (p ^ n) := by
  classical
  letI : Fact p.Prime := ‹Fact p.Prime›
  have hp : p.Prime := Fact.out
  let q := p ^ n
  have hq : 0 < q := pow_pos hp.pos n
  constructor
  · intro hF
    let U : MvPolynomial σ ℤ_[p] :=
      Finsupp.filter (fun r => ¬ (p : ℤ_[p]) ∣ F.coeff r) F
    have hu (r) : U.coeff r = if ¬ (p : ℤ_[p]) ∣ F.coeff r then F.coeff r else 0 := rfl
    have hcast : (p : MvPolynomial σ ℤ_[p]) = C (p : ℤ_[p]) := (map_natCast C p).symm
    have hclose : (p : MvPolynomial σ ℤ_[p]) ∣ F - U := by
      rw [hcast, C_dvd_iff_dvd_coeff]
      intro r
      rw [coeff_sub, hu]
      by_cases hd : (p : ℤ_[p]) ∣ F.coeff r <;> simp [hd]
    have hU (r) (hr : r ∈ U.support) : ¬ (p : ℤ_[p]) ∣ F.coeff r := by
      by_contra hd
      have hn := mem_support_iff.1 hr
      rw [hu, if_neg (fun hh => hh hd)] at hn
      exact hn rfl
    by_cases hn : U.support.Nonempty
    · obtain ⟨a, ha⟩ := hn
      let r : σ →₀ ℕ := Finsupp.mapRange (fun z : ℕ => z % q) (by simp) a
      let D (s : σ →₀ ℕ) : σ →₀ ℕ := Finsupp.mapRange (fun z : ℕ => z / q) (by simp) s
      let H : MvPolynomial σ ℤ_[p] := ∑ s ∈ U.support, monomial (D s) (U.coeff s)
      have hr (x : σ) : r x < q := Nat.mod_lt _ hq
      have hdec (s) (hs : s ∈ U.support) : r + q • D s = s := by
        ext x
        change r x + q * D s x = s x
        change a x % q + q * (s x / q) = s x
        have hh := padic_necessary_residues order F hF a s (hU a ha) (hU s hs) x
        change a x % q = s x % q at hh
        rw [hh]
        exact Nat.mod_add_div _ _
      have hUH : U = monomial r 1 * expand q H := by
        conv_lhs => rw [U.as_sum]
        simp only [H, map_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        rw [expand_monomial_exponents, monomial_mul, one_mul, hdec s hs]
      let G := monomial r (1 : ℤ_[p]) * H ^ q
      have hHb : (p : MvPolynomial σ ℤ_[p]) ^ 1 ∣ expand p H - H ^ p := by
        simpa using padic_base H
      have hH' : (p : MvPolynomial σ ℤ_[p]) ∣ expand q H - H ^ q := by
        simpa using expand_iterate H hHb n
      have hUG : (p : MvPolynomial σ ℤ_[p]) ∣ U - G := by
        change (p : MvPolynomial σ ℤ_[p]) ∣ U - monomial r 1 * H ^ q
        rw [hUH, ← mul_sub]
        exact hH'.mul_left _
      have hFG : (p : MvPolynomial σ ℤ_[p]) ∣ F - G := by
        simpa only [sub_add_sub_cancel] using (hclose.add hUG)
      exact ⟨r, H, hr, polynomial_unique hp n hF (padic_polynomial_explicit r H n) hFG⟩
    · have hzero : U = 0 := support_eq_empty.1 (Finset.not_nonempty_iff_eq_empty.1 hn)
      rw [hzero] at hclose
      have hg : (p : MvPolynomial σ ℤ_[p]) ^ (n + 1) ∣
          expand p (0 : MvPolynomial σ ℤ_[p]) - 0 ^ p := by
        simp [zero_pow hp.ne_zero]
      have hh := polynomial_unique hp n hF hg hclose
      exact ⟨0, 0, fun _ => hq, by simpa [zero_pow (pow_ne_zero n hp.ne_zero)] using hh⟩
  · rintro ⟨r, H, _, hFG⟩
    exact @approx_of_congruent (MvPolynomial σ ℤ_[p]) _ p (n + 1) (expand p).toRingHom F _ hFG
      (padic_polynomial_explicit r H n)

#print axioms padic_classification


/-- The main statement for d variables with the concrete lexicographic order. -/
theorem padic_classification_fin {p : ℕ} [Fact p.Prime] (n d : ℕ)
    (F : MvPolynomial (Fin d) ℤ_[p]) :
    ((p : MvPolynomial (Fin d) ℤ_[p]) ^ (n + 1) ∣ expand p F - F ^ p) ↔
      ∃ (r : Fin d →₀ ℕ) (H : MvPolynomial (Fin d) ℤ_[p]), (∀ x : Fin d, r x < p ^ n) ∧
        (p : MvPolynomial (Fin d) ℤ_[p]) ^ (n + 1) ∣ F - monomial r 1 * H ^ (p ^ n) :=
  padic_classification MonomialOrder.lex n F

#print axioms padic_classification_fin

end ArithmeticJet
