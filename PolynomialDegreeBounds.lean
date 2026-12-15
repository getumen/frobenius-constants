import FullDiagonalClassification
import DiagonalUniqueness
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

namespace ArithmeticJet.LocalizedModel
open MvPolynomial ArithmeticJet.Diagonal
variable {σ : Type*} {p : ℕ} [Fact p.Prime] [Fintype σ]

private theorem degree_prod_X [DecidableEq σ] (s : Finset σ) (a : σ → ℕ) :
    (∏ i ∈ s, (X i : MvPolynomial σ (ZMod p)) ^ a i).totalDegree =
      ∑ i ∈ s, a i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons, totalDegree_mul_of_isDomain, totalDegree_X_pow, ih]
    · exact pow_ne_zero _ (X_ne_zero _)
    · exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (X_ne_zero _)

private theorem degree_pow_exact (H : MvPolynomial σ (ZMod p)) (hH : H ≠ 0) (q : ℕ) :
    (H^q).totalDegree = q * H.totalDegree := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hH) hH, ih, Nat.succ_mul]

theorem degree_diagonal_rep [DecidableEq σ] (r : σ → ℕ) (q : ℕ)
    (H : MvPolynomial σ (ZMod p)) (hH : H ≠ 0) :
    ((∏ i, (X i : MvPolynomial σ (ZMod p)) ^ r i) * H^q).totalDegree =
      (∑ i, r i) + q * H.totalDegree := by
  rw [totalDegree_mul_of_isDomain, degree_prod_X, degree_pow_exact H hH]
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (X_ne_zero _)
  · exact pow_ne_zero _ hH

theorem polynomial_diagonal_normalize [DecidableEq σ] (k : ℕ)
    (m : σ → ℕ) (hm : ∀ i, 0 < m i) (active : σ → Bool)
    (f : MvPolynomial σ (ZMod p)) (hf : f ≠ 0) (h : PolynomialDiagonalNormal k m active f) :
    ∃ r : σ → ℕ, (∀ i, r i < p^(k-1)) ∧
      (∀ i, p^(if active i then k-m i else 0) ∣ r i) ∧
      ∃ H : MvPolynomial σ (ZMod p), H ≠ 0 ∧
        f = (∏ i, X i ^ r i) * H^(p^(k-1)) := by
  obtain ⟨b,H,hf_eq⟩ := h
  let q := p ^ (k-1)
  let t (i : σ) := if active i then k-m i else 0
  let a (i : σ) := p^(t i) * b i
  let r (i : σ) := a i % q
  let j (i : σ) := a i / q
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  have hrd (i : σ) : p^t i ∣ r i := by
    have hle : t i ≤ k-1 := by
      dsimp [t]
      split
      · have := hm i; omega
      · omega
    exact (Nat.dvd_mod_iff (pow_dvd_pow p hle)).2 (by simp [a])
  have hH : H ≠ 0 := by
    intro hz
    apply hf
    rw [hf_eq,hz,zero_pow (Nat.ne_of_gt hq),mul_zero]
  let M : MvPolynomial σ (ZMod p) := ∏ i, X i ^ j i
  refine ⟨r,fun i => Nat.mod_lt _ hq,hrd,M*H,
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_ne_zero _)) hH,?_⟩
  change f = (∏ i, X i ^ r i) * (M*H)^q
  change f = (∏ i, X i ^ a i) * H^q at hf_eq
  rw [hf_eq,mul_pow,← mul_assoc]
  dsimp [M]
  rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_mul,← pow_add, Nat.mul_comm (j i), Nat.mod_add_div]

/-- The degree-bounded diagonal classification, including the unperturbed case
by taking all coordinates inactive. The witness has the exact degree cost. -/
theorem polynomial_diagonal_degree_bounded [DecidableEq σ]
    (k : ℕ) (hk : 0 < k) (m : σ → ℕ) (hm : ∀ i, 2 ≤ m i)
    (active : σ → Bool) (B : A σ p) (hB : baseReduction σ p B ≠ 0)
    (D : ℕ) :
    (SolvesAt σ p (diagonalLocal m (fun i => by have := hm i; omega) active) k
        (baseReduction σ p B) ∧ (map PadicInt.toZMod B).totalDegree ≤ D) ↔
    ∃ r : σ → ℕ, (∀ i, r i < p^(k-1)) ∧
      (∀ i, p^(if active i then k-m i else 0) ∣ r i) ∧
      ∃ H : MvPolynomial σ (ZMod p), H ≠ 0 ∧
        map PadicInt.toZMod B = (∏ i, X i ^ r i) * H^(p^(k-1)) ∧
        (∑ i, r i) + p^(k-1) * H.totalDegree ≤ D := by
  have hpos : ∀ i, 0 < m i := fun i => by have := hm i; omega
  constructor
  · rintro ⟨hs,hD⟩
    have hBbar : map PadicInt.toZMod B ≠ 0 := by
      intro h0
      apply hB
      apply (residueFieldEquiv σ p).injective
      rw [map_zero,residueFieldEquiv_baseReduction,h0,map_zero]
    have hnorm : PolynomialDiagonalNormal k m active (map PadicInt.toZMod B) := by
      by_cases h : 2 ≤ k
      · letI : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
        have he : (k-2)+2 = k := by omega
        rw [← he] at hs ⊢
        exact polynomial_diagonal_exact MonomialOrder.lex m hm active (k-2) B hs
      · have he : k = 1 := by omega
        subst k
        have he0 (i : σ) : (if active i then 1-m i else 0) = 0 := by
          have := hm i
          split <;> omega
        refine ⟨0,map PadicInt.toZMod B,?_⟩
        simp [he0]
    obtain ⟨r,hr,hdiv,H,hH,he⟩ := polynomial_diagonal_normalize k m hpos active _ hBbar hnorm
    refine ⟨r,hr,hdiv,H,hH,he,?_⟩
    rw [he,degree_diagonal_rep r _ H hH] at hD
    exact hD
  · rintro ⟨r,hr,hdiv,H,hH,he,hD⟩
    refine ⟨?_,?_⟩
    · apply (rational_diagonal_exact_positive k hk m hm active _ hB).2
      apply (diagonal_form_iff_bounded k m hpos active _).1
      apply diagonal_form_of_polynomial_normal m active B hB
      choose b hb using hdiv
      exact ⟨b,H,by simpa only [← hb] using he⟩
    · rw [he,degree_diagonal_rep r _ H hH]
      exact hD

theorem bounded_polynomial_rep_unique [DecidableEq σ] (k : ℕ)
    (a b : σ → ℕ) (ha : ∀ i, a i < p^(k-1)) (hb : ∀ i, b i < p^(k-1))
    (U V : MvPolynomial σ (ZMod p)) (hu : U ≠ 0) (hv : V ≠ 0)
    (he : (∏ i, X i ^ a i) * U^(p^(k-1)) =
      (∏ i, X i ^ b i) * V^(p^(k-1))) : a = b ∧ U = V := by
  let L := FractionRing (MvPolynomial σ (ZMod p))
  let iota := algebraMap (MvPolynomial σ (ZMod p)) L
  have hi := IsFractionRing.injective (MvPolynomial σ (ZMod p)) L
  let u : Lˣ := Units.mk0 (iota U) ((map_ne_zero_iff _ hi).2 hu)
  let v : Lˣ := Units.mk0 (iota V) ((map_ne_zero_iff _ hi).2 hv)
  have hL : iota (∏ i, X i ^ a i) * (u : L)^(p^(k-1)) =
    iota (∏ i, X i ^ b i) * (v : L)^(p^(k-1)) := by
    simpa only [map_mul,map_pow,u,v,Units.val_mk0] using congrArg iota he
  have hab : a = b := by
    funext j
    have hm := fraction_monomial_eq_mod (p^(k-1)) a b u v hL j
    simpa only [Nat.mod_eq_of_lt (ha j),Nat.mod_eq_of_lt (hb j)] using hm
  refine ⟨hab,?_⟩
  subst b
  have hpows := mul_left_cancel₀
    (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (X_ne_zero j)) he
  have hfrob : Function.Injective (frobenius (MvPolynomial σ (ZMod p)) p) :=
    frobenius_inj _ _
  apply (hfrob.iterate (k-1))
  simpa only [iterate_frobenius] using hpows

/-- The nonzero degree-bounded normal forms are indexed without repetitions
by an admissible exponent vector and a nonzero coefficient polynomial. -/
noncomputable def polynomialDiagonalCountingEquiv [DecidableEq σ]
    (k : ℕ) (m : σ → ℕ) (hm : ∀ i, 0 < m i) (active : σ → Bool) (D : ℕ) :
    (Σ a : {r : σ → Fin (p^(k-1)) //
        (∀ i, p^(if active i then k-m i else 0) ∣ (r i).val) ∧
          (∑ i, (r i).val) ≤ D},
      {H : MvPolynomial σ (ZMod p) // H ≠ 0 ∧
        H.totalDegree ≤ (D-(∑ i, (a.val i).val))/p^(k-1)}) ≃
    {f : MvPolynomial σ (ZMod p) // f ≠ 0 ∧
      PolynomialDiagonalNormal k m active f ∧ f.totalDegree ≤ D} := by
  classical
  let q := p^(k-1)
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  let P (a : σ → ℕ) : MvPolynomial σ (ZMod p) := ∏ i, X i ^ a i
  letI : ∀ a : σ → ℕ, Decidable (∀ i, p^(if active i then k-m i else 0) ∣ a i) :=
    fun _ => Classical.propDecidable _
  refine Equiv.ofBijective (fun z => ⟨P (fun i => (z.1.val i).val)*z.2.val^q,?_⟩) ?_
  · obtain ⟨a,H⟩ := z
    refine ⟨mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (X_ne_zero i)) (pow_ne_zero _ H.property.1),?_,?_⟩
    · choose b hb using a.property.1
      exact ⟨b,H.val,by simp only [P,q,← hb]⟩
    · have hB := (Nat.le_div_iff_mul_le hq).1 H.property.2
      rw [Nat.mul_comm] at hB
      simpa only [P, degree_diagonal_rep _ _ _ H.property.1] using
        (show (∑ i, (a.val i).val)+q*H.val.totalDegree ≤ D by omega)
  · constructor
    · intro a b h
      obtain ⟨ha,hH⟩ := bounded_polynomial_rep_unique k
        (fun i => (a.1.val i).val) (fun i => (b.1.val i).val)
        (fun i => (a.1.val i).isLt) (fun i => (b.1.val i).isLt)
        a.2.val b.2.val a.2.property.1 b.2.property.1 (congrArg Subtype.val h)
      have he : a.1 = b.1 := Subtype.ext (funext fun i => Fin.ext (congrFun ha i))
      cases a with
      | mk av ah =>
        cases b with
        | mk bv bh =>
          dsimp at he
          subst bv
          congr
          exact Subtype.ext hH
    · rintro ⟨f,hf,hform,hD⟩
      obtain ⟨r,hr,hmr,H,hH,he⟩ := polynomial_diagonal_normalize k m hm active f hf hform
      rw [he,degree_diagonal_rep r _ H hH] at hD
      have hs : (∑ i, r i) ≤ D := by omega
      have hd : H.totalDegree ≤ (D-(∑ i,r i))/q := by
        apply (Nat.le_div_iff_mul_le hq).2
        rw [Nat.mul_comm]
        dsimp [q]
        omega
      exact ⟨⟨⟨fun i => ⟨r i,hr i⟩,hmr,hs⟩,⟨H,hH,hd⟩⟩,Subtype.ext he.symm⟩

#print axioms polynomial_diagonal_normalize
#print axioms degree_diagonal_rep
#print axioms bounded_polynomial_rep_unique
#print axioms polynomialDiagonalCountingEquiv
#print axioms polynomial_diagonal_degree_bounded
end ArithmeticJet.LocalizedModel
