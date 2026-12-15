import DiagonalAssembly
import DiagonalBase
import PolynomialObstruction
import PaperDiagonalDerivative
import DiagonalResidues

namespace ArithmeticJet.LocalizedModel
open MvPolynomial ArithmeticJet.Diagonal
variable {σ : Type*} {p : ℕ} [Fact p.Prime]

theorem polynomial_diagonal_base [Fintype σ] (order : MonomialOrder σ)
    (m : σ → ℕ) (hm : ∀ i, 2 ≤ m i) (active : σ → Bool) (B : A σ p)
    (h : SolvesAt σ p (diagonalLocal m (fun i => by have := hm i; omega) active) 2
      (baseReduction σ p B)) :
    PolynomialDiagonalNormal 2 m active (map PadicInt.toZMod B) := by
  have hB : baseReduction σ p B ≠ 0 := by
    obtain ⟨F,hu,hr,_⟩ := h
    rw [← hr]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit F).2 hu
  obtain ⟨b,H,_,hb⟩ := diagonal_base_coeff_polynomial order m hm active B hB h
  refine ⟨b,H,?_⟩
  have ht (i : σ) : (if active i then 2-m i else 0) = 0 := by
    have := hm i
    split <;> omega
  simpa only [ht,pow_zero,one_mul,Nat.reduceSub,pow_one] using hb

theorem diagonal_form_of_polynomial_normal [Fintype σ] {k : ℕ}
    (m : σ → ℕ) (active : σ → Bool) (B : A σ p)
    (hB : baseReduction σ p B ≠ 0)
    (h : PolynomialDiagonalNormal k m active (map PadicInt.toZMod B)) :
    DiagonalForm k m active (baseReduction σ p B) := by
  classical
  obtain ⟨b,F,hF⟩ := h
  have hs : Function.Surjective (MvPolynomial.map (σ := σ) (PadicInt.toZMod (p := p))) :=
    MvPolynomial.map_surjective _ (ZMod.ringHom_surjective _)
  obtain ⟨H,hH⟩ := hs F
  rw [←hH] at hF
  have he : baseReduction σ p B =
    (∏ i, baseReduction σ p (X i : A σ p) ^ (p^(if active i then k-m i else 0)*b i)) *
      (baseReduction σ p H)^(p^(k-1)) := by
    apply (residueFieldEquiv σ p).injective
    simp only [map_mul,map_prod,map_pow,residueFieldEquiv_baseReduction,map_X]
    rw [hF,map_mul,map_prod]
    simp only [map_pow]
  have hn : baseReduction σ p H ≠ 0 := by
    intro hz
    apply hB
    rw [he,hz,zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),mul_zero]
  exact ⟨b,Units.mk0 _ hn,he⟩
theorem polynomial_diagonal_exact [Fintype σ] [DecidableEq σ] (order : MonomialOrder σ)
    (m : σ → ℕ) (hm : ∀ i, 2 ≤ m i) (active : σ → Bool)
    (n : ℕ) (B : A σ p)
    (hB : SolvesAt σ p (diagonalLocal m (fun i => by have := hm i; omega) active) (n+2)
      (baseReduction σ p B)) :
    PolynomialDiagonalNormal (n+2) m active (map PadicInt.toZMod B) := by
  classical
  apply diagonal_polynomial_induction m hm active (polynomial_diagonal_base order m hm active) _ n B hB
  intro k B b H D hk hs hrep hD i
  have he : baseReduction σ p B =
    (∏ j, baseReduction σ p (X j : A σ p) ^ (p^(if active j then k-m j else 0)*b j)) *
      (baseReduction σ p H)^(p^(k-1)) := by
    apply (residueFieldEquiv σ p).injective
    simp only [map_mul,map_prod,map_pow,residueFieldEquiv_baseReduction,map_X]
    rw [hrep,map_mul,map_prod]
    simp only [map_pow]
  rw [he] at hs
  have hH : baseReduction σ p H ≠ 0 := by
    intro hz
    rw [hz,zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),mul_zero] at hs
    obtain ⟨F,hu,hr,_⟩ := hs
    exact (IsLocalRing.residue_ne_zero_iff_isUnit F).2 hu hr
  have hd := polynomial_candidate_derivative k hk m hm active b H D hH hD hs i
  have hc : (active i = true ∧ m i + (if active i then k - m i else 0) = k) ↔
      (active i = true ∧ m i ≤ k) := by
    by_cases ha : active i = true
    · simp only [ha,if_true,true_and]
      omega
    · simp [ha]
  simpa only [hc] using hd

/-- Exact classification of all nonzero rational residues, with canonical exponent bounds. -/
theorem rational_diagonal_exact [Fintype σ] [DecidableEq σ]
    (order : MonomialOrder σ) (k : ℕ) (hk : 2 ≤ k)
    (m : σ → ℕ) (hm : ∀ i, 2 ≤ m i) (active : σ → Bool)
    (g : K σ p) (hg : g ≠ 0) :
    SolvesAt σ p (diagonalLocal m (fun i => by have := hm i; omega) active) k g ↔
      BoundedDiagonalForm k m active g := by
  have hpos : ∀ i, 0 < m i := fun i => by have := hm i; omega
  refine (rational_diagonal_of_polynomial (by omega : 0 < k) m hpos active ?_ g hg).trans
    (diagonal_form_iff_bounded k m hpos active g)
  intro a ha hs
  apply diagonal_form_of_polynomial_normal m active a ha
  have he : (k-2)+2 = k := by omega
  rw [← he] at hs ⊢
  exact polynomial_diagonal_exact order m hm active (k-2) a hs

#print axioms rational_diagonal_exact
end ArithmeticJet.LocalizedModel

