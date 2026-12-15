import PolynomialStarsBars

namespace ArithmeticJet.LocalizedModel
open MvPolynomial ArithmeticJet.Diagonal
variable {σ : Type*} {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem totalDegree_map_le' {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (F : MvPolynomial σ R) : (map φ F).totalDegree ≤ F.totalDegree :=
  Finset.sup_mono (support_map_subset φ F)

theorem polynomial_degree_preserving_lift (h : MvPolynomial σ (ZMod p)) :
    ∃ H : A σ p, map PadicInt.toZMod H = h ∧ H.totalDegree ≤ h.totalDegree := by
  classical
  have hs : Function.Surjective (PadicInt.toZMod (p:=p)) := ZMod.ringHom_surjective _
  choose c hc using hs
  let H : A σ p := ∑ e ∈ h.support, monomial e (c (h.coeff e))
  refine ⟨H,?_,?_⟩
  · simp only [H,map_sum,map_monomial,hc]
    exact support_sum_monomial_coeff h
  · unfold H
    apply totalDegree_finsetSum_le
    intro e he
    exact (totalDegree_monomial_le e _).trans (le_totalDegree he)

/-- Every degree-bounded residue in normal form has a degree-bounded
polynomial representative solving the original divisibility equation. -/
theorem polynomial_diagonal_bounded_representative [Fintype σ]
    (k : ℕ) (hk : 0 < k) (m : σ → ℕ) (hm : ∀ i, 0 < m i)
    (active : σ → Bool) (f : MvPolynomial σ (ZMod p))
    (hf : f ≠ 0) (hn : PolynomialDiagonalNormal k m active f) :
    ∃ F : A σ p, map PadicInt.toZMod F = f ∧ F.totalDegree ≤ f.totalDegree ∧
      Approx p k (diagonalPhi p m active) F := by
  classical
  obtain ⟨r,_,hr,H,hH,hf_eq⟩ := polynomial_diagonal_normalize k m hm active f hf hn
  obtain ⟨G,hG,hD⟩ := polynomial_degree_preserving_lift H
  let m' i := if active i then m i else k
  have hm' (i : σ) : 0 < m' i := by
    dsimp [m']
    split
    · exact hm i
    · exact hk
  have ht (i : σ) : k - m' i = (if active i then k-m i else 0) := by
    dsimp [m']
    split <;> simp
  have hΦ : diagonalPhi (R:=ℤ_[p]) p m' active = diagonalPhi p m active := by
    unfold diagonalPhi
    congr 1
    funext i
    dsimp [m']
    split <;> simp
  choose b hb using hr
  let M : A σ p := ∏ i, X i ^ r i
  let F : A σ p := M * G^(p^(k-1))
  refine ⟨F,?_,?_,?_⟩
  · simp only [F,M,map_mul,map_pow,map_prod,map_X,hG,hf_eq]
  · have hM : M.totalDegree ≤ ∑ i, r i := by
      unfold M
      simpa only [totalDegree_X_pow] using
        totalDegree_finset_prod Finset.univ (fun i => (X i : A σ p)^r i)
    have hF := totalDegree_mul M (G^(p^(k-1)))
    rw [hf_eq,degree_diagonal_rep r _ H hH]
    exact hF.trans (Nat.add_le_add hM ((totalDegree_pow G _).trans
      (Nat.mul_le_mul_left _ hD)))
  · rw [← hΦ]
    have hh := padic_diagonal_explicit hk m' hm' active b G
    simpa only [ht,← hb,F,M] using hh

#print axioms polynomial_degree_preserving_lift
#print axioms polynomial_diagonal_bounded_representative
end ArithmeticJet.LocalizedModel
