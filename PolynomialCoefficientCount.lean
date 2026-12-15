import PolynomialDegreeBounds

namespace ArithmeticJet.LocalizedModel
open MvPolynomial
variable {σ : Type*} {p : ℕ} [Fact p.Prime] [Fintype σ]

def Exponents (σ : Type*) (N : ℕ) := {a : σ →₀ ℕ // a.sum (fun _ e => e) ≤ N}
def DegreeBounded (σ : Type*) (p N : ℕ) :=
  {f : MvPolynomial σ (ZMod p) // f.totalDegree ≤ N}

private instance (N : ℕ) : Finite (Exponents σ N) := by
  apply Finite.of_injective (f := fun x i => (⟨x.val i, Nat.lt_succ_of_le (show x.val i ≤ N from ?_)⟩ : Fin (N+1)))
  · intro a b hab
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun hab i)
  · by_cases h : x.val i = 0
    · simp [h]
    · exact (Finset.single_le_sum (fun j _ => Nat.zero_le (x.val j))
        (Finsupp.mem_support_iff.2 h)).trans x.property

private noncomputable def coefficientEquiv [DecidableEq σ] (N : ℕ) :
    DegreeBounded σ p N ≃ (Exponents σ N → ZMod p) := by
  letI : Finite ↑({a : σ →₀ ℕ | a.sum (fun _ e => e) ≤ N}) := inferInstanceAs (Finite (Exponents σ N))
  let eb : DegreeBounded σ p N ≃ restrictTotalDegree σ (ZMod p) N :=
    Equiv.subtypeEquivRight fun f => (mem_restrictTotalDegree σ N f).symm
  exact eb.trans <| ((basisRestrictSupport (ZMod p) {a | a.sum (fun _ e => e) ≤ N}).repr.toEquiv).trans
    Finsupp.equivFunOnFinite

theorem card_degreeBounded [DecidableEq σ] (N : ℕ) :
    Nat.card (DegreeBounded σ p N) = p ^ Nat.card (Exponents σ N) := by
  rw [Nat.card_congr (coefficientEquiv (σ:=σ) (p:=p) N), Nat.card_fun]
  simp

private noncomputable def nonzeroDegreeEquiv (N : ℕ) :
    {H : MvPolynomial σ (ZMod p) // H ≠ 0 ∧ H.totalDegree ≤ N} ≃
      {H : DegreeBounded σ p N // H.val ≠ 0} where
  toFun H := ⟨⟨H.val,H.property.2⟩,H.property.1⟩
  invFun H := ⟨H.val.val,H.property,H.val.property⟩
  left_inv := by intro H; rfl
  right_inv := by intro H; rfl

private instance degreeBoundedFinite (N : ℕ) : Finite (DegreeBounded σ p N) := by
  classical exact Finite.of_equiv _ (coefficientEquiv (σ:=σ) (p:=p) N).symm

private instance nonzeroDegreeBoundedFinite (N : ℕ) :
    Finite {H : MvPolynomial σ (ZMod p) // H ≠ 0 ∧ H.totalDegree ≤ N} :=
  Finite.of_equiv _ (nonzeroDegreeEquiv (σ:=σ) (p:=p) N).symm

theorem card_nonzeroDegreeBounded (N : ℕ) :
    Nat.card {H : MvPolynomial σ (ZMod p) // H ≠ 0 ∧ H.totalDegree ≤ N} =
      p ^ Nat.card (Exponents σ N) - 1 := by
  classical
  rw [Nat.card_congr (nonzeroDegreeEquiv (σ:=σ) (p:=p) N)]
  let A := DegreeBounded σ p N
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite {H : A // H.val = 0}
  letI := Fintype.ofFinite {H : A // H.val ≠ 0}
  have h1 : Nat.card {H : A // H.val = 0} = 1 := by
    letI : Subsingleton {H : A // H.val = 0} :=
      ⟨fun a b => Subtype.ext (Subtype.ext (a.property.trans b.property.symm))⟩
    exact Nat.card_of_subsingleton ⟨⟨0,by simp⟩,rfl⟩
  have he : Nat.card {H : A // H.val ≠ 0} =
      Nat.card A - Nat.card {H : A // H.val = 0} := by
    simpa only [Nat.card_eq_fintype_card] using
      Fintype.card_subtype_compl (fun (H : A) => H.val = 0)
  rw [he,h1]
  exact congrArg (fun n : ℕ => n-1) (card_degreeBounded (σ:=σ) (p:=p) N)

def AdmissibleIndices (σ : Type*) [Fintype σ] (p k : ℕ)
    (m : σ → ℕ) (active : σ → Bool) (D : ℕ) :=
    {r : σ → Fin (p^(k-1)) //
        (∀ i, p^(if active i then k-m i else 0) ∣ (r i).val) ∧
          (∑ i, (r i).val) ≤ D}

noncomputable instance (k : ℕ) (m : σ → ℕ) (active : σ → Bool) (D : ℕ) :
    Fintype (AdmissibleIndices σ p k m active D) := by
  classical unfold AdmissibleIndices; infer_instance

theorem card_degree_bounded_diagonal_normal (k : ℕ)
    (m : σ → ℕ) (hm : ∀ i, 0 < m i) (active : σ → Bool) (D : ℕ) :
    Nat.card {f : MvPolynomial σ (ZMod p) // f ≠ 0 ∧
      PolynomialDiagonalNormal k m active f ∧ f.totalDegree ≤ D} =
    ∑ a : AdmissibleIndices σ p k m active D,
      (p ^ Nat.card (Exponents σ ((D-(∑ i, (a.val i).val))/p^(k-1))) - 1) := by
  classical
  rw [Nat.card_congr (polynomialDiagonalCountingEquiv k m hm active D).symm]
  let T := AdmissibleIndices σ p k m active D
  let F (a : T) := {H : MvPolynomial σ (ZMod p) //
    H ≠ 0 ∧ H.totalDegree ≤ (D-(∑ i, (a.val i).val))/p^(k-1)}
  letI : ∀ a, Finite (F a) := fun _ => nonzeroDegreeBoundedFinite _
  have hc : Nat.card (Sigma F) = ∑ a, Nat.card (F a) := Nat.card_sigma
  refine hc.trans ?_
  exact Finset.sum_congr rfl fun a _ => card_nonzeroDegreeBounded (σ := σ) (p := p) _

#print axioms card_degree_bounded_diagonal_normal
end ArithmeticJet.LocalizedModel
