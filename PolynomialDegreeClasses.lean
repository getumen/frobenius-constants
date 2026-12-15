import PolynomialDegreeRepresentatives
import PolynomialLiftUniqueness
namespace ArithmeticJet.LocalizedModel
open MvPolynomial ArithmeticJet.Diagonal
variable {σ : Type*} {p : ℕ} [Fact p.Prime] [Fintype σ]

def BoundedPolySolutions (σ : Type*) [Fintype σ] (p : ℕ) [Fact p.Prime] (k : ℕ)
    (m : σ → ℕ) (active : σ → Bool) (D : ℕ) :=
  {F : A σ p // F.totalDegree ≤ D ∧ Approx p k (diagonalPhi p m active) F}

private noncomputable def degreeSolutionReduction (k : ℕ) (hk : 0 < k)
    (m : σ → ℕ) (hm : ∀ i, 2 ≤ m i) (active : σ → Bool) (D : ℕ) :
    BoundedPolySolutions σ p k m active D →
      {f : MvPolynomial σ (ZMod p) // PolynomialDiagonalNormal k m active f ∧ f.totalDegree ≤ D} := by
  classical
  intro F
  refine ⟨map PadicInt.toZMod F.val,?_,?_⟩
  · by_cases hF : baseReduction σ p F.val = 0
    · have hm0 : map PadicInt.toZMod F.val = 0 := by
        have he := congrArg (residueFieldEquiv σ p) hF
        rw [residueFieldEquiv_baseReduction,map_zero] at he
        exact IsFractionRing.injective (MvPolynomial σ (ZMod p)) _ (he.trans (map_zero _).symm)
      rw [hm0]
      exact ⟨0,0,by simp [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]⟩
    · have hpos : ∀ i, 0 < m i := fun i => by have := hm i; omega
      have hkk : k-1+1 = k := by omega
      have hs : SolvesAt σ p (diagonalLocal m hpos active) k (baseReduction σ p F.val) := by
        have hh := (polynomial_descent σ p (diagonalPhi p m active)
          (diagonal_base_reduction m hpos active) F.val hF (k-1)).2
          ⟨F.val,rfl,by rw [hkk]; exact F.property.2⟩
        simpa only [hkk] using hh
      have hD : (map PadicInt.toZMod F.val).totalDegree ≤ D :=
        (Finset.sup_mono (support_map_subset _ F.val)).trans F.property.1
      obtain ⟨r,hr,hdiv,H,hH,he,hD⟩ :=
        (polynomial_diagonal_degree_bounded k hk m hm active F.val hF D).1 ⟨hs,hD⟩
      choose b hb using hdiv
      exact ⟨b,H,by simpa only [← hb] using he⟩
  · exact (Finset.sup_mono (support_map_subset _ F.val)).trans F.property.1

/-- Degree-bounded classes modulo p^k; only one degree-bounded representative
is required. The relation is equality in the quotient by the ideal (p^k). -/
noncomputable def BoundedPolySolutionClasses (σ : Type*) [Fintype σ] (p : ℕ)
    [Fact p.Prime] (k : ℕ) (m : σ → ℕ) (active : σ → Bool) (D : ℕ) :=
  Quotient (Setoid.ker (fun F : BoundedPolySolutions σ p k m active D =>
    Ideal.Quotient.mk (Ideal.span {(p : A σ p)^k}) F.val))

noncomputable def polynomialDiagonalClassRedEquiv
    (k : ℕ) (hk : 0 < k) (m : σ → ℕ) (hm : ∀ i, 2 ≤ m i)
    (active : σ → Bool) (D : ℕ) :
    BoundedPolySolutionClasses σ p k m active D ≃
      {f : MvPolynomial σ (ZMod p) // PolynomialDiagonalNormal k m active f ∧ f.totalDegree ≤ D} := by
  classical
  let S := BoundedPolySolutions σ p k m active D
  let I : Ideal (A σ p) := Ideal.span {(p : A σ p)^k}
  let mk := Ideal.Quotient.mk I
  let E := residueFieldEquiv σ p
  let red := degreeSolutionReduction (p:=p) k hk m hm active D
  let Q := BoundedPolySolutionClasses σ p k m active D
  have hpos : ∀ i, 0 < m i := fun i => by have := hm i; omega
  have hkk : k-1+1 = k := by omega
  have congr_of_red (F G : S) (h : red F = red G) : mk F.val = mk G.val := by
    apply (Ideal.Quotient.eq).2
    change F.val - G.val ∈ Ideal.span {(p : A σ p)^k}
    rw [Ideal.mem_span_singleton]
    have hr : baseReduction σ p F.val = baseReduction σ p G.val := by
      apply E.injective
      simp only [E,residueFieldEquiv_baseReduction]
      rw [show (map PadicInt.toZMod F.val : MvPolynomial σ (ZMod p)) =
        map PadicInt.toZMod G.val from congrArg Subtype.val h]
    have hF : (p : A σ p)^(k-1+1) ∣ diagonalPhi p m active F.val - F.val^p := by
      rw [hkk]; exact F.property.2
    have hG : (p : A σ p)^(k-1+1) ∣ diagonalPhi p m active G.val - G.val^p := by
      rw [hkk]; exact G.property.2
    simpa only [hkk] using
      polynomial_lift_unique (k-1) (diagonalPhi p m active)
        (diagonal_base_reduction m hpos active) F.val G.val hF hG hr
  have red_of_congr (F G : S) (h : mk F.val = mk G.val) : red F = red G := by
    have hp0 : (p : A σ p)^k ∣ F.val - G.val :=
      Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h)
    have hp1 := (pow_dvd_pow (p : A σ p) (show 1 ≤ k by omega)).trans hp0
    have hz := (baseReduction_dvd σ p _).2 (by simpa only [pow_one] using hp1)
    have he : baseReduction σ p F.val = baseReduction σ p G.val :=
      sub_eq_zero.mp (by simpa only [map_sub] using hz)
    apply Subtype.ext
    refine IsFractionRing.injective (MvPolynomial σ (ZMod p)) (FractionRing (MvPolynomial σ (ZMod p))) ?_
    simpa only [E,residueFieldEquiv_baseReduction] using congrArg E he
  let f : Q → _ := Quotient.lift red red_of_congr
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro F G h
    exact Quotient.sound (congr_of_red F G h)
  · intro t
    by_cases ht : t.val = 0
    · let s : S := ⟨0,by simp,by simp [Approx,zero_pow (Fact.out : p.Prime).ne_zero]⟩
      exact ⟨Quotient.mk _ s,Subtype.ext (by simpa [f,red,degreeSolutionReduction,s] using ht.symm)⟩
    · obtain ⟨F,hF,hD,hA⟩ := polynomial_diagonal_bounded_representative k hk m hpos active t.val ht t.property.1
      let s : S := ⟨F,hD.trans t.property.2,hA⟩
      exact ⟨Quotient.mk _ s,Subtype.ext hF⟩

theorem card_boundedPolynomialSolutionClasses [DecidableEq σ]
    (k : ℕ) (hk : 0 < k) (m : σ → ℕ) (hm : ∀ i, 2 ≤ m i)
    (active : σ → Bool) (D : ℕ) :
    Nat.card (BoundedPolySolutionClasses σ p k m active D) =
    1 + ∑ a : AdmissibleIndices σ p k m active D,
      (let N := (D-(∑ i, (a.val i).val))/p^(k-1)
       p ^ Nat.choose (N + Fintype.card σ) N - 1) := by
  rw [Nat.card_congr (polynomialDiagonalClassRedEquiv k hk m hm active D)]
  exact card_all_degree_bounded_diagonal_choose k m (fun i => by have := hm i; omega) active D

#print axioms card_boundedPolynomialSolutionClasses
#print axioms polynomialDiagonalClassRedEquiv
end ArithmeticJet.LocalizedModel
