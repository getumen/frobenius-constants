
import DiagonalInduction
import PaperDiagonal
import RationalReduction

namespace ArithmeticJet.LocalizedModel
open MvPolynomial ArithmeticJet.Diagonal
variable {σ : Type*} {p : ℕ} [Fact p.Prime]

/-- The stated polynomial normal form, with the coordinate exponents not
yet reduced modulo the universal p-th-power subgroup. -/
def PolynomialDiagonalNormal [Fintype σ] (k : ℕ) (m : σ → ℕ) (active : σ → Bool)
    (f : MvPolynomial σ (ZMod p)) : Prop :=
  ∃ b : σ → ℕ, ∃ H : MvPolynomial σ (ZMod p),
    f = (∏ i, (X i : MvPolynomial σ (ZMod p))^
      (p^(if active i then k-m i else 0)*b i)) * H^(p^(k-1))

/-- Induction assembling the diagonal classification. The only geometric
inputs are the level-two base case and the derivative equations of the
next correction for an existing normal form. -/
theorem diagonal_polynomial_induction [Fintype σ] [DecidableEq σ]
    (m : σ → ℕ) (hm : ∀ i, 2 ≤ m i) (active : σ → Bool)
    (hbase : ∀ B : A σ p,
      SolvesAt σ p (diagonalLocal m (fun i => by have := hm i; omega) active) 2
        (baseReduction σ p B) →
      PolynomialDiagonalNormal 2 m active (map PadicInt.toZMod B))
    (hstep : ∀ (k : ℕ) (B : A σ p) (b : σ → ℕ) (H D : A σ p),
      2 ≤ k →
      SolvesAt σ p (diagonalLocal m (fun i => by have := hm i; omega) active) (k+1)
        (baseReduction σ p B) →
      map PadicInt.toZMod B = (∏ i, (X i : MvPolynomial σ (ZMod p))^
        (p^(if active i then k-m i else 0)*b i)) * (map PadicInt.toZMod H)^(p^(k-1)) →
      diagonalPhi p m active H - H^p = (p : A σ p)*D →
      ∀ i, C (if active i = true ∧ m i ≤ k then (b i : ZMod p) else 0) *
        (map PadicInt.toZMod H)^p + X i^p * pderiv i (map PadicInt.toZMod D) = 0)
    (n : ℕ) (B : A σ p)
    (hB : SolvesAt σ p (diagonalLocal m (fun i => by have := hm i; omega) active) (n+2)
      (baseReduction σ p B)) :
    PolynomialDiagonalNormal (n+2) m active (map PadicInt.toZMod B) := by
  classical
  let Φ : R σ p →+* R σ p := diagonalLocal m (fun i => by have := hm i; omega) active
  induction n with
  | zero => exact hbase B hB
  | succ n ih =>
    let k := n+2
    have hk : 2 ≤ k := by dsimp [k]; omega
    have hBs : SolvesAt σ p Φ (k+1) (baseReduction σ p B) := by
      simpa only [k,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hB
    have hlow : SolvesAt σ p Φ k (baseReduction σ p B) := by
      obtain ⟨F,hFu,hFr,hFs⟩ := hBs
      exact ⟨F,hFu,hFr,(pow_dvd_pow _ (by omega : k≤k+1)).trans hFs⟩
    obtain ⟨b,F,hF⟩ := ih hlow
    have hs : Function.Surjective
        (MvPolynomial.map (σ := σ) (PadicInt.toZMod (p := p))) :=
      MvPolynomial.map_surjective _ (ZMod.ringHom_surjective _)
    obtain ⟨H,hH⟩ := hs F
    have hFn : F ≠ 0 := by
      intro hzero
      have hz : map PadicInt.toZMod B = 0 := by rw [hF,hzero,zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),mul_zero]
      have hred := residueFieldEquiv_baseReduction (p:=p) B
      rw [hz,map_zero] at hred
      have hz' := (residueFieldEquiv σ p).injective (hred.trans (map_zero _).symm)
      obtain ⟨U,hu,hr,_⟩ := hBs
      have hn := (IsLocalRing.residue_ne_zero_iff_isUnit U).2 hu
      exact hn (hr.trans hz')
    have hD0 := diagonalPhi_base (p:=p) m (fun i => by have := hm i; omega) active H
    unfold Approx at hD0
    rw [pow_one] at hD0
    obtain ⟨D,hD⟩ := hD0
    have hd := derivative_of_diagonal_defect (p := p) m hm active
    let c (i : σ) : ZMod p := if active i = true ∧ m i ≤ k then b i else 0
    have hce : ∀ i, C (c i) * F^p + X i^p * pderiv i (map PadicInt.toZMod D) = 0 := by
      intro i
      rw [← hH]
      exact hstep k B b H D hk hBs (by simpa only [hH] using hF) hD i
    have hd' : ∀ i, pderiv i (map PadicInt.toZMod D) =
      X i^(p-1)*(pderiv i F)^p - F^(p-1)*pderiv i F := by
      intro i
      simpa only [hH] using hd i H D hD
    obtain ⟨hc,r,J,_,hJ⟩ := integrate_diagonal_obstruction F _ hFn c hd' hce
    have hh : ∀ i, active i=true → m i≤k → (b i:ZMod p)=0 := by
      intro i ha hm'
      simpa [c,ha,hm'] using hc i
    obtain ⟨b',hb'⟩ := update_polynomial_normal_form hk m b hm active r F J hJ hh
    have hz : PolynomialDiagonalNormal (k+1) m active (map PadicInt.toZMod B) :=
      ⟨b',J,hF.trans hb'⟩
    simpa only [k,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hz

#print axioms diagonal_polynomial_induction

end ArithmeticJet.LocalizedModel

