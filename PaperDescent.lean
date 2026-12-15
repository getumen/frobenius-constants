
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import PaperReflection
import RationalReduction
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

namespace ArithmeticJet.LocalizedModel
open MvPolynomial ArithmeticJet.Reflection
variable (σ : Type*) (p : ℕ) [Fact p.Prime]

private abbrev Abar := MvPolynomial σ (ZMod p)
private noncomputable abbrev mapCoeffs : A σ p →+* Abar σ p := MvPolynomial.map PadicInt.toZMod
private theorem mapCoeffs_surj : Function.Surjective (mapCoeffs σ p) :=
  MvPolynomial.map_surjective _ (ZMod.ringHom_surjective PadicInt.toZMod)

/-- The polynomial subring of the residue fraction field is closed under pth roots. -/
theorem polynomial_root_descent (D : A σ p) (z : K σ p)
    (hz : z^p = baseReduction σ p D) :
    ∃ G : A σ p, baseReduction σ p G = z := by
  let e := residueFieldEquiv σ p
  have he : (e z)^p = algebraMap (Abar σ p) (FractionRing (Abar σ p)) (mapCoeffs σ p D) := by
    rw [← map_pow, hz]
    exact residueFieldEquiv_baseReduction D
  have hi : IsIntegral (Abar σ p) ((e z)^p) := by
    rw [he]
    exact isIntegral_algebraMap
  letI : Nonempty (GCDMonoid (Abar σ p)) := ⟨UniqueFactorizationMonoid.toGCDMonoid _⟩
  obtain ⟨g,hg⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (Fact.out : p.Prime).pos hi
  obtain ⟨G,hG⟩ := mapCoeffs_surj σ p g
  refine ⟨G,e.injective ?_⟩
  change residueFieldEquiv σ p (baseReduction σ p G) = e z
  rw [residueFieldEquiv_baseReduction,hG,hg]

#print axioms polynomial_root_descent



theorem baseReduction_dvd (F : A σ p) :
    baseReduction σ p F = 0 ↔ (p : A σ p) ∣ F := by
  rw [baseReduction_eq_zero, primeIdeal, Ideal.mem_span_singleton]

/-- A localized lift of a nonzero polynomial residue has a polynomial witness
at the same precision. Divisibility on the right is in the polynomial ring. -/
theorem polynomial_descent
    (f : A σ p →+* A σ p)
    (hf : ∀ x, baseReduction σ p (f x) = baseReduction σ p x ^ p)
    (B : A σ p) (hB : baseReduction σ p B ≠ 0) (n : ℕ) :
    SolvesAt σ p (localizedLift σ p f hf) (n+1) (baseReduction σ p B) ↔
    ∃ F : A σ p, baseReduction σ p F = baseReduction σ p B ∧
      (p : A σ p)^(n+1) ∣ f F-F^p := by
  let l : A σ p →+* R σ p := algebraMap _ _
  let Φ := localizedLift σ p f hf
  let ρ := reduction σ p
  let g := baseReduction σ p B
  have hp : p.Prime := Fact.out
  have hl (F : A σ p) : Φ (l F) = l (f F) :=
    Localization.localRingHom_to_map _ _ _ _ _
  have hρ (F : A σ p) : ρ (l F) = baseReduction σ p F := rfl
  have hpl : ∀ F : A σ p, ρ (Φ (l F)) = (ρ (l F))^p :=
    fun F => localizedLift_residue σ p f hf (l F)
  constructor
  · induction n with
    | zero =>
      intro _
      refine ⟨B,rfl,?_⟩
      simpa using (baseReduction_dvd σ p _).1 (by simp [map_sub,map_pow,hf])
    | succ n ih =>
      intro hh
      have hstep : SolvesAt σ p Φ (n+1) g := by
        obtain ⟨U,hU,hr,hdiv⟩ := hh
        exact ⟨U,hU,hr,(pow_dvd_pow _ (by omega : n+1≤n+1+1)).trans hdiv⟩
      obtain ⟨F,hF,D,hD⟩ := ih hstep
      have hDloc : Φ (l F)-(l F)^p = (p : R σ p)^(n+1)*l D := by
        rw [hl]
        simpa only [map_sub,map_pow,map_mul,map_natCast] using congrArg l hD
      have hs : Sol p ρ Φ (n+2) (ρ (l F)) := by
        rw [hρ,hF]
        exact (solvesAt_iff σ p Φ _ g hB).1 hh
      obtain ⟨z,hz⟩ := (correction hp (prime_ne_zero σ p) ρ Φ
        (reduction_surjective σ p) (reduction_eq_zero σ p)
        (localizedLift_residue σ p f hf) n _ _ hDloc).1 hs
      obtain ⟨G,hG⟩ := polynomial_root_descent σ p D z hz
      let W := F-(p : A σ p)^(n+1)*G
      have hp0 : baseReduction σ p (p : A σ p) = 0 := (baseReduction_dvd σ p _).2 dvd_rfl
      have hnear : (p : A σ p)^(n+1) ∣ W-F := ⟨-G,by dsimp [W]; ring⟩
      have hd := gain hp n hnear
      have hc : (p : A σ p) ∣ D-f G := by
        apply (baseReduction_dvd σ p _).1
        rw [map_sub,hf,hG,hz]
        exact sub_self _
      have hprem : (p : A σ p)^(n+2) ∣ (p : A σ p)^(n+1)*(D-f G) := by
        rw [show n+2=n+1+1 by omega,pow_succ]
        exact mul_dvd_mul_left _ hc
      refine ⟨W,?_,?_⟩
      · change baseReduction σ p (F-(p : A σ p)^(n+1)*G) = _
        rw [map_sub,map_mul,map_pow,hp0,zero_pow (by omega : n+1 ≠ 0),zero_mul,sub_zero,hF]
      · have hd' : f F= (p : A σ p)^(n+1)*D+F^p := by rw [← hD]; ring
        have hw : f W-W^p = (p : A σ p)^(n+1)*(D-f G)-(W^p-F^p) := by
          have he : f W=f F - (p : A σ p)^(n+1)*f G := by
            simp only [W,map_sub,map_mul,map_pow,map_natCast]
          rw [he,hd']; ring
        rw [hw]
        exact hprem.sub hd
  · rintro ⟨F,hF,hlevel⟩
    have hR : ρ (l F)=g := hF
    have hu : IsUnit (l F) := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (hR ▸ hB)
    refine ⟨l F,hu,hR,?_⟩
    rw [hl]
    simpa only [map_sub,map_pow,map_natCast] using map_dvd l hlevel

#print axioms polynomial_descent

end ArithmeticJet.LocalizedModel
