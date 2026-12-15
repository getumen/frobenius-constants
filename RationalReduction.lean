import LocalizedModel
import Mathlib.Tactic.FieldSimp

namespace ArithmeticJet.LocalizedModel
open MvPolynomial

variable {σ : Type*} {p : ℕ} [Fact p.Prime]

/-- The rational residue field identification maps a polynomial to its coefficient reduction. -/
theorem residueFieldEquiv_baseReduction (a : A σ p) :
    residueFieldEquiv σ p (baseReduction σ p a) =
      algebraMap (MvPolynomial σ (ZMod p)) (FractionRing (MvPolynomial σ (ZMod p)))
        (MvPolynomial.map PadicInt.toZMod a) := by
  change residueFieldEquiv σ p (algebraMap (A σ p) (primeIdeal σ p).ResidueField a) = _
  rw [← algebraMap_mk (I := primeIdeal σ p) a]
  unfold residueFieldEquiv
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp [residuePolynomials, RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- A rational residue times any positive power of a suitable denominator is polynomial. -/
theorem clear_denominator (g : K σ p) (h : g ≠ 0) (q : ℕ) (hq : 0 < q) :
    ∃ a b : A σ p, baseReduction σ p a ≠ 0 ∧ baseReduction σ p b ≠ 0 ∧
      g * baseReduction σ p b ^ q = baseReduction σ p a := by
  let B := MvPolynomial σ (ZMod p)
  let f : A σ p →+* B := MvPolynomial.map PadicInt.toZMod
  have hf : Function.Surjective f :=
    MvPolynomial.map_surjective _ (ZMod.ringHom_surjective PadicInt.toZMod)
  let e := residueFieldEquiv σ p
  obtain ⟨a₀, b₀, hb₀, hdiv⟩ := IsFractionRing.div_surjective (A := B) (e g)
  obtain ⟨a, ha⟩ := hf (a₀ * b₀ ^ (q-1))
  obtain ⟨b, hb⟩ := hf b₀
  have hB : algebraMap B (FractionRing B) b₀ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).2 (mem_nonZeroDivisors_iff_ne_zero.mp hb₀)
  have hbne : baseReduction σ p b ≠ 0 := by
    intro hz
    have he := residueFieldEquiv_baseReduction (p := p) b
    change e (baseReduction σ p b) = algebraMap B (FractionRing B) (f b) at he
    rw [hz, map_zero, hb] at he
    exact hB he.symm
  have hmul : g * baseReduction σ p b ^ q = baseReduction σ p a := by
    apply e.injective
    simp only [map_mul, map_pow]
    change residueFieldEquiv σ p g * residueFieldEquiv σ p (baseReduction σ p b) ^ q =
      residueFieldEquiv σ p (baseReduction σ p a)
    rw [residueFieldEquiv_baseReduction, residueFieldEquiv_baseReduction]
    change e g * algebraMap B (FractionRing B) (f b) ^ q =
      algebraMap B (FractionRing B) (f a)
    rw [ha, hb, map_mul, map_pow, ← hdiv,
      show q = (q - 1) + 1 by omega, Nat.add_sub_cancel, pow_succ]
    field_simp [hB]
    exact mul_div_cancel_right₀ _ hB
  exact ⟨a, b, hmul ▸ mul_ne_zero h (pow_ne_zero _ hbne), hbne, hmul⟩

#print axioms clear_denominator

end ArithmeticJet.LocalizedModel
