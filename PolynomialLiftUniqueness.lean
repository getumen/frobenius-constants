import PaperDescent

namespace ArithmeticJet.LocalizedModel
open ArithmeticJet.Reflection

variable {σ : Type*} {p : ℕ} [Fact p.Prime]

theorem polynomial_precision_reflects (n : ℕ) (a : A σ p) :
    (p : R σ p)^n ∣ algebraMap (A σ p) (R σ p) a ↔ (p : A σ p)^n ∣ a := by
  let l : A σ p →+* R σ p := algebraMap _ _
  change (p : R σ p)^n ∣ l a ↔ _
  constructor
  · induction n generalizing a with
    | zero => simp
    | succ n ih =>
      intro ha
      have h₀ : (p : R σ p) ∣ l a := by
        rw [pow_succ] at ha
        exact (dvd_mul_left _ _).trans ha
      have hz : baseReduction σ p a = 0 := (reduction_eq_zero σ p _).mpr h₀
      obtain ⟨b,hb⟩ := (baseReduction_dvd σ p _).mp hz
      have hh : (p : R σ p) * (p : R σ p)^n ∣ (p : R σ p) * l b := by
        rw [hb,map_mul,map_natCast] at ha
        simpa only [pow_succ,mul_comm (p : R σ p) ((p : R σ p)^n)] using ha
      have h₂ : (p : R σ p)^n ∣ l b := (mul_dvd_mul_iff_left (prime_ne_zero σ p)).mp hh
      have hb₂ := ih b h₂
      rw [hb,pow_succ',mul_dvd_mul_iff_left]
      · exact hb₂
      · intro hp
        apply prime_ne_zero σ p
        rw [← map_natCast l p,hp,map_zero]
  · intro h
    simpa only [map_pow,map_natCast] using (map_dvd l h)

/-- Solutions having the same polynomial reduction agree modulo p^k in
the polynomial ring, not merely after localization. -/
theorem polynomial_lift_unique (n : ℕ) (f : A σ p →+* A σ p)
    (hf : ∀ x, baseReduction σ p (f x) = baseReduction σ p x ^ p)
    (A₁ A₂ : A σ p)
    (h₁ : (p : A σ p)^(n+1) ∣ f A₁ - A₁^p)
    (h₂ : (p : A σ p)^(n+1) ∣ f A₂ - A₂^p)
    (hr : baseReduction σ p A₁ = baseReduction σ p A₂) :
    (p : A σ p)^(n+1) ∣ A₁ - A₂ := by
  let l : A σ p →+* R σ p := algebraMap _ _
  let Φ := localizedLift σ p f hf
  have hl (a : A σ p) : Φ (l a) = l (f a) :=
    Localization.localRingHom_to_map _ _ _ _ _
  have hlocal (a : A σ p) (ha : (p : A σ p)^(n+1) ∣ f a - a^p) :
      (p : R σ p)^(n+1) ∣ Φ (l a)-(l a)^p := by
    rw [hl]
    simpa only [map_pow,map_natCast,map_sub] using map_dvd l ha
  apply (polynomial_precision_reflects (n+1) _).mp
  rw [map_sub]
  exact uniqueness (Fact.out : p.Prime) (prime_ne_zero σ p)
    (reduction σ p) Φ (reduction_eq_zero σ p) (localizedLift_residue σ p f hf)
    n (hlocal A₁ h₁) (hlocal A₂ h₂) hr

#print axioms polynomial_precision_reflects
#print axioms polynomial_lift_unique

end ArithmeticJet.LocalizedModel
