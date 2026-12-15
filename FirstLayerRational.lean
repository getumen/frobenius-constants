import FirstLayerCriterion
import Mathlib.Tactic.FieldSimp

namespace ArithmeticJet.FirstLayer
open MvPolynomial

variable {σ : Type*} {p : ℕ} [Fact p.Prime]
variable {L : Type*} [Field L]
local notation "P" => MvPolynomial σ (ZMod p)
variable [Algebra (MvPolynomial σ (ZMod p)) L] [IsFractionRing (MvPolynomial σ (ZMod p)) L]
local notation "ι" => algebraMap P L

theorem div_pow_surjective (x : L) : ∃ a b : P, ι b ≠ 0 ∧ ι a / (ι b)^p = x := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A := P) x
  have hb' : ι b ≠ 0 := by
    exact map_ne_zero_iff _ (IsFractionRing.injective P L) |>.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  refine ⟨a * b ^ (p-1),b,hb',?_⟩
  rw [map_mul,map_pow,show (ι b)^p = (ι b)^(p-1) * ι b by rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]]
  rw [mul_comm (ι b ^ (p-1))]
  exact mul_div_mul_right _ _ (pow_ne_zero (p-1) hb')

theorem fraction_derivative_well_defined (i : σ) {a b c d : P}
    (hb : ι b ≠ 0) (hd : ι d ≠ 0) (h : ι a / (ι b)^p = ι c / (ι d)^p) :
    ι (pderiv i a) / (ι b)^p = ι (pderiv i c) / (ι d)^p := by
  have h' := (div_eq_div_iff (pow_ne_zero p hb) (pow_ne_zero p hd)).mp h
  have hh : a * d^p = c * b^p := IsFractionRing.injective P L (by simpa only [map_mul,map_pow] using h')
  have hD := congrArg (pderiv i) hh
  simp only [pderiv_mul,pderiv_pow,CharP.cast_eq_zero,zero_mul,mul_zero,add_zero] at hD
  apply (div_eq_div_iff (pow_ne_zero p hb) (pow_ne_zero p hd)).mpr
  simpa only [map_mul,map_pow] using congrArg ι hD

noncomputable def fractionPDeriv (i : σ) (x : L) : L :=
  let h := div_pow_surjective (σ := σ) (p := p) x
  ι (pderiv i h.choose) / (ι h.choose_spec.choose)^p

theorem fractionPDeriv_div_pow (i : σ) (a b : P) (hb : ι b ≠ 0) :
    fractionPDeriv (p := p) i (ι a / (ι b)^p) = ι (pderiv i a) / (ι b)^p := by
  let h := div_pow_surjective (σ := σ) (p := p) (ι a / (ι b)^p)
  exact fraction_derivative_well_defined i h.choose_spec.choose_spec.1 hb h.choose_spec.choose_spec.2

theorem fractionPDeriv_algebraMap (i : σ) (a : P) :
    fractionPDeriv (p := p) i (ι a) = ι (pderiv i a) := by
  simpa only [map_one,one_pow,div_one] using fractionPDeriv_div_pow (L := L) i a 1 (by simp)

theorem fractionPDeriv_mul (i : σ) (x y : L) :
    fractionPDeriv (p := p) i (x*y) =
      fractionPDeriv (p := p) i x*y + x*fractionPDeriv (p := p) i y := by
  obtain ⟨a,b,hb,rfl⟩ := div_pow_surjective (σ := σ) (p := p) x
  obtain ⟨c,d,hd,rfl⟩ := div_pow_surjective (σ := σ) (p := p) y
  have hbd : ι (b*d) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hd
  have hmul : (ι a / (ι b)^p) * (ι c / (ι d)^p) = ι (a*c) / (ι (b*d))^p := by
    rw [map_mul,map_mul,mul_pow,div_mul_div_comm]
  rw [hmul,fractionPDeriv_div_pow i (a*c) (b*d) hbd,
    fractionPDeriv_div_pow i a b hb,fractionPDeriv_div_pow i c d hd,
    pderiv_mul,map_mul,mul_pow,map_add,map_mul,map_mul,
    div_mul_div_comm,div_mul_div_comm,add_div]

theorem fractionPDeriv_div (i : σ) (a b : P) (hb : ι b ≠ 0) :
    fractionPDeriv (p := p) i (ι a / ι b) =
      (ι (pderiv i a) * ι b - ι a * ι (pderiv i b)) / (ι b)^2 := by
  have h := fractionPDeriv_mul (p := p) i (ι a / ι b) (ι b)
  rw [div_mul_cancel₀ _ hb, fractionPDeriv_algebraMap (L := L), fractionPDeriv_algebraMap (L := L)] at h
  apply (eq_div_iff (pow_ne_zero 2 hb)).mpr
  rw [pow_two, ← mul_assoc, eq_sub_iff_add_eq.mpr h.symm, sub_mul,
    mul_right_comm (ι a / ι b), div_mul_cancel₀ _ hb]

theorem fractionPDeriv_kernel (x : L) :
    (∀ i : σ, fractionPDeriv (p := p) i x = 0) ↔ ∃ y : L, y^p = x := by
  constructor
  · intro hx
    obtain ⟨a,b,hb,rfl⟩ := div_pow_surjective (σ := σ) (p := p) x
    have h (i : σ) : pderiv i a = 0 := by
      apply IsFractionRing.injective P L
      have e := hx i
      rw [fractionPDeriv_div_pow i a b hb,div_eq_zero_iff] at e
      simpa only [map_zero] using e.resolve_right (pow_ne_zero p hb)
    obtain ⟨c,hc⟩ := (polynomial_derivatives_zero_iff a).mp h
    exact ⟨ι c / ι b, by rw [div_pow,← map_pow,hc]⟩
  · rintro ⟨y,rfl⟩ i
    obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A := P) y
    have hb' : ι b ≠ 0 := by
      exact map_ne_zero_iff _ (IsFractionRing.injective P L) |>.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb)
    rw [div_pow,← map_pow,fractionPDeriv_div_pow i (a^p) b hb',
      ArithmeticJet.Diagonal.pderiv_pow_zmod_zero,map_zero,zero_div]
end ArithmeticJet.FirstLayer
