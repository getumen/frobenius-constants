import FirstLayerRational
import FirstLayerRank
import FirstLayerPaper
import Mathlib.RingTheory.Finiteness.Cardinality

namespace ArithmeticJet.FirstLayer
open ArithmeticJet.GroupTower

abbrev moduleOfPrimeTorsion {p : ℕ} [NeZero p] {A : Type*} [AddCommGroup A] (h : ∀ x : A, p • x = 0) :
    Module (ZMod p) A := by
  have h_mod (c : ℕ) (x : A) : (c % p) • x = c • x := by
    suffices (c % p + c / p * p) • x = c • x by rwa [add_nsmul, mul_nsmul, h, add_zero] at this
    rw [Nat.mod_add_div']
  have := NeZero.ne p
  match p with
  | n + 1 => exact {
    smul := fun (c : Fin _) x ↦ c.val • x
    smul_zero := fun _ ↦ nsmul_zero _
    zero_smul := fun _ ↦ zero_nsmul _
    smul_add := fun _ _ _ ↦ nsmul_add _ _ _
    one_smul := fun _ ↦ (h_mod _ _).trans <| one_nsmul _
    add_smul := fun _ _ _ ↦ (h_mod _ _).trans <| add_nsmul _ _ _
    mul_smul := fun _ _ _ ↦ (h_mod _ _).trans <| mul_nsmul' _ _ _ }

variable {σ : Type*} {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]
variable [Algebra (MvPolynomial σ (ZMod p)) L] [IsFractionRing (MvPolynomial σ (ZMod p)) L]

noncomputable def logDerivative (x : Lˣ) (i : σ) : L :=
  fractionPDeriv (p := p) i (x : L) / (x : L)

noncomputable def dlogHom : Lˣ →* Multiplicative (σ → L) where
  toFun x := Multiplicative.ofAdd (logDerivative (p := p) x)
  map_one' := by
    apply congrArg Multiplicative.ofAdd
    funext i
    change fractionPDeriv (p := p) i (1 : L) / 1 = 0
    rw [show (1 : L) = algebraMap (MvPolynomial σ (ZMod p)) L 1 by simp,
      fractionPDeriv_algebraMap, MvPolynomial.pderiv_one, map_zero, zero_div]
  map_mul' x y := by
    change Multiplicative.ofAdd (logDerivative (p := p) (x*y)) =
      Multiplicative.ofAdd (logDerivative (p := p) x + logDerivative (p := p) y)
    apply congrArg Multiplicative.ofAdd
    funext i
    simp only [logDerivative, Pi.add_apply, Units.val_mul, fractionPDeriv_mul]
    rw [add_div,mul_div_mul_right _ _ y.ne_zero]
    exact congrArg (_ + ·) (mul_div_mul_left _ _ x.ne_zero)

theorem dlogHom_eq_one_iff (x : Lˣ) :
    dlogHom (σ := σ) (p := p) x = 1 ↔ ∃ y : Lˣ, y^p = x := by
  constructor
  · intro h
    have h0 : ∀ i : σ, fractionPDeriv (p := p) i (x : L) = 0 := by
      intro i
      have hh := congrArg (fun z : Multiplicative (σ → L) => Multiplicative.toAdd z i) h
      change fractionPDeriv (p := p) i (x : L) / (x : L) = 0 at hh
      exact (div_eq_zero_iff.mp hh).resolve_right x.ne_zero
    obtain ⟨y, hy⟩ := (fractionPDeriv_kernel (σ := σ) (p := p) (x : L)).mp h0
    have hyn : y ≠ 0 := fun h => x.ne_zero (by rw [← hy, h, zero_pow (Fact.out : p.Prime).ne_zero])
    exact ⟨Units.mk0 y hyn, Units.ext hy⟩
  · rintro ⟨y,rfl⟩
    apply congrArg Multiplicative.ofAdd
    funext i
    have h0 := (fractionPDeriv_kernel (σ := σ) (p := p) ((y^p : Lˣ) : L)).mpr
      ⟨y, by simp⟩ i
    change fractionPDeriv (p := p) i ((y^p : Lˣ) : L) / ((y^p : Lˣ) : L) = 0
    rw [h0,zero_div]

variable {G : Type*} [CommGroup G]
variable (S : ℕ → Subgroup G)

omit [Fact p.Prime] in
theorem firstQuotient_torsion (n : ℕ) (x : V p S n) : x^p = 1 := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  change (QuotientGroup.mk' _ g)^p = 1
  rw [← map_pow (QuotientGroup.mk' _)]
  exact (QuotientGroup.eq_one_iff (g^p)).mpr ⟨g.val, by simp⟩


abbrev firstQuotient_module (n : ℕ) : Module (ZMod p) (Additive (V p S n)) :=
  moduleOfPrimeTorsion (fun x => firstQuotient_torsion S n x)

variable (e : G →* Lˣ) (he : Function.Bijective e)

noncomputable def quotientDlog (n : ℕ) : V p S n →* Multiplicative (σ → L) :=
  QuotientGroup.lift _ ((dlogHom (σ := σ) (p := p)).comp (e.comp (S n).subtype)) (by
    intro x hx
    obtain ⟨y,hy⟩ := hx
    apply (dlogHom_eq_one_iff (σ := σ) (p := p) _).mpr
    exact ⟨e y, by rw [← map_pow]; exact congrArg e (by simpa using hy)⟩)

include he in
theorem quotientDlog_injective (n : ℕ) : Function.Injective (quotientDlog (σ := σ) (p := p) S e n) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  change dlogHom (p := p) (e g.val) = 1 at hx
  obtain ⟨z,hz⟩ := (dlogHom_eq_one_iff (σ := σ) (p := p) _).mp hx
  obtain ⟨y,rfl⟩ := he.2 z
  apply (QuotientGroup.eq_one_iff g).mpr
  exact ⟨y, by simpa only [pow_one, ← map_pow, he.1.eq_iff] using hz⟩


noncomputable def quotientDlogLinear [Algebra (ZMod p) L] (n : ℕ) :
    letI := firstQuotient_module (p := p) S n
    Additive (V p S n) →ₗ[ZMod p] (σ → L) := by
  letI := firstQuotient_module (p := p) S n
  let f : Additive (V p S n) →+ (σ → L) := MonoidHom.toAdditive (quotientDlog (p := p) S e n)
  refine { f with map_smul' := ?_ }
  intro c x
  change f (c • x) = c • f x
  rw [← ZMod.intCast_zmod_cast c]
  exact map_intCast_smul f _ _ (ZMod.cast c) x

@[simp] theorem quotientDlogLinear_mk [Algebra (ZMod p) L] (n : ℕ) (x : S n) :
    quotientDlogLinear (σ := σ) (p := p) S e n (Additive.ofMul (QuotientGroup.mk x)) =
      logDerivative (p := p) (e x.val) := rfl

include he in
theorem quotientDlog_rank [Algebra (ZMod p) L] [CharP L p] [Fintype σ] (n : ℕ)
    (A : Matrix σ σ L)
    (hA : ∀ x : S n, matrixFrobenius (p := p) A (logDerivative (p := p) (e x.val)) =
      logDerivative (p := p) (e x.val)) :
    letI := firstQuotient_module (p := p) S n
    Module.Finite (ZMod p) (Additive (V p S n)) ∧
      Module.finrank (ZMod p) (Additive (V p S n)) ≤ Fintype.card σ := by
  letI := firstQuotient_module (p := p) S n
  rw [← Module.finrank_pi L]
  apply fixed_space_finite_and_finrank_le (matrixFrobenius (p := p) A)
    (quotientDlogLinear (p := p) S e n)
  · exact quotientDlog_injective (σ := σ) (p := p) S e he n
  · intro x
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
    obtain rfl : Additive.ofMul (QuotientGroup.mk y : V p S n) = x := hy
    rw [quotientDlogLinear_mk]
    exact hA y


open ArithmeticJet.LocalizedModel MvPolynomial

noncomputable abbrev firstLayerSubgroup [Fintype σ] [DecidableEq σ] (B : σ → A σ p) :=
  SolvesSubgroup σ p (localizedLift σ p (polynomialLift p B) (general_lift_frobenius B))

theorem paper_first_layer_dimension [Fintype σ] [DecidableEq σ] (B : σ → A σ p) :
    letI := firstQuotient_module (p := p) (firstLayerSubgroup B) 1
    Module.Finite (ZMod p) (Additive (V p (firstLayerSubgroup B) 1)) ∧
      Module.finrank (ZMod p) (Additive (V p (firstLayerSubgroup B) 1)) ≤ Fintype.card σ := by
  let P := ResiduePolys σ p
  let eqv := residueFieldEquiv σ p
  let e := Units.mapEquiv eqv.toMulEquiv
  let C := fun i => MvPolynomial.map (PadicInt.toZMod (p := p)) (B i)
  let T : Matrix σ σ (FractionRing P) := fun j i => algebraMap P (FractionRing P) (obstructionMatrix C j i)
  apply quotientDlog_rank (firstLayerSubgroup B) e.toMonoidHom e.bijective 1 T
  intro x
  have hf := (solvesSubgroup_iff σ p _ 1 x.val).mp x.property
  have h := (rational_first_layer_iff B (x.val : K σ p) x.val.ne_zero).mp hf
  funext j
  exact h j

theorem paper_first_layer_finite_card [Fintype σ] [DecidableEq σ] (B : σ → A σ p) :
    Finite (V p (firstLayerSubgroup B) 1) ∧
      Nat.card (V p (firstLayerSubgroup B) 1) ≤ p ^ Fintype.card σ := by
  classical
  letI := firstQuotient_module (p := p) (firstLayerSubgroup B) 1
  have h := paper_first_layer_dimension B
  letI : Module.Finite (ZMod p) (Additive (V p (firstLayerSubgroup B) 1)) := h.1
  have hf : Finite (Additive (V p (firstLayerSubgroup B) 1)) :=
    @Module.finite_of_finite (ZMod p) _ _ _ (firstQuotient_module (p := p) (firstLayerSubgroup B) 1) _ h.1
  letI : Finite (V p (firstLayerSubgroup B) 1) := hf
  letI := Fintype.ofFinite (Additive (V p (firstLayerSubgroup B) 1))
  refine ⟨inferInstance, ?_⟩
  change Nat.card (Additive (V p (firstLayerSubgroup B) 1)) ≤ _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos h.2

#print axioms paper_first_layer_dimension
#print axioms paper_first_layer_finite_card
end ArithmeticJet.FirstLayer
