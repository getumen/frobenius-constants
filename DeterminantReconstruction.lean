import DeterminantSpan

namespace ArithmeticJet.Determinant
open MvPolynomial ArithmeticJet.FirstLayer ArithmeticJet.LocalizedModel UniqueFactorizationMonoid
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime]
local notation "B" => MvPolynomial σ (ZMod p)
local notation "L" => FractionRing B
local notation "ι" => algebraMap B L

noncomputable def determinantRepresentative [NormalizationMonoid B]
    (H : σ → B) (a : B → ZMod p) : L := by
  classical
  exact ∏ P ∈ (normalizedFactors (show Matrix σ σ B from obstructionMatrix H).det).toFinset,
    (ι P)^(a P).val

theorem determinantRepresentative_ne_zero [NormalizationMonoid B]
    (H : σ → B) (a : B → ZMod p) : determinantRepresentative H a ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro P hP
  exact pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective B L)).2
    ((irreducible_of_normalized_factor P (Multiset.mem_toFinset.1 hP)).ne_zero))

theorem dlog_determinantRepresentative [NormalizationMonoid B]
    (H : σ → B) (a : B → ZMod p) (i : σ) :
    dlog i (determinantRepresentative H a) = determinantCombination H a i := by
  classical
  unfold determinantRepresentative determinantCombination
  rw [dlog_prod]
  · apply Finset.sum_congr rfl
    intro P hP
    have hp : ι P ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L)).2
      ((irreducible_of_normalized_factor P (Multiset.mem_toFinset.1 hP)).ne_zero)
    rw [dlog_pow i hp, ← map_natCast (algebraMap (ZMod p) L),ZMod.natCast_zmod_val]
  · intro P hP
    exact pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective B L)).2
      ((irreducible_of_normalized_factor P (Multiset.mem_toFinset.1 hP)).ne_zero))

omit [Fintype σ] [DecidableEq σ] in
theorem dlog_same_iff_pth_power_quotient {f h : L} (hf : f ≠ 0) (hh : h ≠ 0) :
    (∀ i, dlog i f = dlog i h) ↔ ∃ z : L, f = h*z^p := by
  constructor
  · intro he
    have hz (i : σ) : fractionPDeriv (p:=p) i (f/h) = 0 := by
      have h0 := dlog_div i hf hh
      rw [he i,sub_self] at h0
      exact (div_eq_zero_iff.mp h0).resolve_right (div_ne_zero hf hh)
    obtain ⟨z,hz⟩ := (fractionPDeriv_kernel (σ:=σ) (p:=p) _).1 hz
    exact ⟨z,by rw [hz,mul_comm,div_mul_cancel₀ _ hh]⟩
  · rintro ⟨z,rfl⟩ i
    have hzp : z^p ≠ 0 := fun hz => hf (by rw [hz,mul_zero])
    have hz : dlog i (z^p) = 0 := by
      rw [dlog,(fractionPDeriv_kernel (σ:=σ) (p:=p) _).2 ⟨z,rfl⟩ i,zero_div]
    rw [dlog_mul i hh hzp,hz,add_zero]

/-- Factor the nonzero determinant to obtain a finite family of candidate
exponents over the prime field. Solving the displayed fixed-vector equations
and lifting each coefficient to its canonical natural representative
recovers exactly the surviving residues modulo rational p-th powers. -/
theorem paper_first_layer_determinant_reconstruction [NormalizationMonoid B]
    (T : σ → A σ p) (g : ArithmeticJet.LocalizedModel.K σ p) (hg : g ≠ 0) :
    let H := fun i => MvPolynomial.map (PadicInt.toZMod (p:=p)) (T i)
    SolvesAt σ p (localizedLift σ p (polynomialLift p T) (general_lift_frobenius T)) 2 g ↔
      ∃ (a : B → ZMod p) (z : L),
        residueFieldEquiv σ p g = determinantRepresentative H a * z^p ∧
        ∀ j, determinantCombination H a j =
          ∑ l, ι (obstructionMatrix H j l) * (determinantCombination H a l)^p := by
  dsimp only
  let H := fun i => MvPolynomial.map (PadicInt.toZMod (p:=p)) (T i)
  let f := residueFieldEquiv σ p g
  have hf : f ≠ 0 := (map_ne_zero_iff _ (residueFieldEquiv σ p).injective).2 hg
  have ht := rational_first_layer_iff T g hg
  dsimp only at ht
  rw [ht]
  change (∀ j, ∑ l, ι (obstructionMatrix H j l) * (dlog l f)^p = dlog j f) ↔ _
  constructor
  · intro h
    obtain ⟨a,ha⟩ := dlog_in_determinant_span H f hf (fun j => (h j).symm)
    have hh := determinantRepresentative_ne_zero H a
    obtain ⟨z,hz⟩ := (dlog_same_iff_pth_power_quotient hf hh).1
      (fun i => (ha i).trans (dlog_determinantRepresentative H a i).symm)
    exact ⟨a,z,hz,fun j => by simpa only [ha] using (h j).symm⟩
  · rintro ⟨a,z,hz,ha⟩
    have hd := (dlog_same_iff_pth_power_quotient hf (determinantRepresentative_ne_zero H a)).2 ⟨z,hz⟩
    intro j
    simpa only [hd,dlog_determinantRepresentative] using (ha j).symm

#print axioms paper_first_layer_determinant_reconstruction
end ArithmeticJet.Determinant
