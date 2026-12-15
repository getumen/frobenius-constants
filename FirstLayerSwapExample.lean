import FullTowerBounds
import FirstLayerPaper
import DeterminantReconstruction
import CoordinateRational
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.FieldDivision

namespace ArithmeticJet.FirstLayer
open MvPolynomial ArithmeticJet.Diagonal

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private abbrev P := MvPolynomial (Fin 2) (ZMod 2)
private noncomputable abbrev xx : P := X 0
private noncomputable abbrev yy : P := X 1

theorem swapDet_irreducible : Irreducible (xx * yy + 1 : P) := by
  let E := splitCoordinate (R := ZMod 2) (0 : Fin 2)
  let J := MvPolynomial {j : Fin 2 // j ≠ 0} (ZMod 2)
  let A : J := X ⟨1,by decide⟩
  have ha : A ≠ 0 := X_ne_zero _
  have he : E (xx*yy+1) = Polynomial.C A * Polynomial.X + 1 := by
    simp only [E,map_add,map_mul,map_one,splitCoordinate_X,
      splitCoordinate_X_other (R:=ZMod 2) (0 : Fin 2) 1 (by decide)]
    ring
  apply (MulEquiv.irreducible_iff E.toMulEquiv).mp
  change Irreducible (E (xx*yy+1))
  rw [he]
  let F : Polynomial J := Polynomial.C A * Polynomial.X + 1
  change Irreducible F
  have hprim : F.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro c h
    obtain ⟨G,hG⟩ := h
    have hc := congrArg (Polynomial.eval 0) hG
    simp [F, Polynomial.eval_mul] at hc
    exact isUnit_of_mul_eq_one c (G.eval 0) hc.symm
  let ι := algebraMap J (FractionRing J)
  apply Polynomial.IsPrimitive.irreducible_of_irreducible_map_of_injective
    (IsFractionRing.injective J (FractionRing J)) hprim
  apply Polynomial.irreducible_of_degree_eq_one
  rw [Polynomial.degree_map_eq_of_injective (IsFractionRing.injective J (FractionRing J))]
  change (Polynomial.C A * Polynomial.X + 1).degree = 1
  rw [Polynomial.degree_add_eq_left_of_degree_lt]
  · simp [Polynomial.degree_mul, Polynomial.degree_C ha]
  · simp [Polynomial.degree_mul, Polynomial.degree_C ha]

theorem swapDet_cleared_dlog_not_fixed :
    yy * (xx*yy+1) ≠ xx*yy^2+xx^2 := by
  intro he
  have hv := congrArg (MvPolynomial.eval (R := ZMod 2) (fun i : Fin 2 => if i=0 then 0 else 1)) he
  have hn : (1 : ZMod 2) ≠ 0 := one_ne_zero
  apply hn
  simpa [MvPolynomial.eval_mul, MvPolynomial.eval_add, MvPolynomial.eval_pow] using hv

private noncomputable def swapB (i : Fin 2) : P := if i=0 then yy else xx

theorem swapDet_actual :
    (Matrix.of (obstructionMatrix swapB)).det = xx*yy+1 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  have h00 : obstructionMatrix swapB 0 0 = xx := by
    simp [obstructionMatrix,swapB]
  have h11 : obstructionMatrix swapB 1 1 = yy := by
    simp [obstructionMatrix,swapB]
  have h01 : obstructionMatrix swapB 0 1 = 1 := by simp [obstructionMatrix,swapB]
  have h10 : obstructionMatrix swapB 1 0 = 1 := by simp [obstructionMatrix,swapB]
  rw [h00,h11,h01,h10,mul_one]
  have h : (-1 : P) = 1 := by
    simpa only [map_neg,map_one] using congrArg (C (σ:=Fin 2)) (show (-1 : ZMod 2) = 1 by decide)
  rw [sub_eq_add_neg,h]

/-- Its logarithmic derivative is not fixed by the divided-Frobenius matrix. -/
theorem swapDet_dlog_not_fixed :
    let ι := algebraMap P (FractionRing P)
    let f := ι (xx*yy+1)
    let u (i : Fin 2) := fractionPDeriv (p:=2) i f / f
    ¬ (∀ j, ∑ i, ι (obstructionMatrix swapB j i) * (u i)^2 = u j) := by
  dsimp only
  intro h
  let ι := algebraMap P (FractionRing P)
  let f := ι (xx*yy+1)
  have hf : f ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective P (FractionRing P))).2
    swapDet_irreducible.ne_zero
  have hx : obstructionMatrix swapB 0 0 = xx := by simp [obstructionMatrix,swapB]
  have hy : obstructionMatrix swapB 0 1 = 1 := by simp [obstructionMatrix,swapB]
  have hd0 : pderiv (0 : Fin 2) (xx*yy+1 : P) = yy := by simp
  have hd1 : pderiv (1 : Fin 2) (xx*yy+1 : P) = xx := by simp
  have h0 := h 0
  rw [Fin.sum_univ_two, hx,hy,map_one,one_mul] at h0
  simp only [fractionPDeriv_algebraMap,hd0,hd1] at h0
  change ι xx * (ι yy/f)^2 + (ι xx/f)^2 = ι yy/f at h0
  simp only [div_pow, ← mul_div_assoc, ← add_div] at h0
  have h1 := (div_eq_div_iff (pow_ne_zero 2 hf) hf).1 h0
  have h2 : ι xx * (ι yy)^2 + (ι xx)^2 = ι yy*f := by
    apply mul_right_cancel₀ hf
    calc
      (ι xx * (ι yy)^2 + (ι xx)^2)*f = ι yy * f^2 := h1
      _ = (ι yy*f)*f := by ring
  apply swapDet_cleared_dlog_not_fixed
  apply IsFractionRing.injective P (FractionRing P)
  simp only [map_mul,map_add,map_pow]
  simpa only [f,map_mul,map_add] using h2.symm

open ArithmeticJet.Determinant ArithmeticJet.LocalizedModel UniqueFactorizationMonoid

private noncomputable def swapPadic (i : Fin 2) : A (Fin 2) 2 := if i=0 then X 1 else X 0

theorem swap_first_layer_only_squares [NormalizationMonoid P]
    (g : K (Fin 2) 2) (hg : g ≠ 0)
    (hs : SolvesAt (Fin 2) 2
      (localizedLift (Fin 2) 2 (polynomialLift 2 swapPadic) (general_lift_frobenius swapPadic)) 2 g) :
    ∃ z : FractionRing P, residueFieldEquiv (Fin 2) 2 g = z^2 := by
  classical
  let Z : P := xx*yy+1
  have hf (i : Fin 2) : map (PadicInt.toZMod (p:=2)) (swapPadic i) = swapB i := by
    fin_cases i <;> simp [swapPadic,swapB]
  have hn : normalize Z = Z := by
    obtain ⟨r,hr,he⟩ := isUnit_iff_eq_C_of_isReduced.1 (normUnit Z).isUnit
    have hr1 : r = 1 := by fin_cases r <;> simp_all
    rw [normalize_apply,he,hr1,C_1,mul_one]
  have hdet : (show Matrix (Fin 2) (Fin 2) P from obstructionMatrix swapB).det = Z :=
    swapDet_actual
  have hfac : (normalizedFactors (show Matrix (Fin 2) (Fin 2) P from
      obstructionMatrix swapB).det).toFinset = {Z} := by
    rw [hdet, normalizedFactors_irreducible (show Irreducible Z from swapDet_irreducible), hn]
    simp
  obtain ⟨a,z,hz,ha⟩ := (paper_first_layer_determinant_reconstruction swapPadic g hg).1 hs
  simp_rw [hf] at hz ha
  change residueFieldEquiv (Fin 2) 2 g = determinantRepresentative swapB a * z^2 at hz
  change ∀ j, determinantCombination swapB a j =
    ∑ i, algebraMap P (FractionRing P) (obstructionMatrix swapB j i) *
      (determinantCombination swapB a i)^2 at ha
  have ha0 : a Z = 0 := by
    by_contra hne
    have ha1 : a Z = 1 := by
      generalize a Z = r at *
      fin_cases r <;> simp_all
    have hb (i : Fin 2) : determinantCombination swapB a i =
        dlog i (algebraMap P (FractionRing P) Z) := by
      unfold determinantCombination
      rw [hfac,Finset.sum_singleton,ha1,map_one,one_mul]
    apply swapDet_dlog_not_fixed
    intro j
    simpa only [hb,dlog,Z] using (ha j).symm
  unfold determinantRepresentative at hz
  rw [hfac,Finset.prod_singleton,ha0,ZMod.val_zero,pow_zero,one_mul] at hz
  exact ⟨z,hz⟩

#print axioms swap_first_layer_only_squares
#print axioms swapDet_dlog_not_fixed
#print axioms swapDet_actual
#print axioms swapDet_irreducible
#print axioms swapDet_cleared_dlog_not_fixed

open ArithmeticJet.GroupTower

set_option maxHeartbeats 2000000 in
/-- The manuscript's swapped correction example has trivial quotient at every precision. -/
theorem swap_tower_trivial [NormalizationMonoid P] (n : ℕ) :
    Nat.card (Q (G := (K (Fin 2) 2)ˣ) 2 (firstLayerSubgroup swapPadic) n) = 1 := by
  let S := firstLayerSubgroup swapPadic
  have hv (j : ℕ) : Nat.card (V 2 S (j+1)) = 1 := by
    have ho (x : V 2 S (j+1)) : x = 1 := by
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
      have hm : g.val ∈ S 1 := solSubgroup_antitone swapPadic (by omega) g.property
      have hsol := (solvesSubgroup_iff (Fin 2) 2 _ 1 g.val).1 hm
      obtain ⟨z,hz⟩ := swap_first_layer_only_squares (g.val : K (Fin 2) 2) g.val.ne_zero hsol
      let e := residueFieldEquiv (Fin 2) 2
      have hn : z ≠ 0 := by
        intro hz0
        have hnc := (map_ne_zero_iff e e.injective).2 g.val.ne_zero
        apply hnc
        rw [hz,hz0,zero_pow (by decide : (2 : ℕ) ≠ 0)]
      let u : (K (Fin 2) 2)ˣ :=
        Units.mk0 (e.symm z) ((map_ne_zero_iff e.symm e.symm.injective).2 hn)
      have hr : u^2 = g.val := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val]
        have hu : (u : K (Fin 2) 2) = e.symm z := rfl
        rw [hu]
        apply e.injective
        rw [map_pow, RingEquiv.apply_symm_apply]
        exact hz.symm
      exact (QuotientGroup.eq_one_iff g).2 ⟨u,hr⟩
    letI : Subsingleton (V 2 S (j+1)) := ⟨fun x y => (ho x).trans (ho y).symm⟩
    letI : Unique (V 2 S (j+1)) := uniqueOfSubsingleton 1
    exact Nat.card_unique
  induction n with
  | zero => exact Q_zero_card 2 S
  | succ n ih =>
    change Nat.card (Q 2 S (n+1)) = 1
    rw [paper_cardinal_succ (Fin 2) 2 _ (localizedLift_residue (Fin 2) 2 _ _) n]
    change Nat.card (V 2 S (n+1)) * Nat.card (Q 2 S n) = 1
    rw [hv,ih,one_mul]

/-- The concrete example, with factor normalization chosen from unique factorization. -/
theorem paper_swap_tower_trivial (n : ℕ) :
    Nat.card (Q (G := (K (Fin 2) 2)ˣ) 2 (firstLayerSubgroup swapPadic) n) = 1 := by
  letI : NormalizationMonoid P := UniqueFactorizationMonoid.normalizationMonoid
  exact swap_tower_trivial n

#print axioms paper_swap_tower_trivial

end ArithmeticJet.FirstLayer
