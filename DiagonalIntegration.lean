
import CoordinateRational
import DiagonalDerivatives

namespace ArithmeticJet.Diagonal
open MvPolynomial

theorem coordinate_polynomial_scalar_zero {K : Type*} [CommRing K] [IsDomain K]
    {p : ℕ} (hp : 1 < p) (U : Polynomial K) (hU : U ≠ 0) (c : K)
    (h : Polynomial.C c * U^p + Polynomial.X^p *
       (Polynomial.X^(p-1)*(Polynomial.derivative U)^p -
          U^(p-1)*Polynomial.derivative U) = 0) : c = 0 := by
  let L := FractionRing (Polynomial K)
  let ι := algebraMap (Polynomial K) L
  have hι := IsFractionRing.injective (Polynomial K) L
  have hx : ι Polynomial.X ≠ 0 :=
    fun hz => Polynomial.X_ne_zero (hι (hz.trans (map_zero ι).symm))
  have hu : ι U ≠ 0 := fun hz => hU (hι (hz.trans (map_zero ι).symm))
  let x : L := ι Polynomial.X
  let u : L := ι U
  let v : L := ι (Polynomial.derivative U)
  let s : L := ι (Polynomial.C c)
  have hs : s*u^p + x^p*(x^(p-1)*v^p-u^(p-1)*v)=0 := by
    simpa only [map_add,map_sub,map_mul,map_pow,map_zero] using congrArg ι h
  have hxu : u^(p-1)*u = u^p := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1≤p)]
  have hz : s / x^p + x^(p-1)*(v/u)^p-v/u=0 := by
    have hmul : x^p * u^p * (s / x^p + x^(p-1)*(v/u)^p-v/u) = 0 := by
      calc
        (x^p * u^p) * (s / x^p + x^(p-1)*(v/u)^p-v/u) =
            s*u^p + x^p*(x^(p-1)*v^p-u^(p-1)*v) := by
              have h1 : x^p*(s/x^p) = s := mul_div_cancel₀ _ (pow_ne_zero _ hx)
              have h2 : u^p*(v/u)^p = v^p := by rw [← mul_pow,mul_div_cancel₀ _ hu]
              have h3 : u^p*(v/u) = u^(p-1)*v := by rw [← hxu,mul_assoc,mul_div_cancel₀ _ hu]
              calc
                _ = u^p*(x^p*(s/x^p)) +
                  (x^p*x^(p-1))*(u^p*(v/u)^p) - x^p*(u^p*(v/u)) := by ring
                _ = _ := by rw [h1,h2,h3]; ring
        _ = 0 := hs
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hu))
  have he := multiply_obstruction_by_coordinate (p:=p) (by omega) hx hz
  obtain ⟨V,W,hW,hVW⟩ := rational_log_derivative_regular (L := L) U 1 hU one_ne_zero
  have heq : x*(v/u) = ι V/ι W := by
    simpa [x,u,v] using hVW
  rw [heq] at he
  exact coordinate_obstruction_vanishes_domain hp V W c hW he

/-- The coordinate obstruction in the multivariate polynomial ring. -/
theorem mv_coordinate_scalar_zero {σ : Type*} {p : ℕ} [Fact p.Prime] [DecidableEq σ]
    (i : σ) (F : MvPolynomial σ (ZMod p)) (hF : F ≠ 0) (c : ZMod p)
    (h : C c * F^p + X i^p * (X i^(p-1)*(pderiv i F)^p -
      F^(p-1)*pderiv i F) = 0) : c = 0 := by
  have hp : p.Prime := Fact.out
  let s := splitCoordinate (R:=ZMod p) i
  have hn : s F ≠ 0 := by
    intro hz
    exact hF (s.injective (hz.trans (map_zero s).symm))
  have hh := congrArg s h
  simp only [s,map_add,map_sub,map_mul,map_pow,map_zero,splitCoordinate_C,
    splitCoordinate_X,splitCoordinate_pderiv] at hh
  exact C_injective {j : σ // j ≠ i} (ZMod p)
    (coordinate_polynomial_scalar_zero hp.one_lt _ hn (C c) hh |>.trans (map_zero C).symm)

/-- A p-Frobenius fixed logarithmic Euler quotient is a prime-field scalar. -/
theorem euler_fixed_ratio {σ : Type*} {p : ℕ} [Fact p.Prime]
    (F G : MvPolynomial σ (ZMod p)) (hF : F ≠ 0)
    (h : G^p = F^(p-1)*G) : ∃ c : ZMod p, G = C c * F := by
  let L := FractionRing (MvPolynomial σ (ZMod p))
  let ι := algebraMap (MvPolynomial σ (ZMod p)) L
  have hι := IsFractionRing.injective (MvPolynomial σ (ZMod p)) L
  have hu : ι F ≠ 0 := fun hz => hF (hι (hz.trans (map_zero ι).symm))
  let ψ : ZMod p →+* L := ι.comp C
  letI : CharP L p := 
    (CharP.charP_iff_prime_eq_zero (R:=L) (Fact.out : p.Prime)).2
      (by rw [←map_natCast ψ p,ZMod.natCast_self,map_zero])
  let z : L := ι G / ι F
  have hm := congrArg ι h
  simp only [map_pow,map_mul] at hm
  have hpow : ι F^p = ι F^(p-1)*ι F := by
    rw [←pow_succ,Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  have hz : z^p = z := by
    dsimp [z]
    rw [div_pow,hm,hpow,mul_div_mul_left _ _ (pow_ne_zero _ hu)]
  have hb : z ∈ (⊥ : Subfield L) := (Subfield.mem_bot_iff_pow_eq_self L p).2 hz
  obtain ⟨n,hn⟩ := (mem_bot_iff_intCast p L).1 hb
  have hc : ι (C (n : ZMod p)) = ι G / ι F := by
    rw [map_intCast,map_intCast]
    exact hn
  have he := (eq_div_iff hu).mp hc
  exact ⟨(n : ZMod p),hι (by rw [map_mul]; exact he.symm)⟩


/-- The derivative equations of the normalized diagonal obstruction force
all new scalar obstructions to vanish and integrate the residual factor. -/
theorem integrate_diagonal_obstruction {σ : Type*} {p : ℕ} [Fact p.Prime]
    (F D : MvPolynomial σ (ZMod p)) (hF : F ≠ 0) (c : σ → ZMod p)
    (hd : ∀ i, pderiv i D =
      X i^(p-1)*(pderiv i F)^p - F^(p-1)*pderiv i F)
    (h : ∀ i, C (c i) * F^p + X i^p * pderiv i D = 0) :
    (∀ i, c i = 0) ∧
      ∃ r : σ →₀ ℕ, ∃ H : MvPolynomial σ (ZMod p),
        (∀ i, r i < p) ∧ F = monomial r 1 * H^p := by
  classical
  have hz (i : σ) : c i = 0 := by
    apply mv_coordinate_scalar_zero i F hF (c i)
    rw [← hd i]
    exact h i
  refine ⟨hz,?_⟩
  have hc (i : σ) : ∃ a : ZMod p, X i * pderiv i F = C a * F := by
    apply euler_fixed_ratio F (X i * pderiv i F) hF
    have hp : p.Prime := Fact.out
    have hi := h i
    rw [hz i,map_zero,zero_mul,zero_add,hd i] at hi
    have hi' := (mul_eq_zero.mp hi).resolve_left (pow_ne_zero _ (X_ne_zero i))
    have he := sub_eq_zero.mp hi'
    rw [mul_pow, show (X i : MvPolynomial σ (ZMod p))^p =
      X i * X i^(p-1) by rw [←pow_succ',Nat.sub_add_cancel hp.pos],mul_assoc,he]
    ring
  choose a ha using hc
  exact euler_eigen_normal_form F a ha

#print axioms integrate_diagonal_obstruction
#print axioms mv_coordinate_scalar_zero
#print axioms euler_fixed_ratio

end ArithmeticJet.Diagonal

