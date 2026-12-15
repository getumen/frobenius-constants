import DeterminantSupport
import CoordinateRational
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

namespace ArithmeticJet.Determinant
open MvPolynomial
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime]
local notation "B" => MvPolynomial σ (ZMod p)
local notation "K" => FractionRing B

/-- Extract the full multiplicity of a prime from a nonzero element of a UFD. -/
theorem extract_prime_power {A : Type*} [CommRing A] [IsDomain A] [WfDvdMonoid A]
    (P F : A) (hP : Prime P) (hF : F ≠ 0) :
    ∃ G : A, F = P^(multiplicity P F)*G ∧ ¬ P ∣ G := by
  obtain ⟨G,hG⟩ := pow_multiplicity_dvd P F
  refine ⟨G,hG,?_⟩
  intro h
  obtain ⟨G',hG'⟩ := h
  have hd : P^(multiplicity P F+1) ∣ F := ⟨G',by nth_rw 1 [hG]; rw [hG',pow_succ]; ring⟩
  have hf := FiniteMultiplicity.of_prime_left hP hF
  exact (hf.not_pow_dvd_of_multiplicity_lt (by omega)) hd

/-- Logarithmic derivative of a quotient of nonzero polynomials. -/
noncomputable def fracLog (F G : B) (j : σ) : K :=
  let ι := algebraMap B K
  ι (pderiv j F * G - F * pderiv j G) / ι (F*G)

/-- Isolate the simple pole at a specified prime from the logarithmic derivative. -/
theorem fracLog_prime_factor (P A C' : B) (a b : ℕ)
    (hP : P ≠ 0) (j : σ) :
    let ι := algebraMap B K
    let W := ((a : B)-(b : B)) * pderiv j P * A * C' +
      P * (pderiv j A * C' - A * pderiv j C')
    fracLog (P^a*A) (P^b*C') j = ι W / ι (P*(A*C')) := by
  dsimp [fracLog]
  let ι := algebraMap B K
  have hn : ι P ≠ 0 := fun hz => hP (IsFractionRing.injective B K (hz.trans (map_zero _).symm))
  have aux (r : ℕ) : P * pderiv j (P^r) = (r : B) * P^r * pderiv j P := by
    cases r with
    | zero => simp
    | succ r => rw [pderiv_pow]; simp only [Nat.add_sub_cancel,pow_succ,Nat.cast_add,Nat.cast_one]; ring
  have hnum : P * (pderiv j (P^a*A)*(P^b*C') - P^a*A*pderiv j (P^b*C')) =
      P^(a+b) * (((a : B)-(b : B))*pderiv j P*A*C' +
        P*(pderiv j A*C' - A*pderiv j C')) := by
    rw [pderiv_mul,pderiv_mul,pow_add]
    calc
      _ = ((P*pderiv j (P^a))*A+P*P^a*pderiv j A)*(P^b*C') -
          P^a*A*((P*pderiv j (P^b))*C'+P*P^b*pderiv j C') := by ring
      _ = _ := by rw [aux,aux]; ring
  rw [← mul_div_mul_left _ _ hn, ← map_mul, ← map_mul, hnum]
  have hden : P * (P^a*A*(P^b*C')) = P^(a+b)*(P*(A*C')) := by rw [pow_add]; ring
  rw [hden,map_mul,map_mul,map_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hn)

theorem determinant_support_multiplicity
    (M : Matrix σ σ B) (P F G : B) (hP : Prime P) (hF : F ≠ 0) (hG : G ≠ 0)
    (hc : ((multiplicity P F : B) - (multiplicity P G : B)) ≠ 0)
    (i : σ) (hi : ¬ P ∣ pderiv i P)
    (h : let ι := algebraMap B K
      ∀ j, fracLog F G j = ∑ l, ι (M j l) * (fracLog F G l)^p) : P ∣ M.det := by
  obtain ⟨U,hU,hnU⟩ := extract_prime_power P F hP hF
  obtain ⟨V,hV,hnV⟩ := extract_prime_power P G hP hG
  let c : B := (multiplicity P F : B) - (multiplicity P G : B)
  let W (j : σ) : B := c * pderiv j P * U * V + P*(pderiv j U*V - U*pderiv j V)
  have hcl (j : σ) : fracLog F G j = algebraMap B K (W j) / algebraMap B K (P*(U*V)) := by
    nth_rw 1 [hU]
    nth_rw 1 [hV]
    exact fracLog_prime_factor P U V _ _ hP.ne_zero j
  have hnW : ¬ P ∣ W i := by
    intro hd
    have h' : P ∣ c * pderiv i P * U * V := by
      simpa only [W,add_sub_cancel_right] using dvd_sub hd (dvd_mul_right P (pderiv i U*V - U*pderiv i V))
    have hcp : ¬ P ∣ c := by
      intro hh
      have hC : c = C ((multiplicity P F : ZMod p) - (multiplicity P G : ZMod p)) := by
        simp [c]
      have hu : IsUnit c := by
        rw [hC]
        apply (isUnit_iff_ne_zero.mpr ?_).map C
        intro hz
        apply hc
        change c = 0
        rw [hC,hz,map_zero]
      exact hP.not_unit (isUnit_of_dvd_unit hh hu)
    have hv := (hP.dvd_mul.mp h').resolve_right hnV
    have hu := (hP.dvd_mul.mp hv).resolve_right hnU
    exact hi ((hP.dvd_mul.mp hu).resolve_left hcp)
  have hUV : U*V ≠ 0 := mul_ne_zero (fun z => hnU (z ▸ dvd_zero P))
    (fun z => hnV (z ▸ dvd_zero P))
  apply prime_dvd_det_of_fraction_pole M P (U*V) W hP hUV p (Fact.out : p.Prime).one_lt i hnW
  simpa only [←hcl] using h

#print axioms determinant_support_multiplicity
#print axioms fracLog_prime_factor
end ArithmeticJet.Determinant
