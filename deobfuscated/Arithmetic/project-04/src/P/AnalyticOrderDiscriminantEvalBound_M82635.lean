module
public import P.IsScalarMatrix_M39924
public import P.AnalyticValuationBound_M80836
public import P.AnalyticOrderProd_M78356

@[expose] public section

namespace Corollaries_1.SubspaceDegree


open Polynomial UpperHalfPlane

theorem analytic_order_discriminant_eval_bound {E : Type*} [Field E] (ι : E →+* ℂ) (c : E[X]) (τ : ℍ)
    (x : E) (hx : ι x = modular_discriminant τ) (h0 : modular_discriminant τ ≠ 0) (h1728 : modular_discriminant τ ≠ 1728) (m : ℕ)
    (hm : (m : ℕ∞) ≤ analyticOrderAt (fun z : ℂ => (c.map ι).eval (modular_discriminant (ofComplex z))) (τ : ℂ)) :
    (X - C x) ^ m ∣ c := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact dvd_zero _
  obtain ⟨q, h_loc_4405, hq⟩ := c.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hc x
  have h_loc_6467 : q.eval x ≠ 0 := fun h => hq (dvd_iff_isRoot.mpr h)
  have h_loc_2793 := analytic_at_modular_value_sub_const analytic_valuation_bound_1 τ
  have h_loc_36 : analyticOrderAt (fun z : ℂ => modular_discriminant (ofComplex z) - modular_discriminant τ) (τ : ℂ) = 1 := by
    rw [deriv_discriminant_sub_const analytic_valuation_bound_1 τ]
    simp [analytic_prime_index, h0, h1728]
  have hj : AnalyticAt ℂ (fun z : ℂ => modular_discriminant (ofComplex z)) (τ : ℂ) := by
    convert h_loc_2793.add (analyticAt_const (v := modular_discriminant τ)) using 1
    funext z
    simp
  have hQa : AnalyticAt ℂ (fun z : ℂ => (q.map ι).eval (modular_discriminant (ofComplex z))) (τ : ℂ) := by
    simpa [coe_aeval_eq_eval] using hj.aeval_polynomial (q.map ι)
  have h_loc_1754 : analyticOrderAt (fun z : ℂ => (q.map ι).eval (modular_discriminant (ofComplex z))) (τ : ℂ) = 0 := by
    rw [analyticOrderAt_eq_zero]
    right
    rw [ofComplex_apply, eval_map, ← hx, eval₂_at_apply]
    exact (map_ne_zero ι).mpr h_loc_6467
  have hsplit : (fun z : ℂ => (c.map ι).eval (modular_discriminant (ofComplex z))) =
      (fun z : ℂ => modular_discriminant (ofComplex z) - modular_discriminant τ) ^ c.rootMultiplicity x *
        fun z : ℂ => (q.map ι).eval (modular_discriminant (ofComplex z)) := by
    funext z
    conv_lhs => rw [h_loc_4405]
    simp [Polynomial.map_mul, Polynomial.map_pow, hx]
  rw [hsplit, analyticOrderAt_mul (h_loc_2793.pow _) hQa, analyticOrderAt_pow h_loc_2793, h_loc_36, h_loc_1754] at hm
  have hle : m ≤ c.rootMultiplicity x := by simpa using hm
  exact (pow_dvd_pow _ hle).trans (pow_rootMultiplicity_dvd c x)

end Corollaries_1.SubspaceDegree
