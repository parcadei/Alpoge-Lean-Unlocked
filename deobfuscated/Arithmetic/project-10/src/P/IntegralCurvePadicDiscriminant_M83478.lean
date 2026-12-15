module

public import P.PrimeCurveCondition_M60503

@[expose] public section

namespace Corollaries_1

open Corollaries_1.ConductorCount_1 WeierstrassCurve

private def integral_weierstrass_curve : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩

private lemma integral_curve_padic_discriminant : integral_weierstrass_curve.Δ = -161051 := by
  simp [integral_weierstrass_curve, Δ, b₂, b₄, b₆, b₈]

private lemma c_four_base_change : integral_weierstrass_curve.c₄ = 496 := by
  simp [integral_weierstrass_curve, c₄, b₂, b₄]

private lemma integral_curve_base_change_rat :
    integral_weierstrass_curve.baseChange ℚ = ⟨0, -1, 1, -10, -20⟩ := by
  ext <;> simp [integral_weierstrass_curve]

private lemma valuation_eq_of_exact_divisibility_1 {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {n : ℕ}
    (h : (p : ℤ_[p]) ^ n ∣ x) (h' : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ x) : x.valuation = n := by
  have hx : x ≠ 0 := by rintro rfl; exact h' (dvd_zero _)
  have h₁ := (PadicInt.mem_span_pow_iff_le_valuation x hx n).1 (Ideal.mem_span_singleton.2 h)
  have h₂ := mt (PadicInt.mem_span_pow_iff_le_valuation x hx (n + 1)).2
    (by rwa [Ideal.mem_span_singleton])
  omega

private lemma conductor_exponent_add_max (h_arg_3653 : curve_reduction_condition_2) (p : ℕ) [Fact p.Prime] (n : ℕ)
    (hn : (p : ℤ) ^ n ∣ -161051) (hn' : ¬ (p : ℤ) ^ (n + 1) ∣ -161051)
    (hc : n = 0 ∨ ¬ (p : ℤ) ∣ 496) :
    conductorExponent_1 ((integral_weierstrass_curve.baseChange ℚ).baseChange ℚ_[p]) + max n 1 = n + 1 := by
  have hΔ : (integral_weierstrass_curve.baseChange ℤ_[p]).Δ = ((-161051 : ℤ) : ℤ_[p]) := by
    simp [baseChange, map_Δ, integral_curve_padic_discriminant]
  have hc₄ : (integral_weierstrass_curve.baseChange ℤ_[p]).c₄ = ((496 : ℤ) : ℤ_[p]) := by
    simp [baseChange, map_c₄, c_four_base_change]
  have hdvd : (p : ℤ_[p]) ^ n ∣ (integral_weierstrass_curve.baseChange ℤ_[p]).Δ := by
    rwa [hΔ, PadicInt.pow_p_dvd_int_iff]
  have h_loc_9963 : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ (integral_weierstrass_curve.baseChange ℤ_[p]).Δ := by
    rwa [hΔ, PadicInt.pow_p_dvd_int_iff]
  have complex_function_pairing : has_reduction_type (integral_weierstrass_curve.baseChange ℤ_[p]) (.h_arg_4673 n) := by
    refine ⟨hdvd, h_loc_9963, hc.imp_right fun h => ?_⟩
    rwa [hc₄, ← pow_one (p : ℤ_[p]), PadicInt.pow_p_dvd_int_iff, pow_one]
  have h_loc_3054 : IsModelOf_1 (integral_weierstrass_curve.baseChange ℤ_[p])
      ((integral_weierstrass_curve.baseChange ℚ).baseChange ℚ_[p]) := by
    refine ⟨1, ?_⟩
    ext <;> simp [integral_weierstrass_curve] <;> norm_cast
  have hE : ((integral_weierstrass_curve.baseChange ℚ).baseChange ℚ_[p]).Δ ≠ 0 := by
    simp [baseChange, map_Δ, integral_curve_padic_discriminant]
  simpa [SzpiroCase.reduction_multiplicity, valuation_eq_of_exact_divisibility_1 hdvd h_loc_9963] using
    h_arg_3653 p _ hE _ _ h_loc_3054 complex_function_pairing

theorem weierstrass_local_ideal_estimate : local_index_condition := by
  intro h_arg_3653
  rw [reduction_bound_condition, ← integral_curve_base_change_rat, ConductorCount_1.conductor_1,
    finprod_eq_single _ ⟨11, by norm_num⟩]
  · have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    have h := conductor_exponent_add_max h_arg_3653 11 5 (by norm_num) (by norm_num)
      (Or.inr (by norm_num))
    simp only at h ⊢
    rw [show conductorExponent_1 ((integral_weierstrass_curve.baseChange ℚ).baseChange ℚ_[11]) = 1 by omega,
      pow_one]
  · intro q hq
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hq' : (q : ℕ) ≠ 11 := fun h => hq (Subtype.ext h)
    have h_loc_9963 : ¬ ((q : ℕ) : ℤ) ∣ -161051 := by
      rw [Int.dvd_neg, show (161051 : ℤ) = ((11 ^ 5 : ℕ) : ℤ) by norm_num,
        Int.natCast_dvd_natCast]
      exact fun h => hq' ((Nat.prime_dvd_prime_iff_eq q.2 (by norm_num)).1 (q.2.dvd_of_dvd_pow h))
    have h := conductor_exponent_add_max h_arg_3653 q 0 (by simp) (by simpa using h_loc_9963) (Or.inl rfl)
    rw [show conductorExponent_1 ((integral_weierstrass_curve.baseChange ℚ).baseChange ℚ_[q]) = 0 by omega,
      pow_zero]

end Corollaries_1
