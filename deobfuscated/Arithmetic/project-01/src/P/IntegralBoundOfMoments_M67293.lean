import P.AnalyticLocalSection_M94713
import P.ExistsRationalShiftDiagonal_M23096

set_option autoImplicit false

open MvPolynomial Topology SmoothHypersurfaces_1

namespace ProjectiveVarieties_1

theorem integral_bound_of_moments : NormalizedMomentBounds → AnalyticLocalSection → polynomial_generation_over_subrings := by
  intro exists_nonsingular_derivative_matrix exists_chart_for_parameter_fiber N c G κ x f g y h0 h1 hy h2
  obtain ⟨σ, hσ, h3⟩ := exists_chart_for_parameter_fiber N c G κ x h0 h1
  obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := exists_nonsingular_derivative_matrix N c ℂ G κ x h0 h1
  obtain ⟨h, n, m⟩ := deriv_eq_sub_base_value (gen G ⊔ Ideal.span {g}) f fun r => by
    obtain ⟨p, hp⟩ := weierstrass_series_ideal.exists_eval_sub_eq_sum hy (r + 1)
    obtain ⟨q, hq, hm⟩ := derivation_coordinate_eq_sum (f - g * p) (r + 1)
    obtain rfl := weierstrass_series_ideal.analytic_fixed_point_condition hσ (h3.self_of_nhds.2.2 h0) (h3.mono fun _ u => ⟨u.1, u.2.1⟩) h2 hp hq hm
    rw [map_zero, sub_zero] at hm
    rw [← sub_add_cancel f (g * p)]
    exact add_mem (SetLike.le_def.1 (sup_le_sup le_sup_left (Ideal.pow_le_pow_right r.le_succ)) hm)
      (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self g))))
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 m
  obtain ⟨f', rfl⟩ := Ideal.mem_span_singleton'.1 hb
  exact ⟨h, f', n, by rwa [← e, add_sub_cancel_right]⟩

end ProjectiveVarieties_1
