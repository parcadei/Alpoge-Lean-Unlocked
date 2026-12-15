import P.FrobeniusSemilinearGeneration_M49093
import P.CoreOfExplicitBounds_M48986
import P.ExistsUniformIntegralSpanBound_M83926

set_option autoImplicit false
namespace PolynomialMethods.FiniteCoordinates
open finite_scale_index

theorem exit (kf : K.power_series_valuation_hypothesis) (integral_field_realization_norm_of_coords : NumberFieldPolynomials_5.matrix_norm_mul_pow_sum_bound) (sg : analytic_differentiability_condition_2) {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (f : IsQuasiperiodicLift S) (g : GradedFractionGenerators F) (lc : prime_measure_bound_condition_1.tagged_matrix_uniform_bound F) (i : X.theta_growth_condition F S)
    (e : X.differential_valuation_subfield_polynomial_cond F S) : PolynomialGrowth.even_theta_relation_condition_3 (mem_succ_of_bounded_iteration F) S := fun D U₀ R h => by
  have i := i D U₀ R h
  obtain ⟨-, _, _, ⟨s, -⟩, -⟩ := h
  exact (core_condition_iterate kf integral_field_realization_norm_of_coords sg f g lc D U₀ _ (le_trans (NumberFieldPolynomials_5.exi_138 s.1) (g.le R)) i (e D R s)).imp fun _ p =>
    ⟨p.1.trans_eq (Function.iterate_succ_apply F 98 R).symm, p.2⟩
end PolynomialMethods.FiniteCoordinates
