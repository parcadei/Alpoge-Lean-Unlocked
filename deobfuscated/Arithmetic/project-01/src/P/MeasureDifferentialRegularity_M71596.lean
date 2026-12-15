import P.MollifySupportAndFderiv_M91059

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector
open weighted_index_family

theorem measure_differential_regularity : DifferentialHypotheses → differentiable_chart_condition_6 := by
  intro H n V _ _ _ G Z K m c A χ κ J hp hκ blo_104
  have cont_diff_at_smul_fderiv_apply : ∀ l, is_regular_section (c l) := fun l => ((H.D1 n Z).1 _ (hp.integral_of_derivation_valuation_bounds l)).1
  have t1 : ∀ l, supported_on (A l) (supported_monomial_degree_bound V (χ l)) := fun l => supported_on_monomial (hp.test l)
  have total_degree_aeval_le_sq : ∀ l, supported_on (A l) (mollify_support_and_fderiv G (χ l)) := fun l => supported_on_mollify (hp.test l)
  choose C0 p0 h0 using fun l => H.complex_block_matrix n V G Z K (c l) (A l) _ _ (cont_diff_at_smul_fderiv_apply l) (hp.sub l) (t1 l) (t1 l)
  choose C1 p1 h1 using fun l => H.complex_block_matrix n V G Z K (c l) (A l) _ _ (cont_diff_at_smul_fderiv_apply l) (hp.sub l) (total_degree_aeval_le_sq l) (t1 l)
  choose card_common_zeros_le_of_not_dvd p2 h2 using fun l => H.complex_block_matrix n V G Z K (c l) (A l) _ _ (cont_diff_at_smul_fderiv_apply l) (hp.sub l) (t1 l) (total_degree_aeval_le_sq l)
  have tm := fun k => mollify_lipschitz_bound H G hκ (exi_112 k)
  choose first_variable_not_mem_ideal n0 e0 using fun k l => h0 l _ 1 zero_le_one (tm k)
  choose exists_minor_with_bounded_coordinates_1 n1 e1 using fun k l => h1 l _ 1 zero_le_one (tm k)
  choose log_product_ratio_le_matrix_bound power_growth_estimate_of_le_pow e2 using fun k l => h2 l _ 1 zero_le_one (tm k)
  have dX := fun k l u => paired_representation_monomial H K (cont_diff_at_smul_fderiv_apply l) (hp.sub l) (hp.test l) (t1 l) (exists_linear_map_of_smul_add (tm k)) (e0 k l u)
  refine ⟨⟨∑ l, (C1 l * 1 + card_common_zeros_le_of_not_dvd l * 1), fun k u => ?_⟩, fun k => ?_⟩
  · obtain ⟨C, h5⟩ := H.integral_polynomial_hypothesis.2 n V G κ hκ
    have e : ∀ l, K.d (first_variable_not_mem_ideal k l u) - first_variable_not_mem_ideal k l (K.d u) = (exists_minor_with_bounded_coordinates_1 k l + log_product_ratio_le_matrix_bound k l) u := fun l => K.inj (by
      rw [map_sub, ContinuousLinearMap.add_apply, map_add, dX, e0, e1, e2,
        paired_representation_product_bound_congr (F := fun f => G.deriv_adjoint_exponential (mollify_at κ (1 / ((k : ℝ) + 1)) f)) (F₁ := fun f => mollify_at κ (1 / ((k : ℝ) + 1)) (G.deriv_adjoint_exponential f))
          (h5 _ (exi_112 k) _ _ (supported_on_representation H K (cont_diff_at_smul_fderiv_apply l) (hp.sub l) (t1 l) u)).2.2.2.2.2.1,
        paired_representation_bound_2 H K (cont_diff_at_smul_fderiv_apply l) (hp.sub l) (hp.test l) (exists_linear_map_of_smul_add (tm k))]
      abel)
    change ‖K.d (J k u) - J k (K.d u)‖ ≤ _
    rw [local_section_operator_identity K blo_104 (e0 k), local_section_operator_identity K blo_104 (e0 k), map_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun l _ => e l,
      ← ContinuousLinearMap.sum_apply]
    exact ContinuousLinearMap.le_of_opNorm_le _ (norm_sum_le_of_le _ fun l _ => norm_add_le_of_le (n1 k l) (power_growth_estimate_of_le_pow k l)) u
  · obtain ⟨C, abv_100⟩ := (H.E6 n V G κ hκ).2 _ (exi_112 k)
    choose sum_finite_place_le_height polynomial_bound_by_sixth_power spe_100 using fun l => h0 l _ _ (abs_nonneg C) (adjoint_composition_bound (G := G) H (exists_linear_map_of_smul_add (tm k)) fun A f hf => (abv_100 A f hf).1)
    refine ⟨‖∑ l, (sum_finite_place_le_height l + exists_minor_with_bounded_coordinates_1 k l)‖, fun u => ?_⟩
    have e : ∀ l, K.d (first_variable_not_mem_ideal k l u) = (sum_finite_place_le_height l + exists_minor_with_bounded_coordinates_1 k l) u := fun l => K.inj (by
      rw [ContinuousLinearMap.add_apply, map_add, dX, spe_100, e1])
    change ‖K.d (J k u)‖ ≤ _
    rw [local_section_operator_identity K blo_104 (e0 k), map_sum, Finset.sum_congr rfl fun l _ => e l, ← ContinuousLinearMap.sum_apply]
    exact ContinuousLinearMap.le_opNorm _ u

end ProjectiveVarieties_1.centralizes_rational_vector
