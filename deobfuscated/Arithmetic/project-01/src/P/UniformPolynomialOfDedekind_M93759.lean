import P.DifferentialValuationEstimate_M36587
import P.NormKroneckerEqMul_M36794
set_option autoImplicit false

theorem UniformPoints_1.ParametricPolynomialCharts.uniform_polynomial_of_dedekind (arithmetic_analytic_parametrization_base_change : SmoothHypersurfaces_1.EffectiveForm_1.primrec_computable_arithmetic_closure) : UniformPoints_1.intermediate_field_relation := fun cmp exists_universal_support_polynomial μ period_growth => by
  obtain ⟨G, cG, h⟩ := UniformPoints_1.PrimeIdealExtensions.exists_bounded_irreducible_cover_1 arithmetic_analytic_parametrization_base_change cmp exists_universal_support_polynomial period_growth
  refine ⟨G, cG, fun k _ _ _ σ N l t ht K hK X total_degree_X_and_coeff_le_one => ?_⟩
  obtain ⟨𝒵, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := h k σ N l t ht K hK X total_degree_X_and_coeff_le_one
  exact ⟨𝒵, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, fun Z m => ⟨(unit_equation_ratio_height_le Z m).1, (unit_equation_ratio_height_le Z m).2.imp fun _ q => ⟨q.2.1, q.1, q.2.2⟩⟩⟩
