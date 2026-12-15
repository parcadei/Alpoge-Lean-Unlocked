module
public import P.PolynomialDataOfCore_M03898
public import P.ExistsEventualResidueBound_M21218

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Mie_100 k K] {σ : ValuativeRankOneBounds} {ξ υ : K}
  {x : σ.ChartCoefficientIndex → k}

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem aeval_aeval_mem_adjoin (u v : K) (q : k[X][Y]) : aevalAeval u v q ∈ adjoin k {u, v} := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine mul_mem ?_ (pow_mem (subset_adjoin _ _ (by simp)) n)
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial m a =>
      rw [aeval_monomial]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (subset_adjoin _ _ (by simp)) m)

namespace ValuativeRankOneBounds

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem chart_coordinate_power_bound (c : σ.Γ) (j : Fin 3) :
    σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c j =
      aevalAeval ξ υ (section_polynomial x (σ.s c j)) /
        aevalAeval ξ υ (derivative (padic_auxiliary_polynomial_1 x)) ^ (4 * σ.eight_times_genus_sub_one) :=
  rfl

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem affine_x_eq_section_ratio (hy : aevalAeval ξ υ (derivative (padic_auxiliary_polynomial_1 x)) ≠ 0) (c : σ.Γ) :
    σ.x_coord ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c =
      aevalAeval ξ υ (section_polynomial x (σ.s c 1)) / aevalAeval ξ υ (section_polynomial x (σ.s c 0)) := by
  rw [x_coord, triple_invariant, chart_coordinate_power_bound, chart_coordinate_power_bound, div_div_div_cancel_right₀ (pow_ne_zero _ hy)]

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem affine_y_eq_section_ratio (hy : aevalAeval ξ υ (derivative (padic_auxiliary_polynomial_1 x)) ≠ 0) (c : σ.Γ) :
    σ.affine_y ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c =
      aevalAeval ξ υ (section_polynomial x (σ.s c 2)) / aevalAeval ξ υ (section_polynomial x (σ.s c 0)) := by
  rw [affine_y, ternary_expression, chart_coordinate_power_bound, chart_coordinate_power_bound, div_div_div_cancel_right₀ (pow_ne_zero _ hy)]

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem Core.eval_family_ne_zero (h : Core x) (hc : PlaneFunctionFieldPresentation ξ υ (padic_auxiliary_polynomial_1 x)) (c : σ.Γ) :
    aevalAeval ξ υ (section_polynomial x (σ.s c 0)) ≠ 0 ∧
      aevalAeval ξ υ (σ.bivariate_polynomial_1 (exists_local_hypersurface_presentation x) (section_polynomial x) c) ≠ 0 := by
  rw [← mul_ne_zero_iff, ← map_mul, Ne, hc.laurent_aeval_eq_zero_iff]
  intro hdvd
  have h1 := coefficient_family_condition.coeff_eq_zero_of_dvd_sum (local_presentation_monic x σ.subfield_degree_condition_holds_1) (h.nonzero c) (c := fun _ => 1)
    (by simpa using hdvd)
  exact one_ne_zero (congrFun h1 ())

private theorem Core.affine_coordinate_relation_2 (h : Core x) (hk : polynomial_ring_condition k σ.eight_times_genus_sub_one)
    (hc : PlaneFunctionFieldPresentation ξ υ (padic_auxiliary_polynomial_1 x)) (hsep : valuation_tuple_condition k ξ)
    (hy : aevalAeval ξ υ (derivative (padic_auxiliary_polynomial_1 x)) ≠ 0) (c : σ.Γ) :
    PlaneFunctionFieldPresentation (σ.x_coord ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c) (σ.affine_y ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c)
        (exists_local_hypersurface_presentation x c) ∧ valuation_tuple_condition k (σ.x_coord ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c) := by
  set u := σ.x_coord ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c with h_arg_6372
  set v := σ.affine_y ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c with h_arg_13349
  obtain ⟨hd, hp⟩ := h.eval_family_ne_zero hc c
  have hu : u * aevalAeval ξ υ (section_polynomial x (σ.s c 0)) = aevalAeval ξ υ (section_polynomial x (σ.s c 1)) := by
    rw [h_arg_6372, affine_x_eq_section_ratio hy, div_mul_cancel₀ _ hd]
  have wed_100 : v * aevalAeval ξ υ (section_polynomial x (σ.s c 0)) = aevalAeval ξ υ (section_polynomial x (σ.s c 2)) := by
    rw [h_arg_13349, affine_y_eq_section_ratio hy, div_mul_cancel₀ _ hd]
  obtain ⟨h0, -, -, κ, hκ, hN⟩ := h.section_coordinate_relation hc.aeval_eq_zero hu wed_100 hd.isUnit hp.isUnit
  obtain ⟨κ', hκ', hT⟩ := eval_eq_of_unit_denominator (G := exists_local_hypersurface_presentation x) (N := section_polynomial x) hc.aeval_eq_zero hu wed_100
    hd.isUnit hp.isUnit
  have hW : aevalAeval ξ υ (σ.bivariate_relation_1 (exists_local_hypersurface_presentation x) (section_polynomial x) c) ≠ 0 := by
    intro hw
    have h_loc_8506 : κ' = 0 := by
      rw [hw, zero_mul, mul_zero] at hκ'
      exact (mul_eq_zero.1 hκ').resolve_right (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hp))
    refine hd ?_
    rw [hT _ _ _ (auxiliary_transform_degree_bound x c _) (h.transition c (σ.s c 0)), h_loc_8506,
      zero_pow (σ.local_factor_pos _).ne', mul_zero]
  set δ := rat_func_derivation k ξ
  have h1 := implicit_polynomial_derivative_identity δ hc.aeval_eq_zero (section_polynomial x (σ.s c 1))
  have h_loc_23187 := implicit_polynomial_derivative_identity δ hc.aeval_eq_zero (section_polynomial x (σ.s c 0))
  rw [rat_func_derivation_self_1 hsep, mul_one] at h1 h_loc_23187
  have hl := congrArg δ hu
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hl
  have h_le_4685 : aevalAeval ξ υ (σ.bivariate_relation_1 (exists_local_hypersurface_presentation x) (section_polynomial x) c) =
      aevalAeval ξ υ (derivative (padic_auxiliary_polynomial_1 x)) * (aevalAeval ξ υ (section_polynomial x (σ.s c 0)) ^ 2 * δ u) := by
    simp only [bivariate_relation_1, scalar_extension_ternary, map_sub, map_mul]
    rw [h1, h_loc_23187]
    linear_combination (aevalAeval ξ υ (section_polynomial x (σ.s c 0)) * aevalAeval ξ υ (derivative (padic_auxiliary_polynomial_1 x))) *
      hl.symm + (aevalAeval ξ υ (derivative (padic_auxiliary_polynomial_1 x)) * δ (aevalAeval ξ υ (section_polynomial x (σ.s c 0)))) * hu
  have hδ : δ u ≠ 0 := fun h' => hW (by rw [h_le_4685, h', mul_zero, mul_zero])
  have finite_family_of_valuation_bound : valuation_tuple_condition k u := (parameter_iff_derivation_ne_zero hsep).2 hδ
  have h_loc_12721 : ∀ j : Fin 3, aevalAeval ξ υ (section_polynomial x (σ.s σ.subfield_degree_condition_holds_1 j)) /
      aevalAeval ξ υ (section_polynomial x (σ.s σ.subfield_degree_condition_holds_1 0)) ∈ adjoin k {u, v} := by
    intro j
    rw [hN, hN, σ.weight_eq_four, σ.weight_eq_four, mul_div_mul_right _ _ (pow_ne_zero _ hκ.ne_zero)]
    exact div_mem (aeval_aeval_mem_adjoin u v _) (aeval_aeval_mem_adjoin u v _)
  have has_matrix_derivative_at_ratio := (h.eval_family_ne_zero hc σ.subfield_degree_condition_holds_1).1
  have hξ : ξ = aevalAeval ξ υ (section_polynomial x (σ.s σ.subfield_degree_condition_holds_1 1)) /
      aevalAeval ξ υ (section_polynomial x (σ.s σ.subfield_degree_condition_holds_1 0)) := by
    have := hc.laurent_aeval_eq_zero_iff.2 h.dvd_specialization_sub_const_mul
    rw [map_sub, map_mul, aevalAeval_C, aeval_X, sub_eq_zero] at this
    rw [this, mul_div_cancel_right₀ _ has_matrix_derivative_at_ratio]
  have h_mem_539 : υ = aevalAeval ξ υ (section_polynomial x (σ.s σ.subfield_degree_condition_holds_1 2)) /
      aevalAeval ξ υ (section_polynomial x (σ.s σ.subfield_degree_condition_holds_1 0)) := by
    have := hc.laurent_aeval_eq_zero_iff.2 h.invariant_siegel_family_mod
    rw [map_sub, map_mul, aevalAeval_Y, sub_eq_zero] at this
    rw [this, mul_div_cancel_right₀ _ has_matrix_derivative_at_ratio]
  have htop : adjoin k {u, v} = ⊤ := by
    refine top_le_iff.1 (hc.adjoin_eq_top_of_consecutive_orders ▸ adjoin_le_iff.2
      (Set.insert_subset_iff.2 ⟨?_, Set.singleton_subset_iff.2 ?_⟩))
    · exact (congrArg (· ∈ adjoin k {u, v}) hξ).mpr (h_loc_12721 1)
    · exact (congrArg (· ∈ adjoin k {u, v}) h_mem_539).mpr (h_loc_12721 2)
  exact ⟨plane_presentation_of_adjoin_eq_top finite_family_of_valuation_bound.1 (local_presentation_monic x c) h0 htop
    (irreducible_map_rat_func_of_monic (local_presentation_monic x c) (h.irreducible hk c)), finite_family_of_valuation_bound⟩

theorem Core.polynomial_data_of_core (h : Core x) (hk : polynomial_ring_condition k σ.eight_times_genus_sub_one) (hc : PlaneFunctionFieldPresentation ξ υ (padic_auxiliary_polynomial_1 x)) :
    σ.MonicFamilyConditions ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) := by
  have hn : (finrank k⟮ξ⟯ K : k) ≠ 0 := by
    rw [← hc.natDegree_eq, nat_degree_local_presentation]
    exact hk _ (by have := eight_le_genus_bound σ; omega) le_rfl
  have hsep : valuation_tuple_condition k ξ := valuation_tuple_of_transcendental_generator hc.transcendental hc.adjoin_eq_top_of_consecutive_orders hn
  have hy := hc.derivative_ne_zero_iff.2 hsep
  have has_matrix_derivative_at_ratio := (h.eval_family_ne_zero hc σ.subfield_degree_condition_holds_1).1
  refine ⟨local_presentation_monic x, nat_degree_local_presentation x, local_presentation_degree_condition x, fun c => ?_,
    fun c => (h.affine_coordinate_relation_2 hk hc hsep hy c).1, fun c => (h.affine_coordinate_relation_2 hk hc hsep hy c).2, ?_, ?_⟩
  · rw [chart_coordinate_power_bound]
    exact div_ne_zero (h.eval_family_ne_zero hc c).1 (pow_ne_zero _ hy)
  · have := hc.laurent_aeval_eq_zero_iff.2 h.dvd_specialization_sub_const_mul
    rw [map_sub, map_mul, aevalAeval_C, aeval_X, sub_eq_zero] at this
    rw [affine_x_eq_section_ratio hy, this, mul_div_cancel_right₀ _ has_matrix_derivative_at_ratio]
  · have := hc.laurent_aeval_eq_zero_iff.2 h.invariant_siegel_family_mod
    rw [map_sub, map_mul, aevalAeval_Y, sub_eq_zero] at this
    rw [affine_y_eq_section_ratio hy, this, mul_div_cancel_right₀ _ has_matrix_derivative_at_ratio]

end ValuativeRankOneBounds

end w_arith.scalar_extension_condition_1
