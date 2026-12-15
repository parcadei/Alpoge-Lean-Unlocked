module
public import P.Jump_M35996
public import P.NumberFieldIntegralityBound_M11075
public import P.NumberFieldIntegralBound_M05815
public import P.LeIterateOfLeOfLe_M13081
public import P.WeierstrassHeightEstimate_M12963
public import P.PolynomialParameterBoundOfPowLe_M57725
public import P.IntegralElementEstimate_M17922
public import P.NumberFieldIntegrality_M81790
public import P.IntegralElementBound_M68280
public import P.GrowthConditionMono_M40583
public import P.LogEstimateOfFibreGrowth_M54372
public import P.AbsoluteValueFieldCondition_M40267
public import P.IntegralElementEstimate_M38096
public import P.SuperellipticRelationOfTranscendental_M64723
public import P.ValuationAlgebraMap_M10092

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel Corollaries_1.Curves_1

theorem lift_bounds_of_smoothness (facts : bound_of_lift) (smooth : valuation_absolute_value_comparison_1) (filtered_piece_le_homogeneous_image : reduced_period_basis_and_differential_laws)
    (trace : dedekind_extension_property) (G G' : ℕ → ℕ) (hG : Num_100 G) (hG' : ∀ b, G^[99 ^ 3] b ≤ G' b) :
    (linear_ideal_degree_growth_condition G → integer_parameter_condition_1 (G' 0) ∧ polynomial_growth_condition_6 G' ∧ growth_function_condition_2 G') ∧
      (degree_bound_condition_1 G → growth_function_condition G') ∧ (nat_function_growth_condition_2 G → padic_coordinate_fiber_bound_spec G') := by
  obtain ⟨-, -, -, h_loc_11490, -, -, -, hlift, -, -, -⟩ := polynomial_presentation_property G hG
  have hGG' : ∀ i ≤ 3, ∀ b, G^[99 ^ i] b ≤ G' b := fun i hi b =>
    (h_loc_11490 _ _ b b (Nat.pow_le_pow_right (by norm_num) hi) le_rfl).trans (hG' b)
  have lift : ∀ i, i + 1 ≤ 3 → Lift G^[99 ^ i] G' := fun i hi =>
    ⟨(hlift i (i + 1) (by omega)).1, fun b => ((hlift i (i + 1) (by omega)).2 b).trans (hGG' (i + 1) hi b)⟩
  have lift₀ : Lift G G' := by have h := lift 0 (by norm_num); rwa [pow_zero, Function.iterate_one] at h
  have iterate_upper_bound_add : Lift G^[99] G' := by have h := lift 1 (by norm_num); rwa [pow_one] at h
  have h_loc_22434 : Lift G^[99] G^[99 ^ 2] := by have h := hlift 1 2 (by norm_num); rwa [pow_one] at h
  have le₁ : ∀ b, G b ≤ G^[99] b := fun b => by
    have h := h_loc_11490 1 99 b b (by norm_num) le_rfl; rwa [Function.iterate_one] at h
  have h_loc_17887 : field_growth_function_condition G^[99] := facts G G^[99] ⟨hG, fun b => le_rfl⟩
  have sum := number_field_integral_bound_1 absolute_value_field_condition_2 integral_element_estimate number_field_integrality_bound_1
  refine ⟨fun hF => ?_, fun hS => integrality_in_intermediate_field integral_element_estimate number_field_integrality_bound_1 sum G^[99] G' iterate_upper_bound_add h_loc_17887
    (degree_bound_mono_1 hS le₁), fun hP => integral_element_bound_2 field_algebra_condition_7 (number_field_absolute_value_bound_27 smooth filtered_piece_le_homogeneous_image trace) G G'
    lift₀ hP⟩
  have weak := integral_extension_estimate_1 integral_element_estimate number_field_integrality_bound_1 sum G^[99] G' iterate_upper_bound_add h_loc_17887 (growth_condition_mono_2 hF le₁)
  exact ⟨weak.1, weak.2, number_field_integrality_24 _ G' (lift 2 (by norm_num)) (integral_element_estimate_2 G^[99] _ h_loc_22434
    (integral_extension_bound_1 G G^[99] ⟨hG, fun b => le_rfl⟩) (growth_condition_mono_2 hF le₁))⟩

private theorem iterate_lift_of_prime_power_window {G G' : ℕ → ℕ} (hG : Num_100 G) (hG' : ∀ b, G^[99 ^ 3] b ≤ G' b) :
    Lift G^[99] G' ∧ ∀ b, G b ≤ G^[99] b := by
  obtain ⟨-, -, -, h_loc_11490, -, -, -, hlift, -, -, -⟩ := polynomial_presentation_property G hG
  have h := hlift 1 2 (by norm_num)
  rw [pow_one] at h
  refine ⟨⟨h.1, fun b => (h.2 b).trans ((h_loc_11490 _ _ b b (by norm_num) le_rfl).trans (hG' b))⟩, fun b => ?_⟩
  have h' := h_loc_11490 1 99 b b (by norm_num) le_rfl
  rwa [Function.iterate_one] at h'

theorem logarithmic_bound_of_growth (facts : bound_of_lift) (G G' : ℕ → ℕ) (hG : Num_100 G)
    (hG' : ∀ b, G^[99 ^ 3] b ≤ G' b) (hF : linear_ideal_degree_growth_condition G) : cubic_solution_pair_count_bound G' :=
  log_estimate_of_fibre_growth integral_element_estimate number_field_integrality_bound_1
    (number_field_integral_bound_1 absolute_value_field_condition_2 integral_element_estimate number_field_integrality_bound_1) G^[99] G' (iterate_lift_of_prime_power_window hG hG').1
    (facts G G^[99] ⟨hG, fun b => le_rfl⟩) (growth_condition_mono_2 hF (iterate_lift_of_prime_power_window hG hG').2)

theorem integral_condition_of_trace (facts : bound_of_lift) (smooth : valuation_absolute_value_comparison_1) (filtered_piece_le_homogeneous_image : reduced_period_basis_and_differential_laws)
    (trace : dedekind_extension_property) : integral_height_condition_2 := by
  intro G G' blo_104
  obtain ⟨-, -, -, -, -, -, -, -, hle, -, -⟩ := polynomial_presentation_property G blo_104.1
  exact lift_bounds_of_smoothness facts smooth filtered_piece_le_homogeneous_image trace G G' blo_104.1 fun b =>
    (hle 3 (by norm_num) b).trans (by have h := blo_104.2 b; rwa [Function.iterate_one] at h)

theorem exists_computable_growth_transform (facts : bound_of_lift) (smooth : valuation_absolute_value_comparison_1) (filtered_piece_le_homogeneous_image : reduced_period_basis_and_differential_laws)
    (trace : dedekind_extension_property) (G : ℕ → ℕ) (hG : Num_100 G) (hc : Computable G) :
    ∃ G' : ℕ → ℕ, Computable G' ∧
      (linear_ideal_degree_growth_condition G → integer_parameter_condition_1 (G' 0) ∧ polynomial_growth_condition_6 G' ∧ growth_function_condition_2 G' ∧ cubic_solution_pair_count_bound G') ∧
        (degree_bound_condition_1 G → growth_function_condition G') ∧ (nat_function_growth_condition_2 G → padic_coordinate_fiber_bound_spec G') := by
  obtain ⟨h₁, h₂, h₃⟩ := lift_bounds_of_smoothness facts smooth filtered_piece_le_homogeneous_image trace G G^[99 ^ 3] hG fun b => le_rfl
  refine ⟨G^[99 ^ 3], ?_, fun hF => ⟨(h₁ hF).1, (h₁ hF).2.1, (h₁ hF).2.2,
    logarithmic_bound_of_growth facts G _ hG (fun _ => le_rfl) hF⟩, h₂, h₃⟩
  induction 99 ^ 3 with
  | zero => exact Computable.id
  | succ n ih => exact (hc.comp ih).of_eq fun b => (Function.iterate_succ_apply' G n b).symm

end Corollaries_1.Integral
