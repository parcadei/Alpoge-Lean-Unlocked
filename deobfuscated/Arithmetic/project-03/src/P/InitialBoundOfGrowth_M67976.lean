module
public import P.DerivationEstimateOfSquarefree_M14981
public import P.FiniteInversionCriterion_M64432
public import P.NumberFieldRealBound_M05495
public import P.FinitePlaceEqOneIffOrderZero_M00826
public import P.ExistsNonzeroMultihomogeneousEval_M71024
public import P.ComplexFiniteIndexProperty_M69841
public import P.PolynomialFieldConditionHolds_M82022
public import P.ValuationMapEqOneOfEqOne_M48734
public import P.LinearIndependentTranscendentalMul_M40619
public import P.ExistsScalarPreimage_M34377

public section

namespace Corollaries_1.ArithmeticHeights_1

open Corollaries_1.is_local_equation_pair Corollaries_1.Curves_1 Corollaries_1.DifferentialMatrixModel w_arith.V.EffectiveForm_1

theorem modular_number_field_bound : real_height_condition :=
  number_field_real_bound_1 finite_field_family_property_1 number_field_local_criterion

theorem polynomial_bound_of_growth (G : ℕ → ℕ) (h : nat_function_growth_condition_2 G) : squarefree_sextic_solution_card_bound (G 7) :=
  polynomial_field_condition_holds_2 exists_integral_model
    (polynomial_independence_criterion IntegralIntermediateField_2.curve_absolute_value_compatibility absolute_valuation_condition_14 adjoin_algebra_condition
      field_algebra_condition_9) G h

theorem extension_degree_condition_1.initial_bound_of_growth {N B : ℕ} (h : extension_degree_condition_1 N)
    (hB : squarefree_sextic_solution_card_bound B) : almost_collinear_or_cospherical (N + (B + 8) + 4) :=
  complex_finite_index_property N (B + 8) h (finite_inversion_criterion (B + 1)
    (complex_polynomial_bound B (finite_polynomial_bound_6 B hB)))

theorem exists_uniform_finite_bound_1 (hP : uniform_error_bound_2 degree_scale_bound_1) (hH : dedekind_extension_condition_6)
    (hU : sharp_mordell_count_condition_1) : ∃ N, almost_collinear_or_cospherical N := by
  obtain ⟨N, hN⟩ := (dedekind_integer_ring_condition hP hH hU).1
  obtain ⟨B, hB⟩ := hH 6 (by norm_num) 1
  exact ⟨_, extension_degree_condition_1.initial_bound_of_growth (N := N) hN
    fun f hf hsq => hB ℚ (Module.finrank_self ℚ) f hf hsq⟩

theorem degree_condition_and_shifted_bound {G : ℕ → ℕ} (hG : Monotone G) (hF : degree_bound_condition_1 G)
    (hD : unary_growth_condition_1 G) (hP : nat_function_growth_condition_2 G) :
    extension_degree_condition_1 (growth_cutoff G) ∧ planar_general_position_card_bound (growth_cutoff G + 7) :=
  algebraic_closure_transfer.degree_condition_and_shifted_bound modular_number_field_bound polynomial_bound_of_growth hG hF hD hP

theorem initial_extension_conditions {G G' : ℕ → ℕ} (hL : Lift G G') (hF : degree_bound_condition_1 G)
    (hD : unary_growth_condition_1 G) (hP : nat_function_growth_condition_2 G) :
    DedekindExtensions_1.extension_degree_condition_1 (G' 0) ∧ DedekindExtensions_1.planar_general_position_card_bound (G' 0) :=
  algebraic_closure_transfer.initial_extension_conditions modular_number_field_bound polynomial_bound_of_growth hL hF hD hP

theorem dedekind_extension_property_7 : DedekindExtensions_1.integral_height_condition_2 :=
  algebraic_closure_transfer.integral_condition_of_polynomial_bounds modular_number_field_bound polynomial_bound_of_growth

theorem initial_bound_of_growth {G G' : ℕ → ℕ} (hL : Lift G G') (hF : degree_bound_condition_1 G)
    (hD : unary_growth_condition_1 G) (hP : nat_function_growth_condition_2 G) : almost_collinear_or_cospherical (G' 0) := by
  have key := (degree_condition_and_shifted_bound hL.1.1 hF hD hP).1.initial_bound_of_growth (polynomial_bound_of_growth G hP)
  have h₁ := constant_add_seven_le_iterate hL.1
  have h₂ := (hL.1.up (hL.1.lev_100 h₁ h₁) (by norm_num)).trans (hL.2 0)
  have h₃ : G 7 + 2 ≤ growth_cutoff G := by
    rw [growth_cutoff, uniform_real_bound]
    omega
  intro S hS hlt
  exact key S hS (lt_of_le_of_lt (by exact_mod_cast (by omega)) hlt)

end Corollaries_1.ArithmeticHeights_1
