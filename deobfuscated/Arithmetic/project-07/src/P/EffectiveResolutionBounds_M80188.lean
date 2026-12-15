module
public import P.Local_M12374
public import P.StableLiftOfPrimePowerWindow_M96912
public import P.NumberFieldPolynomialRelation_M67750

@[expose] public section

namespace w_arith.V.EffectiveHeightBounds
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses exponential_integrability_inequality HeightTransfer_1 Moc_101

structure EffectiveResolutionBounds (G : ℕ → ℕ) : Prop where
  stable_lift_resolution_of_section_frames : SmoothCenterResolutionWithNormalizedGap G
  all : coset_bound_condition G
  explicit_genus_bound : multi_index_number_field_polynomial_condition G
  number_field_polynomial_theorem_1 : arithmetic_mv_polynomial_condition_2 G
  projective_image_bound : field_coordinate_bound_for_projective_data G
  product : FiniteIndexData.arithmetic_predicate_condition G fun _ => True
  next : effective_faltings_coset_bound_candidate G
  transcendence_basis_derivations : Field.local_absolute_value_condition_2 G
  polynomial_system_1 : multiindex_polynomial_bound G
  absolute_value_data : polynomial_integrality_condition_3 G
  exists_finsupp_finite_place_exponents : number_field_polynomial_condition_1 G
  selected_monomial_transform : number_field_polynomial_hypothesis_2 G
  finite_tuple_height : Lang_1.specialized_root_height_bound G
  lang : Lang_1.uniform_exponent_degree_bounds G (faltings_coset_bound G)

def nat_function_growth_condition_1 (G : ℕ → ℕ) : Prop := ∀ d, NumberFieldPolynomials_2.degree_bound_condition_3 d (fun n => G (n + d)) fun n => G (n + d)

structure LocalLiftingHypotheses (G : ℕ → ℕ) : Prop where
  weak : EffectiveResolutionBounds G
  exists_curve_derivation_bound : Local_1 G
  adjoin : Num_100 G → StableLiftFamily (jump_1^[2] G) (arithmetic_polynomial_condition G)
  free : admissible_degree_predicate G fun _ => True
  pole : number_field_polynomial_log_condition G
  tower_1 : finite_set_log_bound G
  all : minimal_polynomial_growth_condition G
  explicit_genus_bound : log_height_discriminant_estimate G
  number_field_polynomial_theorem_1 : finite_log_bound_arithmetic_polynomial_condition G
  pow_dvd_of_mem_sup_span : nat_function_growth_condition_1 G
  lang : Lang_1.arithmetic_degree_bounds G G
  global_valuation_condition_holds_1 : adapted_basis_valuation_condition G
  polynomial_size_bound_4 : alg_size_bound_of_polynomial_root G
  genus_bound_of_growth : minpoly_degree_and_coeff_size_bounds G
  transfer : arithmetic_period_condition G
  kernel : exists_bounded_height_kernel_vector G
  relative : field_descent_hypothesis_1 G
  push : intermediate_field_condition_33 G

def field_computation_bound_1 (g : ℕ) : ℕ := ack 13 (g + 5)

def field_computation_bound : ℕ → ℕ := jump_1^[10] fun b => ack (4 * b + 21) (b + 5)

def computable_field_condition_2 : Prop := ValuationIntegralityCriterion.projective_number_field_polynomial_condition → ∀ G G', Lift G G' → log_height_discriminant_estimate G → number_field_polynomial_condition_1 G →
  number_field_polynomial_hypothesis_2 G → nat_function_growth_condition_1 G'
def computable_field_condition : Prop := Num_100 field_computation_bound_1 ∧ Computable field_computation_bound_1 ∧ StableLiftFamily field_computation_bound_1 EffectiveResolutionBounds
def computable_field_condition_1 : Prop := Num_100 field_computation_bound ∧ Computable field_computation_bound ∧ StableLiftFamily field_computation_bound LocalLiftingHypotheses

end w_arith.V.EffectiveHeightBounds
