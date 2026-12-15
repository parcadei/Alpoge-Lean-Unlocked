import P.IsHypersurfacePresentation_M09621
import P.FiniteRelationWitnesses_M99403

noncomputable section

open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart

namespace SmoothHypersurfaces_1.EffectiveForm_1

def laurent_arithmetic_geometry_condition : Prop := (∀ Γ P Q, DefinableFormula Γ P → DefinableFormula Γ Q → (DefinableFormula Γ fun a => P a ∨ Q a) ∧ DefinableFormula Γ fun a => P a → Q a) ∧
  (∀ Γ F G, IsTerm Γ F → IsTerm Γ G → (IsTerm Γ fun a => (F a)⁻¹) ∧ IsTerm Γ fun a => F a / G a) ∧
  (derivation_tower_condition_1 fun Γ ι _ _ => (∀ P : ∀ a, ι a → Prop, (DefinableFormula (Γ.reindex_sigma_of_admissible ι) fun z => P z.1 z.2) → DefinableFormula Γ fun a => ∃ i, P a i) ∧
    ∀ P : ∀ a, (ι a → ℂ) → Prop, (DefinableFormula (Γ.valuation_nat_eq_one_of_comap_eq ι) fun z => P z.1 z.2) → DefinableFormula Γ fun a => ∃ x, P a x) ∧
  ∀ (Γ : BoundedCoefficientFamily) (p : Γ.α → ℕ) (M : ∀ a, Fin (p a) × Fin (p a) → ℂ), GeometricallyPrimeLinearPresentation Γ p → complex_coordinate_condition Γ M →
    IsTerm Γ fun a => (Matrix.of fun i j => M a (i, j)).det

def parametric_polynomial_definability : Prop := derivation_tower_condition_1 fun Γ ι _ _ => ∀ (b : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (t : Γ.α → ℂ), GeometricallyPrimeLinearPresentation Γ b → complex_coordinate_condition Γ y → IsTerm Γ t →
  (DefinableFormula Γ fun a => Val (b a) (y a) (t a)) ∧ (DefinableFormula Γ fun a => bounded_family_relation (b a) (y a) (t a)) ∧ DefinableFormula Γ fun a => NaturalScalarFamilyCondition (b a) (y a) (t a)

def local_period_chart_definability : Prop := derivation_tower_condition_1 fun Γ ι _ _ => ∀ (b : Γ.α → ℕ) (y : ∀ a, ι a → ℂ), GeometricallyPrimeLinearPresentation Γ b → complex_coordinate_condition Γ y →
  (DefinableFormula Γ fun a => IndependentTriple (b a) (y a)) ∧ ∀ (t : Γ.α → ℂ) (v : ∀ a, ι a → ℂ), IsTerm Γ t → complex_coordinate_condition Γ v →
    DefinableFormula Γ fun a => LocalPeriodChart (b a) (y a) (t a) (v a)

def auxiliary_polynomial_bounds_definable : Prop := derivation_tower_condition_1 fun Γ ι _ _ => ∀ (κ : Γ.α → Type) [∀ a, period_endomorphism_algebra (κ a)] [∀ a, Fintype (κ a)] (b c : Γ.α → ℕ)
  (y : ∀ a, ι a → ℂ) (h h' : ∀ a, Fin (c a) → κ a → ℂ), SelfAdjointLieProjection Γ κ → GeometricallyPrimeLinearPresentation Γ b → GeometricallyPrimeLinearPresentation Γ c → complex_coordinate_condition Γ y →
  (complex_coordinate_condition Γ fun a (q : Fin (c a) × κ a) => h a q.1 q.2) → (complex_coordinate_condition Γ fun a (q : Fin (c a) × κ a) => h' a q.1 q.2) →
    DefinableFormula Γ fun a => AuxiliaryPolynomialBounds (b a) (y a) (h a) (h' a)

def definable_bounded_parameter_condition : Prop := derivation_tower_condition_1 fun Γ ι _ _ => ∀ (E b p : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (τ : ∀ a, Fin (p a) → ℂ), GeometricallyPrimeLinearPresentation Γ E → GeometricallyPrimeLinearPresentation Γ b →
  GeometricallyPrimeLinearPresentation Γ p → complex_coordinate_condition Γ y → complex_coordinate_condition Γ τ → DefinableFormula Γ fun a => bounded_parameter_condition (E a) (b a) (y a) (τ a)

def weighted_eval_and_operator_definability : Prop := ∀ (Γ : BoundedCoefficientFamily) (n d N : Γ.α → ℕ) (y : ∀ a, FiniteRelationWitnesses (n a) (d a) (N a) → ℂ), GeometricallyPrimeLinearPresentation Γ n → GeometricallyPrimeLinearPresentation Γ d → GeometricallyPrimeLinearPresentation Γ N → complex_coordinate_condition Γ y →
  (SelfAdjointLieProjection Γ fun a => FiniteRelationWitnesses (n a) (d a) (N a)) ∧ (complex_coordinate_families_condition Γ fun a => weighted_eval_linear (y a)) ∧ DefinableFormula Γ fun a => operator_compatibility (y a)

def definable_polynomial_specialization_bound : Prop := derivation_tower_condition_1 fun Γ ι _ _ => ∀ (E b n : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (F : ∀ a, MvPolynomial (Fin (n a)) ℂ),
  GeometricallyPrimeLinearPresentation Γ E → GeometricallyPrimeLinearPresentation Γ b → GeometricallyPrimeLinearPresentation Γ n → complex_coordinate_condition Γ y → complex_coordinate_families_condition Γ F → DefinableFormula Γ fun a => bounded_parameters_after_invertible_substitution (E a) (b a) (F a) (y a)

structure LevelDisplacementHypotheses : Prop where
  entry_condition : NormalLevelSubgroup → laurent_arithmetic_geometry_condition
  has_maximal_galois_displacement : NormalLevelSubgroup → laurent_arithmetic_geometry_condition → parametric_polynomial_definability
  weighted_value_condition : NormalLevelSubgroup → laurent_arithmetic_geometry_condition → local_period_chart_definability
  galois_extension_condition_3 : NormalLevelSubgroup → laurent_arithmetic_geometry_condition → parametric_polynomial_definability → auxiliary_polynomial_bounds_definable
  CoordinateDifferentiation : NormalLevelSubgroup → laurent_arithmetic_geometry_condition → parametric_polynomial_definability → local_period_chart_definability → auxiliary_polynomial_bounds_definable → definable_bounded_parameter_condition
  ContinuousDerivatives_1 : NormalLevelSubgroup → laurent_arithmetic_geometry_condition → weighted_eval_and_operator_definability
  IntegralSpecialization_1 : NormalLevelSubgroup → laurent_arithmetic_geometry_condition → substitution_and_coefficient_derivation_laws → parametric_polynomial_definability → definable_bounded_parameter_condition → definable_polynomial_specialization_bound
  RecursiveMeasure : polynomial_relation_condition_18 → NormalLevelSubgroup → computable_uniform_bound_condition → laurent_arithmetic_geometry_condition → weighted_eval_and_operator_definability → definable_polynomial_specialization_bound → MonotoneChainCompleteness → polynomial_degree_condition

theorem arithmetic_growth_of_auxiliary_bounds (eta_100 : polynomial_relation_condition_18) (k : NormalLevelSubgroup) (s : computable_uniform_bound_condition) (q : LevelDisplacementHypotheses) (l : ConductorLevelReduction) (ce : CoreHypotheses) (ch : primitive_recursive_relation_height_bound) (group_action_of_lie_data : PointSubgroupData)
    (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) (gi : valuation_restriction_condition_88) (eval_product_coeff_relation : arithmetic_action_intermediate_valuation) (rel_index_eq_map_mul_ker : polynomial_size_local_condition) (sh : polynomial_size_dedekind_prime_condition) (integral_field_realization_norm_of_coords : homogeneous_polynomial_valuation_tests) (total_degree_aeval_le_sq : dedekind_extension_property)
    (ta : dedekind_arithmetic_condition_35) : shafarevich_finiteness_condition_2 ∧ shafarevich_finiteness_2 ∧ Szpiro_1 ∧ Count_1 :=
  have m := q.entry_condition k
  have v := q.has_maximal_galois_displacement k m
  have sz := l.card_common_zeros_le_of_not_dvd l.C1
  have matrix_transform_bound_mono_1 := q.RecursiveMeasure eta_100 k s m (q.ContinuousDerivatives_1 k m) (q.IntegralSpecialization_1 k m exists_subst_hom_preserving_constant v (q.CoordinateDifferentiation k m v (q.weighted_value_condition k m) (q.galois_extension_condition_3 k m v)))
    (l.curve_critical_locus_bound exists_subst_hom_preserving_constant group_action_of_lie_data sz l.vanishing_of_many_curve_points_2 (l.degree_bound_of_mem_box_1 sz (l.curve_point_bound_3 l.C1) ce) l.exists_small_irreducible_factor_set_1)
  have el := l.D2 l.C0 l.D1
  have ge := l.intermediate_field_property_2 l.C0 l.padic_field_derivation exists_subst_hom_preserving_constant sh l.vanishing_of_many_curve_points_2 l.exists_small_irreducible_factor_set_1 matrix_transform_bound_mono_1 ch el (l.number_field_extension_property exists_subst_hom_preserving_constant gi l.exists_small_irreducible_factor_set_1) (l.PolynomialDifferentials_2 l.C0 l.padic_field_derivation l.C1)
  have matrix_submodule_bound_combined := l.complex_submonoid l.C0 l.padic_field_derivation el exists_subst_hom_preserving_constant rel_index_eq_map_mul_ker
  have valuation_of_lie_reduction_1 := l.ValuationRing_1 l.C0 exists_subst_hom_preserving_constant
  have polynomial_criterion_of_valuation_reduction := l.ExtensionMatrix
  have map_tensor_action_1 := l.LocalHeight_1 l.C0 l.padic_field_derivation exists_subst_hom_preserving_constant rel_index_eq_map_mul_ker sh matrix_submodule_bound_combined integral_field_realization_norm_of_coords valuation_of_lie_reduction_1 (l.NumberFieldPlaces_2 l.C0 l.padic_field_derivation rel_index_eq_map_mul_ker polynomial_criterion_of_valuation_reduction total_degree_aeval_le_sq ta) ge
  have sp := l.computation_eq_1 l.C0 l.padic_field_derivation eval_product_coeff_relation exists_subst_hom_preserving_constant gi rel_index_eq_map_mul_ker sh (l.number_field_integer_eq l.C0 l.padic_field_derivation) map_tensor_action_1
  ⟨l.ideal_norm_property l.C0 l.padic_field_derivation exists_subst_hom_preserving_constant rel_index_eq_map_mul_ker sh map_tensor_action_1, l.arithmetic_polynomial_eq l.C0 l.padic_field_derivation exists_subst_hom_preserving_constant rel_index_eq_map_mul_ker matrix_submodule_bound_combined integral_field_realization_norm_of_coords valuation_of_lie_reduction_1 polynomial_criterion_of_valuation_reduction map_tensor_action_1, sp, l.FinitePolynomialBoxes l.C0 (l.ArithmeticIntegers sh) sp⟩

end SmoothHypersurfaces_1.EffectiveForm_1
