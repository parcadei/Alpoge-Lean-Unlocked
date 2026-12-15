module
public import P.Value_M25834
public import P.PolynomialSizeBounds_M51912

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel

def ded_100 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K],
  (∀ O : poi_100 F K, ∃ φ : O.1 →+* F, (∀ f : O.1, φ f = value_1 O f) ∧ (∀ c : F, value_1 O (algebraMap F K c) = c) ∧
    ∀ f, value_1 O f ≠ 0 → f⁻¹ ∈ O.1) ∧
  ∀ t : K, Transcendental F t → FiniteDimensional F⟮t⟯ K → ∀ c : F,
    {O : poi_100 F K | value_1 O t = c}.encard ≤ (2 * finrank F⟮t⟯ K : ℕ)

def curve_model_descent_with_point_lifting (G : ℕ → ℕ) : Prop := ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F]
  [Algebra F₀ F] [Field K] [Algebra F K] (P : F₀[X][X]) (t y : K) (g : ℕ), IsCurveFunctionField F K → DegreeLe_1 P g →
    IntegralProjectiveFamily (P.map (mapRingHom (algebraMap F₀ F))) t y →
      ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra F₀ K₀) (t₀ y₀ : K₀) (B : Set (poi_100 F K)), IsCurveFunctionField F₀ K₀ ∧
        IntegralProjectiveFamily P t₀ y₀ ∧ prime_matrix_condition_of_siegel_geometry F₀ K₀ = prime_matrix_condition_of_siegel_geometry F K ∧ B.encard ≤ G g ∧
        (∀ (P' : F₀[X][X]) (t' y' : K₀), IntegralProjectiveFamily P' t' y' →
          ∃ t'' y'' : K, IntegralProjectiveFamily (P'.map (mapRingHom (algebraMap F₀ F))) t'' y'') ∧
        ∀ O ∉ B, ∀ a b : F₀, algebraMap F₀ F a = value_1 O t → algebraMap F₀ F b = value_1 O y →
          ∃ h_loc_21430 : poi_100 F₀ K₀, value_1 h_loc_21430 t₀ = a ∧ value_1 h_loc_21430 y₀ = b

def window_growth_condition (G : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (P : k[X][X])
  (t y : K) (n : ℕ), IsCurveFunctionField k K → IntegralProjectiveFamily P t y → DegreeLe_1 P n →
    (P.IsPrimitive → {p : k × k | P.evalEval p.1 p.2 = 0}.encard ≤ (poi_100 k K).encard + G n) ∧ prime_matrix_condition_of_siegel_geometry k K ≤ G n

def field_extension_growth_condition (G : ℕ → ℕ) : Prop := ∀ (L : Type) [Field L] [CharZero L] (g : ℕ),
  let A : ℕ → PowerSeries L → Prop := fun n f => ∃ W : L[X][X], W ≠ 0 ∧ DegreeLe_1 W n ∧
    W.eval₂ (Polynomial.coeToPowerSeries.ringHom) f = 0
  (∀ f, A g f → PowerSeries.X ^ (g + 1) ∣ f → f = 0) ∧ (∀ f, A g f → A (G g) (PowerSeries.derivativeFun f)) ∧
    ∀ (n : ℕ) (a : Fin n → PowerSeries L) (W : Polynomial (MvPolynomial (Fin n) L)) (f : PowerSeries L), n ≤ g →
      (∀ i, A g (a i)) → W.natDegree ≤ g → (∀ j, (W.coeff j).totalDegree ≤ g) →
      W.map (MvPolynomial.aeval a : MvPolynomial (Fin n) L →ₐ[L] PowerSeries L).toRingHom ≠ 0 →
      W.eval₂ (MvPolynomial.aeval a : MvPolynomial (Fin n) L →ₐ[L] PowerSeries L).toRingHom f = 0 → A (G g) f

def padic_extension_property : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : Med_100 k K) (ι : Type)
  [DecidableEq ι] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)) (Y : GermEmbedding P) (e : ℕ), ∃ Φ : Curves_1.DifferentialMatrixModel Y e, ∀ p a b,
    Φ.exists_local_integral_matrix (Y.kernel p) a b =
      (∑ l, P.x p (𝓑.dual l) * algebraMap k P.L ((𝓑.table l b a).eval (e : k))) / ((e : P.L) - P.x p 𝓑.t)

def relative_degree_bound_condition : Prop := valuation_absolute_value_comparison_1 → reduced_period_basis_and_differential_laws → BoundedCurveFrames genus_bound_1
def relative_height_bound_condition : Prop := ded_100 → bombieri_lang_height_conjecture_1 → ∀ G G', Lift G G' → quot_of_size_height_bound G → chart_representation_and_extension_laws G'
def theta_field_bound : Prop := iterate_and_jump_growth_laws → absolute_value_valuation_compatibility_5 → dedekind_extension_property → reduced_period_basis_and_differential_laws → bombieri_lang_height_conjecture_1 → ∀ G G', theta_locus_at 1 G G' →
  quot_of_size_height_bound G → chart_representation_and_extension_laws G → reduced_model_with_bounded_coordinates G'
def number_field_polynomial_condition_21 : Prop := ded_100 → reduced_period_basis_and_differential_laws → bombieri_lang_height_conjecture_1 → ∀ G G', Lift G G' → quot_of_size_height_bound G → chart_representation_and_extension_laws G →
  absolute_value_bound_condition_5 G'
def relative_basis_condition_1 : Prop := ded_100 → absolute_value_bound_4
def relative_trace_condition_2 : Prop := ∀ G G', Lift G G' → field_extension_growth_condition G'
def intermediate_field_condition_4 : Prop := pade_approximation_of_vanishing_hankel_dets → bombieri_lang_height_hypothesis.absolute_value_bound_condition_2 → reduced_period_basis_and_differential_laws → valuation_normalization_3 → ded_100 →
  ∀ G G', Lift G G' → chart_representation_and_extension_laws G → field_extension_growth_condition G → absolute_height_condition G'
def intermediate_field_height_condition : Prop := iterate_and_jump_growth_laws → ded_100 → ∀ G G', theta_locus_at 1 G G' → quot_of_size_height_bound G → chart_representation_and_extension_laws G → global_height_bound G'
def relative_discriminant_condition : Prop := valuation_comparison_condition_5 → partial_derivation_extension → absolute_value_bound_4 → invariant_set_absolute_valuation_condition → field_of_definition_condition_1 → padic_extension_property →
  power_series_congruence_witness_spec → field_polynomial_specialization → valuation_normalization_3 → weighted_filtration_polynomial_system_condition → weighted_polynomial_filtration_extension → truncation_filtration_criterion →
    ∀ G G', Lift G G' → chart_representation_and_extension_laws G → filtered_series_congruence_spec G → monomial_coeff_membership_condition G'
def relative_integrality_condition : Prop := iterate_and_jump_growth_laws → ded_100 → absolute_value_bound_4 → bombieri_lang_height_conjecture_1 → ∀ G G', theta_locus_at 1 G G' → chart_representation_and_extension_laws G →
  coordinate_height_estimate_condition G'
def extension_of_number_fields_condition : Prop := iterate_and_jump_growth_laws → ded_100 → valuation_comparison_condition_5 → absolute_value_bound_4 → valuation_normalization_3 → reduced_period_basis_and_differential_laws → absolute_value_valuation_compatibility_13 →
  absolute_height_condition_2 → weighted_filtration_polynomial_system_condition → weighted_polynomial_filtration_extension → bombieri_lang_height_conjecture_1 → ∀ G G', theta_locus_at 1 G G' → chart_representation_and_extension_laws G → absolute_value_bound_condition_5 G →
    absolute_height_condition G → global_height_bound G → monomial_coeff_membership_condition G → growth_window_condition G → place_comparison_condition_1 G'
def relative_generator_condition : Prop := ded_100 → reduced_period_basis_and_differential_laws → BoundedCurveFrames genus_bound_1 → ∀ G G', Lift G G' → quot_of_size_height_bound G →
  absolute_value_property G'
def log_bound_of_integrality : Prop := ded_100 → reduced_period_basis_and_differential_laws → valuation_comparison_condition_5 → ∀ G G', Lift G G' → chart_representation_and_extension_laws G → reduced_model_with_bounded_coordinates G →
  absolute_value_bound_condition_5 G → coordinate_height_estimate_condition G → exceptional_height_cardinality_bound G'
def relative_embedding_condition : Prop := ded_100 → reduced_period_basis_and_differential_laws → valuation_comparison_condition_5 → ∀ G G', Lift G G' → chart_representation_and_extension_laws G → reduced_model_with_bounded_coordinates G →
  coordinate_height_estimate_condition G → place_comparison_condition_1 G → absolute_value_property G → number_field_norm_condition G'
def relative_norm_condition : Prop := ded_100 → projective_family_specialization_obstruction → genus_preservation_under_specialization → specialized_function_field_model_transfer → ∀ G G', Lift G G' → curve_model_descent_with_point_lifting G'
def relative_extension_condition : Prop := dedekind_extension_property → ∀ G G', Lift G G' → window_growth_condition G'
def logarithmic_bound_lifting : Prop := exponent_growth_condition genus_bound_1 → ∀ G G', Lift G G' → exceptional_height_cardinality_bound G → number_field_norm_condition G →
  linear_ideal_degree_growth_condition G → intermediate_field_height_bound_spec G'
def growth_condition_of_dedekind_bounds : Prop := ded_100 → exponent_growth_condition genus_bound_1 → LocalHeightEstimates → ∀ G G', Lift G G' →
  field_growth_function_condition G → curve_model_descent_with_point_lifting G → exceptional_height_cardinality_bound G → number_field_norm_condition G → degree_bound_condition_1 G → unary_growth_condition_1 G'
def relative_dimension_condition_1 : Prop := ∀ G G', Lift G G' → window_growth_condition G → unary_growth_condition_1 G → nat_function_growth_condition_2 G'

end Corollaries_1.Curves_1
