module
public import P.BoundedIntegralPolynomialData_M76093
public import P.PadicCoordinateEval_M43401
public import P.InvariantFamilyPolynomialBounds_M48614

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.FiniteIndexData
open w_arith.V.is_adapted_family (integer_log_size_infinite_place_laws witt_variable_renaming_condition bounded_common_denominator)
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData GrowthDualityHypotheses)
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open Fintype (card)

def weighted_polynomial_derivative_condition {ι : Type} (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (u : ι) (k : ℕ) (τ : ι → ℝ)
    (γ : ℝ) : Prop := ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : WittCoordinateLift p ι (PrimeLocalAnalysis.padic_matrix_set_transform p), witt_polynomial_system S D x₀ →
  ∃ P R : AnalyticCoordinateData (PrimeLocalAnalysis.padic_matrix_set_transform p) 2 ι, P ∈ weight_filtration_1 p _ _ τ γ ∧ P ∈ weight_filtration_1 p _ _ 1 k ∧ R ∈ weight_filtration_1 p _ _ 1 k ∧
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x₀ P ≠ 0 ∧ ∀ x : WittCoordinateLift p ι (PrimeLocalAnalysis.padic_matrix_set_transform p), witt_polynomial_system S D x →
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x P = (x u).coeff 0 ^ p * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x R

variable (G : ℕ → ℕ)

def norm_term_bound_of_weighted_derivatives : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : PolynomialEliminationData ι) (u : ι) (g : ℕ), 𝒟.Sized_1 g →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ (J γ : ℝ) (x : ι → 𝓞 F) (τ : ι → ℝ),
    G g * number_field_log_bound F ≤ J → ideal_point_condition (Set.range 𝒟.rel) x → aeval x 𝒟.E ≠ 0 → (∀ l, lie_hom_of_commutator (x l) ≤ τ l * J ∧ τ l ≤ g) → 0 ≤ γ →
    weighted_polynomial_derivative_condition (Set.range 𝒟.rel) 𝒟.E u g τ γ → derivation_finset_prod (Algebra.norm ℤ (x u)) < (finrank ℚ F * γ + 1 / g) * J

def norm_term_bound_of_weighted_ideal : Prop := ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (S : Set (MvPolynomial (ι ⊕ ι') ℤ))
  (u : ι) (g : ℕ), card ι + card ι' ≤ g → polynomial_set_condition g S →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ (J γ : ℝ) (x : ι → 𝓞 F) (t : ι' → F) (τ : ι → ℝ),
    G g * number_field_log_bound F ≤ J → ideal_point_condition S (Sum.elim (fun l => (x l : F)) t) → (∀ l, lie_hom_of_commutator (x l) ≤ τ l * J ∧ τ l ≤ g) → 0 ≤ γ →
    weighted_ideal_condition_1 (Ideal.span S) u g τ γ → derivation_finset_prod (Algebra.norm ℤ (x u)) < (finrank ℚ F * γ + 1 / g) * J

def polynomial_system_local_height_estimate : Prop :=
  ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι)
    (g : ℕ), card ι + card ζ + card φ ≤ g → polynomial_set_condition g S → polynomial_ideal_relation (Ideal.span S) z β g →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), G g * number_field_log_bound F ≤ J → ideal_point_condition S t →
        (∀ f i, ht (t (z f i)) ≤ g * J) → (∀ f, t (β f) ≠ 0 ∧ ht (t (β f)) ≤ g * J) →
        (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, G g * Real.log (v (t (z (a v) i))) ≤ J) →
        g * place_selection_height (fun f => t (β f)) a b < J

def arithmetic_evaluation_bound : Prop := integer_log_size_infinite_place_laws → GrowthDualityHypotheses → polynomial_section_condition → ∀ G G', Lift G G' → exists_witt_maps_with_vanishing G →
  number_field_polynomial_condition_26 G → polynomial_degree_condition_7 G → complex_coordinate_relation_1 G → polynomial_degree_condition_143 G → norm_term_bound_of_weighted_derivatives G'
def weighted_ideal_bound_of_lift : Prop := integer_log_size_infinite_place_laws → ∀ G G', Lift G G' → AuxiliaryPolynomialData G → weighted_valuation_extension_condition_1 G →
  norm_term_bound_of_weighted_derivatives G → norm_term_bound_of_weighted_ideal G'
def arithmetic_polynomial_growth_1 : Prop := integer_log_size_infinite_place_laws → GrowthDualityHypotheses → ∀ G G', Lift G G' → place_selection_height_inequality G → norm_term_bound_of_weighted_ideal G →
  polynomial_system_local_height_estimate G'
def number_field_polynomial_condition_137 : Prop := integer_log_size_infinite_place_laws → ∀ G, Num_100 G → polynomial_system_local_height_estimate G → padic_number_field_polynomial_condition

structure ModelLiftingPrinciples : Prop where
  exists_bihomogeneous_coordinates : iterate_and_jump_growth_laws
  house : integer_log_size_infinite_place_laws
  growth_duality_hypotheses_of_size_bounds : GrowthDualityHypotheses
  witt_variable_renaming_of_polynomial_bounds : witt_variable_renaming_condition
  denominator : bounded_common_denominator
  dual : exists_symplectic_action_with_shift.Core.matrix_determinant_condition
  wide : polynomial_field_of_lift_and_coset_bound
  specialize : number_field_polynomial_condition_of_lift_1
  integer_ring_data : polynomial_bounds_of_lift_and_determinant
  merge : polynomial_condition_of_effective_lift
  power : multivariate_polynomial_condition_95
  extract : multivariate_polynomial_condition
  root : homogenization_condition_1
  arithmetic_polynomial_condition_18 : polynomial_reindexing_condition
  determinant : polynomial_vanishing_of_elimination_and_factors_1
  compatibility_condition_25 : specialization_principle_2
  transfer : index_block_hypothesis
  integral_coordinate_specialization : bounded_polynomial_cover_of_lift
  step : fixed_degree_polynomial_transfer
  exists_chart_for_parameter_fiber : valuation_extension_of_tangent_integrality
  effective_form_of_lift : polynomial_growth_transfer
  projection : auxiliary_polynomial_data_of_theta_transfer
  components : polynomial_section_condition
  simple : polynomial_evaluation_condition_9
  reduced : polynomial_specialization_condition_2
  specializes_to_endomorphism_polynomial : polynomial_coefficient_bound_14
  retraction : polynomial_substitution_condition_5
  one : polynomial_expansion_property_1
  zero : bound_on_number_field_valuations
  normal : mv_polynomial_condition_2
  kill : polynomial_witness_of_weight_and_ring
  algebra : polynomial_evaluation_condition_1
  diagonal : arithmetic_evaluation_bound
  integral : weighted_ideal_bound_of_lift
  point : arithmetic_polynomial_growth_1

theorem lift_iterated_jump (exists_bihomogeneous_coordinates : iterate_and_jump_growth_laws) {G : ℕ → ℕ} (hG : Num_100 G) (i j : ℕ) :
    theta_locus_at 1 (jump_1^[i] G) (jump_1^[1 + j + i] G) ∧ Lift (jump_1^[i] G) (jump_1^[1 + j + i] G) := by
  have good : ∀ i, Num_100 (jump_1^[i] G) := fun i => by
    induction i with
    | zero => exact hG
    | succ i ih => rw [Function.iterate_succ_apply']; exact (exists_bihomogeneous_coordinates _ ih).2.2.1
  have h : theta_locus_at 1 (jump_1^[i] G) (jump_1^[1 + j + i] G) := by
    rw [Function.iterate_add_apply]
    exact (exists_bihomogeneous_coordinates _ (good i)).2.2.2.2.2.2.2.2.2.1 1 j
  exact ⟨h, ((exists_bihomogeneous_coordinates _ (good i)).2.2.2.2.2.2.2.2.2.2 0 _ h).1⟩

theorem arithmetic_bound_of_evaluation_bounds (s : ModelLiftingPrinciples) {G : ℕ → ℕ} (hG : Num_100 G) (curve_equation_bounds : faltings_coset_bound_1 G) :
    polynomial_system_local_height_estimate (jump_1^[7] G) := by
  have L := fun i j => (lift_iterated_jump s.exists_bihomogeneous_coordinates hG i j).2
  have J := fun i j => (lift_iterated_jump s.exists_bihomogeneous_coordinates hG i j).1
  have det := s.determinant s.power _ _ (L 0 0)
  have exists_spanning_field_generators := s.compatibility_condition_25 _ _ (L 0 0)
  have integral_coordinate_specialization := s.integral_coordinate_specialization _ _ (L 0 0)
  have exists_etale_chart_auxiliary := fun j => s.specializes_to_endomorphism_polynomial _ _ (L 0 j)
  have form := s.normal s.components s.root s.simple s.reduced _ _ (L 2 0) (exists_etale_chart_auxiliary 1)
    (s.one s.components _ _ (L 1 0) (exists_etale_chart_auxiliary 0)) (s.zero s.components s.power _ _ (L 1 0) (exists_etale_chart_auxiliary 0))
  have kill := s.kill s.components (s.retraction s.components) _ _ (L 3 0) (exists_etale_chart_auxiliary 2) form
  have diag := s.diagonal s.house s.growth_duality_hypotheses_of_size_bounds s.components _ _ (L 4 0) (s.wide _ _ (L 0 3) curve_equation_bounds)
    (s.specialize _ _ (L 0 3)) (exists_etale_chart_auxiliary 3) kill (s.algebra s.growth_duality_hypotheses_of_size_bounds s.components _ _ (L 0 3))
  have exists_chart_for_parameter_fiber := s.exists_chart_for_parameter_fiber s.extract _ _ (J 2 2) (s.transfer _ _ (L 1 0) det exists_spanning_field_generators) (s.step _ _ (L 1 0) det exists_spanning_field_generators integral_coordinate_specialization)
  have proj := s.projection _ _ (J 2 2)
    (s.effective_form_of_lift s.root _ _ (L 1 0) (s.arithmetic_polynomial_condition_18 s.power _ _ (L 0 0)) det exists_spanning_field_generators integral_coordinate_specialization)
  exact s.point s.house s.growth_duality_hypotheses_of_size_bounds _ _ (L 6 0)
    (s.merge s.witt_variable_renaming_of_polynomial_bounds s.denominator _ _ (L 1 4) (s.integer_ring_data s.dual _ _ (L 0 0)).1)
    (s.integral s.house _ _ (L 5 0) proj exists_chart_for_parameter_fiber diag)

end w_arith.scalar_extension_condition_1.EffectiveForm_1
