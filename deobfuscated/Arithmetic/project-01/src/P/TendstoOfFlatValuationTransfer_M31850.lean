import P.InseparableResidueComparison_M45289
import P.PrimeIdealMatrixLift_M28844

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.E
open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20
namespace PolynomialMatrices_5

variable (K : NormalLevelSubgroup) (matrix_coordinate_polynomial_of_nondegenerate : mv_polynomial_relation_hypothesis) (pf : mv_polynomial_data_condition) (pl : lattice_condition) {Γ : BoundedCoefficientFamily} {s N c e : Γ.α → ℕ} {Z : Γ.α → Set ℂ}
  {F : ∀ a, matrix_coordinate_polynomial (s a) (N a) ℂ} {z : ∀ a, Fin (e a) → RelationTerm (s a) (N a) → ℂ} {m : ∀ a, Fin (N a) × Fin (N a) → Fin (e a) → ℂ}
  (hs : GeometricallyPrimeLinearPresentation Γ s) (hN : GeometricallyPrimeLinearPresentation Γ N) (he : GeometricallyPrimeLinearPresentation Γ e)
include K hs hN

theorem relation_term_self_adjoint_projection : SelfAdjointLieProjection Γ fun a => RelationTerm (s a) (N a) := pri_110 K (analytic_relation_fraction K (prime_linear_presentation_add K hs (algebraic_relation_of_cofinite_specializations 1))) (analytic_relation_fraction K hN)

include he

theorem tendsto_of_flat_valuation_transfer (int_109 : PolynomialExpressionBound Γ Z) (hz : complex_coordinate_condition Γ fun a (u : Fin (e a) × RelationTerm (s a) (N a)) => z a u.1 u.2)
    (hm : complex_coordinate_condition Γ fun a (u : (Fin (N a) × Fin (N a)) × Fin (e a)) => m a u.1 u.2) :
    DefinableFormula Γ fun a => ∀ t, (∀ q, z a t q ∈ Z a) ∧ ∀ u, m a u t ∈ Z a := by
  refine definable_formula_forall_of_reindex K (analytic_relation_fraction K he) fun Δ σ μ t ht => ana_103 K (definable_formula_forall_of_reindex K (self_adjoint_lie_projection_reindex K μ (relation_term_self_adjoint_projection K hs hN) :) fun Θ τ μ' q hq => ?_)
    (definable_formula_forall_of_reindex K (self_adjoint_lie_projection_reindex K μ (pri_110 K (analytic_relation_fraction K hN) (analytic_relation_fraction K hN)) :) fun Θ τ μ' u hu => ?_)
  · exact (prime_ideal_matrix_lift K (exists_computable_bound K μ μ' :) int_109 (e2 K (exists_computable_bound K μ μ' :) hz (map_polynomial_coefficients_2 K μ' ht :) hq :) :)
  · exact (prime_ideal_matrix_lift K (exists_computable_bound K μ μ' :) int_109 (e2 K (exists_computable_bound K μ μ' :) hm hu (map_polynomial_coefficients_2 K μ' ht :) :) :)

include pf pl

theorem exists_rescaled_parameter_bounds (hF : complex_coordinate_families_condition Γ F) (hz : complex_coordinate_condition Γ fun a (u : Fin (e a) × RelationTerm (s a) (N a)) => z a u.1 u.2)
    (hm : complex_coordinate_condition Γ fun a (u : (Fin (N a) × Fin (N a)) × Fin (e a)) => m a u.1 u.2) :
    DefinableFormula Γ fun a => ∀ (Y : Fin (N a) → Fin (N a) → ℂ) u, ∑ t, m a u t * eval (z a t) (transform_matrix_polynomial Y (F a)) = Y u.1 u.2 := by
  refine valuation_matrix_aeval K (analytic_relation_fraction K hN) (analytic_relation_fraction K hN) fun Δ σ μ Y hY => definable_formula_forall_of_reindex K (self_adjoint_lie_projection_reindex K μ (pri_110 K (analytic_relation_fraction K hN) (analytic_relation_fraction K hN)) :) fun Θ τ μ' u hu => ?_
  have hA := (((pl Δ _ _ (mul_le_small_rpow K μ hs :) (mul_le_small_rpow K μ hN :)).2 _ (coordinate_components_invariant_1 K μ hF :)).1 Y hY).2
  have M := exists_computable_bound K μ μ'
  refine eq K (is_term_fintype_sum K (self_adjoint_lie_projection_reindex K M (analytic_relation_fraction K he) :) fun Ξ ρ μ'' t ht => ?_) (is_term_of_coordinate_selection K μ' hY hu :)
  have M' := exists_computable_bound K M μ''
  have hA' := coordinate_components_invariant_1 K (exists_computable_bound K μ' μ'' :) hA
  exact (exists_bounded_conjugate_cocharacter K (e2 K M' hm (map_polynomial_coefficients_2 K μ'' hu :) ht :)
    (((pf.1 Ξ _ (self_adjoint_lie_projection_reindex K M' (relation_term_self_adjoint_projection K hs hN) :)).2.2.1 _ _ hA' hA').2.2.2.2 _ (row K M' hz ht :)) :)

include matrix_coordinate_polynomial_of_nondegenerate

theorem prime_power_modulus_comparison (hc : GeometricallyPrimeLinearPresentation Γ c) (int_109 : PolynomialExpressionBound Γ Z) (hF : complex_coordinate_families_condition Γ F) (hz : complex_coordinate_condition Γ fun a (u : Fin (e a) × RelationTerm (s a) (N a)) => z a u.1 u.2)
    {l : ∀ a, Fin (N a)} (hl : IsHypersurfacePresentation Γ l) :
    DefinableFormula Γ fun a => point_lies_in_open (Z a) (e a) (exists_character_of_lie_compatibility (c a) fun t => slice_intersection_dimension_bound (F a) (z a t)) (X (l a) ^ e a) := by
  have hG : InseparableResidueComparison Γ fun a t => slice_intersection_dimension_bound (F a) (z a t) := exists_integral_regular_representation K (G := fun a t => slice_intersection_dimension_bound (F a) (z a t)) fun Δ σ μ t ht =>
    (((pl Δ _ _ (mul_le_small_rpow K μ hs :) (mul_le_small_rpow K μ hN :)).2 _ (coordinate_components_invariant_1 K μ hF :)).2.1 _ (row K μ hz ht :) :)
  have hX := (pf.1 Γ _ (analytic_relation_fraction K hN)).1 l hl
  exact (matrix_coordinate_polynomial_of_nondegenerate.2.1 Γ _ (self_adjoint_lie_projection_sum K (analytic_relation_fraction K he) (pri_110 K (projection_option_family K (analytic_relation_fraction K he) hc) (projection_option_family K (analytic_relation_fraction K hN) hc))) N _ hN
    ((pf.2 Γ _ (analytic_relation_fraction K he) N _ hN hG).2 c hc) Z e _ int_109 he (((pf.1 Γ _ (analytic_relation_fraction K hN)).2.2.1 _ _ hX hX).2.2.2.1 e he) :)

theorem lie_word_functional_of_index_bounds (hc : GeometricallyPrimeLinearPresentation Γ c) (int_109 : PolynomialExpressionBound Γ Z) (hF : complex_coordinate_families_condition Γ F) : DefinableFormula Γ fun a => coordinate_polynomial_bound (Z a) (c a) (e a) (F a) := by
  unfold coordinate_polynomial_bound
  refine ana_103 K ((matrix_coordinate_polynomial_of_nondegenerate.1 Γ _ (relation_term_self_adjoint_projection K hs hN)).2 Z F e int_109 hF he).1 (summand_witt_lift K (relation_term_self_adjoint_projection K hs hN) (analytic_relation_fraction K he) fun Δ σ μ z hz =>
    summand_witt_lift K (self_adjoint_lie_projection_reindex K μ (analytic_relation_fraction K he) :) (self_adjoint_lie_projection_reindex K μ (pri_110 K (analytic_relation_fraction K hN) (analytic_relation_fraction K hN)) :) fun Θ τ μ' m hm => ?_)
  have M := exists_computable_bound K μ μ'
  have hz' := coordinate_condition_comp K μ' hz
  have a1 := tendsto_of_flat_valuation_transfer K (z := fun b => z (τ b)) (Z := fun b => Z (σ (τ b))) (mul_le_small_rpow K M hs :) (mul_le_small_rpow K M hN :) (mul_le_small_rpow K M he :) (pS K M int_109 :) hz' hm
  have a2 := exists_rescaled_parameter_bounds K pf pl (z := fun b => z (τ b)) (mul_le_small_rpow K M hs :) (mul_le_small_rpow K M hN :) (mul_le_small_rpow K M he :) (coordinate_components_invariant_1 K M hF :) hz' hm
  refine ana_103 K a1 (ana_103 K a2 (definable_formula_forall_of_reindex K (self_adjoint_lie_projection_reindex K M (analytic_relation_fraction K hN) :) fun Ξ ρ μ'' l hl => ?_))
  have M' := exists_computable_bound K M μ''
  exact (prime_power_modulus_comparison K matrix_coordinate_polynomial_of_nondegenerate pf pl (z := fun b => z (τ (ρ b))) (Z := fun b => Z (σ (τ (ρ b)))) (mul_le_small_rpow K M' hs :) (mul_le_small_rpow K M' hN :) (mul_le_small_rpow K M' he :)
    (mul_le_small_rpow K M' hc :) (pS K M' int_109 :) (coordinate_components_invariant_1 K M' hF :) (coordinate_condition_comp K μ'' hz' :) hl :)

end PolynomialMatrices_5

theorem polynomial_bound_of_finite_matrix : EffectiveLevelHypotheses → mv_polynomial_relation_hypothesis → mv_polynomial_data_condition → lattice_condition → definable_coordinate_polynomial_bound :=
  fun f matrix_coordinate_polynomial_of_nondegenerate pf pl Γ _ _ hs hN _ _ _ _ he hT hk hG hy _ =>
    (PolynomialMatrices_5.lie_word_functional_of_index_bounds f.toNormalLevelSubgroup matrix_coordinate_polynomial_of_nondegenerate pf pl hs hN he hk ((matrix_coordinate_polynomial_of_nondegenerate.1 Γ _ (analytic_relation_fraction f.toNormalLevelSubgroup hT)).1 _ hy) ((pl Γ _ _ hs hN).1 _ hG) :)

end ProjectiveVarieties_1.E
