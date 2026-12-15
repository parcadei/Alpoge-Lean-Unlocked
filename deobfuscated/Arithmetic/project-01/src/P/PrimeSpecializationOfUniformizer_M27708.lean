import P.InseparableResidueComparison_M45289
import P.PrimeIdealMatrixLift_M28844

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.E
open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1.EffectiveForm_1 SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20 PolynomialMatrices_5

theorem h_loc_12501.prime_specialization_of_uniformizer (K : NormalLevelSubgroup) (complex_differentiable_iff_antilinear_zero : parametric_polynomial_definability) (matrix_coordinate_polynomial_of_nondegenerate : mv_polynomial_relation_hypothesis) (pl : lattice_condition) {Γ : BoundedCoefficientFamily} {s N T p e : Γ.α → ℕ} {F : ∀ a, matrix_coordinate_polynomial (s a) (N a) ℂ}
    {y : ∀ a, Fin (T a) → ℂ} {w : ∀ a, Fin (p a) → ℂ} (hs : GeometricallyPrimeLinearPresentation Γ s) (hN : GeometricallyPrimeLinearPresentation Γ N) (hT : GeometricallyPrimeLinearPresentation Γ T) (hp : GeometricallyPrimeLinearPresentation Γ p) (he : GeometricallyPrimeLinearPresentation Γ e)
    (hF : complex_coordinate_families_condition Γ F) (hy : complex_coordinate_condition Γ y) (hw : complex_coordinate_condition Γ w) : DefinableFormula Γ fun a => ∃ g g' : Fin (N a) → Fin (N a) → ℂ,
      Matrix.of g * Matrix.of g' = 1 ∧ (∀ i j, NaturalScalarFamilyCondition (e a) (y a) (g i j)) ∧
        ∀ α, (matrix_action_on_polynomial g (F a)).coeff α ∈ {t | NaturalScalarFamilyCondition (e a) (w a) t} := by
  have t := analytic_relation_fraction K hN
  refine summand_witt_lift K t t fun Δ σ μ g hg => summand_witt_lift K (self_adjoint_lie_projection_reindex K μ t :) (self_adjoint_lie_projection_reindex K μ t :) fun Θ τ μ' g' hg' => ?_
  have M := exists_computable_bound K μ μ'
  have a1 := definable_matrix_mul_eq_one K (self_adjoint_lie_projection_reindex K M t :) (g := fun b => Matrix.of (g (τ b))) (g' := fun b => Matrix.of (g' b)) (coordinate_condition_comp K μ' hg :) hg'
  have int_109 : PolynomialExpressionBound Δ fun b => {t | NaturalScalarFamilyCondition (e (σ b)) (w (σ b)) t} := rational_box_approximation_of_definable_1 K (Z := fun b => {t | NaturalScalarFamilyCondition (e (σ b)) (w (σ b)) t})
    fun Ξ ρ μ'' c hc => ((complex_differentiable_iff_antilinear_zero Ξ _ (self_adjoint_lie_projection_reindex K (exists_computable_bound K μ μ'' :) (analytic_relation_fraction K hp) :) _ _ c (mul_le_small_rpow K (exists_computable_bound K μ μ'' :) he :) (coordinate_condition_comp K (exists_computable_bound K μ μ'' :) hw :) hc).2.2 :)
  have a3 := ((matrix_coordinate_polynomial_of_nondegenerate.1 Δ _ (self_adjoint_lie_projection_reindex K μ (pri_110 K (analytic_relation_fraction K (prime_linear_presentation_add K hs (algebraic_relation_of_cofinite_specializations 1))) t) :)).2 _ _ _ int_109
    (((pl Δ _ _ (mul_le_small_rpow K μ hs :) (mul_le_small_rpow K μ hN :)).2 _ (coordinate_components_invariant_1 K μ hF :)).1 g hg).1 (mul_le_small_rpow K μ he :)).1
  have a2 : DefinableFormula Δ fun b => ∀ i j, NaturalScalarFamilyCondition (e (σ b)) (y (σ b)) (g b i j) := by
    refine definable_formula_forall_of_reindex K (self_adjoint_lie_projection_reindex K μ t :) fun Ξ ρ m i hi => definable_formula_forall_of_reindex K (self_adjoint_lie_projection_reindex K (exists_computable_bound K μ m :) t :) fun Ψ π m' j hj => ?_
    have M' := exists_computable_bound K (exists_computable_bound K μ m :) m'
    exact ((complex_differentiable_iff_antilinear_zero Ψ _ (self_adjoint_lie_projection_reindex K M' (analytic_relation_fraction K hT) :) _ _ _ (mul_le_small_rpow K M' he :) (coordinate_condition_comp K M' hy :) (e2 K (exists_computable_bound K m m' :) hg (map_polynomial_coefficients_2 K m' hi :) hj :)).2.2 :)
  exact (ana_103 K a1 (graded_generator_bound K μ' (ana_103 K a2 a3) :) :)

theorem finite_condition_of_effective_level_1 : EffectiveLevelHypotheses → mv_polynomial_relation_hypothesis → mv_polynomial_data_condition → lattice_condition → definable_translated_frame :=
  fun f matrix_coordinate_polynomial_of_nondegenerate _ pl Γ _ _ hs hN _ _ _ _ _ hT hk hG hy _ _ _ hp hw =>
    (h_loc_12501.prime_specialization_of_uniformizer f.toNormalLevelSubgroup f.polynomial_composition_condition matrix_coordinate_polynomial_of_nondegenerate pl hs hN hT hp hk ((pl Γ _ _ hs hN).1 _ hG) hy hw :)

end ProjectiveVarieties_1.E
