import P.InseparableResidueComparison_M45289
import P.HomogeneousSystemOfIntegralExtension_M79864

set_option autoImplicit false
namespace ProjectiveVarieties_1.E
open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20 analytic_mv_polynomial_condition_2

theorem analytic_mv_polynomial_condition_2.level_presentation_criterion (K : NormalLevelSubgroup) (mem : mv_polynomial_relation_hypothesis) (cont_diff_and_polynomial_of_linear_generators : mv_polynomial_data_condition) (analytic_germ_comparison_1 : lattice_condition) (can : polynomial_degree_condition_8) (analytic_reduction_of_algebraic_bounds : definable_polynomial_family_and_degree_bounds) {Γ : BoundedCoefficientFamily} (D : Γ.α → ModularDivisibilityData) {e : Γ.α → ℕ} (hs : GeometricallyPrimeLinearPresentation Γ fun z => (D z).s)
    (hN : GeometricallyPrimeLinearPresentation Γ fun z => (D z).N) (hn : GeometricallyPrimeLinearPresentation Γ fun z => (D z).n) (hd : GeometricallyPrimeLinearPresentation Γ fun z => (D z).d) (ha : GeometricallyPrimeLinearPresentation Γ fun z => (D z).a) (hb : GeometricallyPrimeLinearPresentation Γ fun z => (D z).b) (he : GeometricallyPrimeLinearPresentation Γ e)
    (hG : InseparableResidueComparison Γ fun z => (D z).G) : DefinableFormula Γ fun z => WeightedFiberEstimate (D z).n (D z).d (D z).a (D z).b (e z) (D z).G := by
  have J := analytic_relation_fraction K (exists_bounded_homogeneous_matrix K hs)
  have V := analytic_relation_fraction K hN
  have c := prime_linear_presentation_sub K hN (exists_bounded_homogeneous_matrix K hn)
  have s := analytic_reduction_of_algebraic_bounds Γ _ J _ (fun z => (D z).G) hN hG _ _ _ c hd he
  have h1 := ana_103 K (padic_inv_norm_le_of_dvd K (algebraic_relation_of_cofinite_specializations 1) hd) (padic_inv_norm_le_of_dvd K (exists_bounded_homogeneous_matrix K hn) hN)
  have h2 := definable_formula_forall_of_reindex K J (Φ := fun z j => ((D z).G j).IsHomogeneous (D z).d) fun Θ τ m j hj =>
    ((mem.1 Θ _ (self_adjoint_lie_projection_reindex K m V)).2 (fun _ => Set.univ) _ _ (rational_box_approximation_univ K Θ) (coordinate_field_condition_reindex K (fun z => (D z).G) m hG hj) (mul_le_small_rpow K m hd)).2.2.1
  have h3 := ((analytic_germ_comparison_1 Γ _ _ hs hN).2 _ ((analytic_germ_comparison_1 Γ _ _ hs hN).1 (fun z => (D z).G) hG)).2.2
  have sg := (cont_diff_and_polynomial_of_linear_generators.2 Γ _ J _ (fun z => (D z).G) hN hG).2 _ c
  have h4 := definable_formula_forall_of_reindex K V (Φ := fun z l => point_lies_in_open Set.univ (e z) (exists_character_of_lie_compatibility ((D z).N - ((D z).n + 1)) (D z).G) (X l ^ e z)) fun Θ τ m l hl => by
    have x := (cont_diff_and_polynomial_of_linear_generators.1 Θ _ (self_adjoint_lie_projection_reindex K m V)).1 l hl
    exact mem.2.1 Θ _ (self_adjoint_lie_projection_reindex K m (self_adjoint_lie_projection_sum K J (pri_110 K (projection_option_family K J c) (projection_option_family K V c)))) _ (fun b => exists_character_of_lie_compatibility ((D (τ b)).N - ((D (τ b)).n + 1)) (D (τ b)).G) (mul_le_small_rpow K m hN)
      (coordinate_field_condition_reindex_sigma K (fun z => exists_character_of_lie_compatibility ((D z).N - ((D z).n + 1)) (D z).G) m sg) (fun _ => Set.univ) _ _ (rational_box_approximation_univ K Θ) (mul_le_small_rpow K m he) (((cont_diff_and_polynomial_of_linear_generators.1 Θ _ (self_adjoint_lie_projection_reindex K m V)).2.2.1 _ _ x x).2.2.2.1 _ (mul_le_small_rpow K m he))
  have h5 := can Γ _ J _ (fun z => (D z).G) hN hG _ _ _ _ hn ha hb he
  exact (ana_103 K h1 (ana_103 K h2 (ana_103 K h3 (ana_103 K s.1 (ana_103 K s.2 (res_100 K h4 h5))))) :)

theorem polynomial_condition_of_matrix_bounds_1 : EffectiveLevelHypotheses → mv_polynomial_relation_hypothesis → mv_polynomial_data_condition → lattice_condition → polynomial_degree_condition_8 → definable_polynomial_family_and_degree_bounds → translated_threshold_family_definable := by
  intro f mem cont_diff_and_polynomial_of_linear_generators analytic_germ_comparison_1 can analytic_reduction_of_algebraic_bounds Γ D k hs hN hn hd ha hb _ _ hk hG _ _
  have K := f.toNormalLevelSubgroup
  exact definable_bounded_forall K hk (Φ := fun z e => WeightedFiberEstimate (D z).n (D z).d (D z).a (D z).b e (D z).G) fun Δ σ m e he => analytic_mv_polynomial_condition_2.level_presentation_criterion K mem cont_diff_and_polynomial_of_linear_generators analytic_germ_comparison_1 can analytic_reduction_of_algebraic_bounds (fun b => D (σ b)) (mul_le_small_rpow K m hs :) (mul_le_small_rpow K m hN :)
    (mul_le_small_rpow K m hn :) (mul_le_small_rpow K m hd :) (mul_le_small_rpow K m ha :) (mul_le_small_rpow K m hb :) he (coordinate_field_condition_reindex_sigma K (fun z => (D z).G) m hG)
end ProjectiveVarieties_1.E
