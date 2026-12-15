import P.InseparableResidueComparison_M45289
import P.HomogeneousSystemOfIntegralExtension_M79864

set_option autoImplicit false
namespace ProjectiveVarieties_1.E
open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20 analytic_mv_polynomial_condition_2

theorem h_arg_12202.den (K : NormalLevelSubgroup) (val : EffectiveForm_1.parametric_polynomial_definability) (pro_100 : polynomial_degree_hypothesis_4) {Γ : BoundedCoefficientFamily} (D : Γ.α → ModularDivisibilityData) {k : Γ.α → ℕ} {u : Γ.α → ℂ} (hs : GeometricallyPrimeLinearPresentation Γ fun z => (D z).s) (hN : GeometricallyPrimeLinearPresentation Γ fun z => (D z).N)
    (hn : GeometricallyPrimeLinearPresentation Γ fun z => (D z).n) (ha : GeometricallyPrimeLinearPresentation Γ fun z => (D z).a) (hb : GeometricallyPrimeLinearPresentation Γ fun z => (D z).b) (hT : GeometricallyPrimeLinearPresentation Γ fun z => (D z).T) (hk : GeometricallyPrimeLinearPresentation Γ k) (hG : InseparableResidueComparison Γ fun z => (D z).G)
    (hy : complex_coordinate_condition Γ fun z => (D z).y) (hu : IsTerm Γ u) : DefinableFormula Γ fun z => u z ≠ 0 ∧ EffectiveForm_1.Val (k z) (D z).y (u z) ∧
      (∃ e' ≤ k z, ∃ γ, witt_lift_polynomial_map_filtration_condition {t | EffectiveForm_1.Val (k z) (D z).y (u z * t)} (D z).n (D z).a (D z).b (k z) e' (D z).G γ) ∧ has_right_inverse_common_zero_rows {t | EffectiveForm_1.Val (k z) (D z).y (u z * t)} (k z) (D z).G := by
  have J := analytic_relation_fraction K (exists_bounded_homogeneous_matrix K hs)
  have T := analytic_relation_fraction K hT
  have w := stable_under_fiber_extension K Γ fun _ => Unit
  have int_109 : PolynomialExpressionBound Γ fun z => {t | EffectiveForm_1.Val (k z) (D z).y (u z * t)} :=
    (val _ _ (self_adjoint_lie_projection_reindex K w T) (fun z => k z.1) (fun z => (D z.1).y) (fun z => u z.1 * z.2 ()) (mul_le_small_rpow K w hk) (coordinate_condition_comp K w hy :) (exists_bounded_conjugate_cocharacter K (matrix_tuple_value K w hu) (relation_term_value K Γ))).1
  obtain ⟨Z, e⟩ : ∃ Z : Γ.α → Set ℂ, ∀ z, {t | EffectiveForm_1.Val (k z) (D z).y (u z * t)} = Z z := ⟨_, fun _ => rfl⟩
  simp only [e] at int_109 ⊢
  have h1 := (val Γ _ T k (fun z => (D z).y) u hk hy hu).1
  have h2 := definable_bounded_exists K hk (Φ := fun z e' => ∃ γ, witt_lift_polynomial_map_filtration_condition (Z z) (D z).n (D z).a (D z).b (k z) e' (D z).G γ) fun Δ σ m e' he =>
    pro_100 Δ _ (self_adjoint_lie_projection_reindex K m J) _ (fun b => (D (σ b)).G) (mul_le_small_rpow K m hN) (coordinate_field_condition_reindex_sigma K (fun z => (D z).G) m hG) (fun b => Z (σ b)) _ _ _ _ _ (pS K m int_109 :) (mul_le_small_rpow K m hn) (mul_le_small_rpow K m ha) (mul_le_small_rpow K m hb) (mul_le_small_rpow K m hk) he
  have h3 := homogeneous_system_of_integral_extension K J hN (fun z => (D z).G) hG (fun z t => Mat_100 (Z z) (k z) t) fun Δ σ m t ht => compare_compatible_matrix_images K (Z := fun b => Z (σ b)) (pS K m int_109 :) (mul_le_small_rpow K m hk) ht
  exact (ana_103 K (degree_sum_le_cubic_bound K hu) (ana_103 K h1 (ana_103 K h2 h3)) :)

theorem dedekind_polynomial_of_degree_conditions : EffectiveLevelHypotheses → mv_polynomial_relation_hypothesis → mv_polynomial_data_condition → translated_threshold_family_definable → polynomial_degree_hypothesis_4 → modular_divisibility_predicate_condition modular_divisibility_pair_condition := by
  intro f mem _ exists_iterate_stable_prime_subset pro_100 Γ D k hs hN hn hd ha hb he hT hk hG hy hg E _
  have K := f.toNormalLevelSubgroup
  have h1 := exists_iterate_stable_prime_subset Γ D k hs hN hn hd ha hb he hT hk hG hy hg
  have en := (mem.1 Γ _ (analytic_relation_fraction K hT)).1 (fun z => (D z).y) hy
  have h2 := definable_formula_forall_of_reindex K (analytic_relation_fraction K (exists_bounded_homogeneous_matrix K hs)) (Φ := fun z j => GeneratedFunctionAlgebra (exists_uniform_residue_bound (D z).y) (D z).d ((D z).G j)) fun Θ τ m j hj =>
    ((mem.1 Θ _ (self_adjoint_lie_projection_reindex K m (analytic_relation_fraction K hN))).2 (fun b => exists_uniform_residue_bound (D (τ b)).y) _ _ (pS K m en :) (coordinate_field_condition_reindex K (fun z => (D z).G) m hG hj) (mul_le_small_rpow K m hd)).2.1
  have h3 := definable_exists_of_reindexing K (Φ := fun z u => u ≠ 0 ∧ EffectiveForm_1.Val (k z) (D z).y u ∧ (∃ e' ≤ k z, ∃ γ, witt_lift_polynomial_map_filtration_condition {t | EffectiveForm_1.Val (k z) (D z).y (u * t)} (D z).n (D z).a (D z).b (k z) e' (D z).G γ) ∧
    has_right_inverse_common_zero_rows {t | EffectiveForm_1.Val (k z) (D z).y (u * t)} (k z) (D z).G) fun Δ σ m u hu => h_arg_12202.den K f.polynomial_composition_condition pro_100 (fun b => D (σ b)) (mul_le_small_rpow K m hs :) (mul_le_small_rpow K m hN :) (mul_le_small_rpow K m hn :) (mul_le_small_rpow K m ha :) (mul_le_small_rpow K m hb :)
      (mul_le_small_rpow K m hT :) (mul_le_small_rpow K m hk) (coordinate_field_condition_reindex_sigma K (fun z => (D z).G) m hG) (coordinate_condition_comp K m hy :) hu
  exact (res_100 K h1 (res_100 K h2 h3) :)
end ProjectiveVarieties_1.E
