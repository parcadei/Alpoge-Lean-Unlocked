import P.FilteredRationalSection_M42829
import P.LargeDegreePowerBounds_M60430
import P.FgAdjoinAndIsTranscendenceBasis_M97268
import P.IsIntegralOfPrimeLocalTests_M04683
import P.BoundedAnalyticChartOfPrime_M56266
import P.NormKroneckerEqMul_M18682
import P.ExistsBoundedConjugateCocharacter_M64289
import P.AlgebraicIndependentOfAdjoinEqTop_M98444
import P.EmbeddingWeightHypotheses_M35156

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.DirectSumDecomposition
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S MvPolynomial
open ArithmeticMatrix hiding FiniteRelationWitnesses
open SiegelGeometry (WittCoordinateLift FiniteRelationWitnesses power_series_order_ideal exi_130 number_field_evaluation_estimate Sig_100 relation_witness_subsets)
open is_admissible_matrix (co theta_coordinate_value_pow_four_transform is_semisimple_ad_of_commuting local_component_lifting is_admissible_complex_matrix analytic_index_space)
open PolynomialMatrix_4 (E Le ContainsSpecialLinear_1 con_101 valuation_comparison_of_relations exists_alg_hom_of_relations)
open PolynomialMethods.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}

theorem exists_nilpotent_stabilizer (l : Sig_100 g M 𝒯) {U} (hU : U ∈ 𝒯) (m : ℕ) : ∃ K : ℝ, ∀ τ ∈ exi_130 g,
    (‖∏ c ∈ U, number_field_evaluation_estimate M τ c‖ * ‖number_field_evaluation_estimate M τ‖ ^ m) ^ 4 * (τ.map im).det ^ (4 ^ g + m) ≤ K := by
  choose K h using fun i => cone_extension_bound l hU (isHomogeneous_X_pow (R := ℂ) i m)
  refine ⟨∑ i, |K i|, fun τ t => ?_⟩
  have : Nonempty (FiniteRelationWitnesses g M) := ⟨fun _ => ⟨0, l.1⟩⟩
  obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖number_field_evaluation_estimate M τ i‖
  rw [le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) (norm_le_pi_norm _ i)]
  simpa only [map_mul, map_prod, map_pow, eval_X, norm_mul, norm_pow] using (h i τ t).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
theorem relation_factorial_bound (h : g ≤ R) (m : M ≤ R) : Le 20 R (8 * M ^ 2 * (Fintype.card (FiniteRelationWitnesses g M)).factorial) := by
  rw [show Fintype.card (FiniteRelationWitnesses g M) = M ^ (g + g) by simp]
  exact .mul (.mul .exists_exponential_counting_parameters (.pow (.measure_singleton_eq_zero m) .exists_exponential_counting_parameters)) (.norm_group_error_le (.pow (.measure_singleton_eq_zero m) (.add (.measure_singleton_eq_zero h) (.measure_singleton_eq_zero h))))
theorem bounded_analytic_chart_at_prime {b : ℕ} (h : g ≤ R) (m : b ≤ R) : is_admissible_matrix.AnalyticFieldExtensions.bounded_analytic_chart_of_prime g b ≠ 0 ∧ Le 30 R (is_admissible_matrix.AnalyticFieldExtensions.bounded_analytic_chart_of_prime g b) :=
  have c : ∀ {j}, Le j R b := .measure_singleton_eq_zero m
  have f : Le 10 R ((1 + 2 * (b + 4 ^ g * b)) * b) := .mul (.add .exists_exponential_counting_parameters (.mul .exists_exponential_counting_parameters (.add c (.mul (.pow .exists_exponential_counting_parameters (.measure_singleton_eq_zero h)) c)))) c
  ⟨by unfold is_admissible_matrix.AnalyticFieldExtensions.bounded_analytic_chart_of_prime; positivity,
    .add f.mono (.mul .exists_exponential_counting_parameters (.add (.add (.add .exists_exponential_counting_parameters (.mul .exists_exponential_counting_parameters (.add c c))) (.add .exists_exponential_counting_parameters (.mul .exists_exponential_counting_parameters c))) (.mul c (.add .exists_exponential_counting_parameters f.mono))))⟩
theorem one_le_finset_product {ι : Type} (s : Finset ι) {f : ι → ℝ} (h : ∀ i, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun i _ => h i

end ArithmeticAlgebra.DirectSumDecomposition
