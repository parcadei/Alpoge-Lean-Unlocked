import P.FilteredPrimePowerOfRatios_M10904
import P.ModularBoundOfPeriodTransform_M68630
import P.DifferentialBoundAtInfinitePlaces_M04547
import P.ExistsComplementaryRankMinor_M24404
import P.EtaleSolution_M85226

set_option autoImplicit false

noncomputable section
namespace differentiable_function_integral_estimate.G
open SiegelGeometry SiegelGeometry.N PolynomialMatrix_4 PolynomialMatrix_4.G

theorem prime_power_window_of_relation_witnesses {g M b : ℕ} (h : Ari_100 2 g M) (g_of_lefschetz_and_symmetric_operators : PolynomialMatrix_4.Num_100 g M b) : is_admissible_matrix.Num_100 g M (1 / dist_le_of_rare_residue_error g) (relation_witness_subsets g M) := by
  have hg : g ≤ g + 65536 := Nat.le_add_right _ _
  have r1 := reduced_period_matrix_mono (Ari_100.exi_138 g) hg
  have tez_100 := (arithmetic_matrix_bounds_le_envelope (D := dist_le_of_rare_residue_error g) ((Ari_100.exi_138 g).E 1) (exists_alg_hom_of_relations 1 hg) (by omega)).1
  rw [exp_iterate_add] at tez_100
  exact ⟨g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion, ⟨one_div_pos.2 (Nat.cast_pos.2 (residue_error_bound_pos g)), fun τ hτ => (g_of_lefschetz_and_symmetric_operators.red.1 τ hτ).imp fun γ h => g_of_lefschetz_and_symmetric_operators.red.2.1 _ h⟩,
    g_of_lefschetz_and_symmetric_operators.base, ⟨_, Nat.cast_pos.2 (Nat.succ_pos _), ArithmeticMatrixBounds.exponential_estimate_of_matrix_bounds (residue_error_bound_pos g) (tez_100.trans h.le) le_rfl⟩, g_of_lefschetz_and_symmetric_operators.exists_independent_descent⟩

theorem arithmetic_level_of_five_le (h : prime_power_window_of_arithmetic_family) {k : ℕ} (hk : 5 ≤ k) : is_admissible_matrix.arithmetic_level_condition k := fun g M l =>
  ⟨_, _, prime_power_window_of_relation_witnesses (l.mono (by omega) le_rfl) (h g M (l.mono hk le_rfl))⟩

theorem correspondence_growth_of_matrix_bound (h : prime_power_window_of_arithmetic_family) (hq : ∀ g M, 0 < M → ∀ T, T ∈ relation_witness_subsets g M ↔ weighted_degree_sequence_condition.finite_witness_condition T) {g M : ℕ} (l : Ari_100 6 g M)
    (lc : is_admissible_matrix.galois_equivariant_correspondence_growth.level_condition_1 (g + g) M) : is_admissible_matrix.galois_equivariant_correspondence_growth.Lw g M := by
  have k : ∀ G, Ari_100 5 G M → ∃ c 𝒯, is_admissible_matrix.Num_100 G M c 𝒯 ∧ ∀ U, U ∈ 𝒯 ↔ weighted_degree_sequence_condition.finite_witness_condition U := fun G l =>
    ⟨_, _, prime_power_window_of_relation_witnesses (l.mono (by norm_num) le_rfl) (h G M l), hq G M l.1⟩
  refine ⟨(h g M (l.mono (by norm_num) le_rfl)).dvd, ?_, lc⟩
  rintro G (rfl | rfl)
  exacts [k _ (l.mono (by norm_num) le_rfl), k _ l.exists_auxiliary_constant]

structure WittCoordinateRelations (k : ℕ) : Prop where
  good : is_admissible_matrix.arithmetic_level_condition k
  multiadditive_extension : is_admissible_matrix.exists_analytic_bounds_of_symmetric_subspace k
  alg : is_admissible_matrix.indexed_infinite_place_condition k
  pair : is_admissible_matrix.infinite_place_bound_condition_1 k
  as : is_admissible_matrix.number_field_place_bound k
  sum_range_mul_projector : is_admissible_matrix.commutator_as_sum_of_conjugation_differences k
  jump_1 : is_admissible_matrix.theta_locus_of_section_curve_growth k
  tendsto_diagonal_of_uniform : is_admissible_matrix.archimedean_degree_condition k
  complex_factor_of_irreducible_vanishing : is_admissible_matrix.theta_locus_of_escaping_curve k
  correspondence_growth : is_admissible_matrix.galois_equivariant_correspondence_growth.matrix_induction_weight_balance k

theorem configuration_map_normalization (h : prime_power_window_of_arithmetic_family) (c : holds_for_admissible_forms.Core) (m : holds_for_admissible_forms.ProjectiveImageCriterion) (G : is_admissible_matrix.ValuationGrowthHypotheses) (l : is_admissible_matrix.ComplexMatrixIdentities) (k : is_admissible_matrix.AdmissibleMatrixHypotheses) (b : is_admissible_matrix.ComplexMatrixHypotheses) {n : ℕ}
    (hn : 5 ≤ n) : WittCoordinateRelations (n + 1) :=
  have go := arithmetic_level_of_five_le h (hn.trans n.le_succ)
  have al := is_admissible_matrix.C.modular_bound_of_period_transform G l b.hB1 go b.adm_100 b.admissible_submodule_condition_2 b.analytic_polynomial_condition_13 b.admissible_polynomial_analyticity b.intermediate_field_matrix_2 b.group_admissibility
  have fa := is_admissible_matrix.holds_for_admissible_forms.metric_and_finite_place_bounds is_admissible_matrix.holds_for_admissible_forms.exists_complementary_rank_minor (is_admissible_matrix.holds_for_admissible_forms.extension_of_matrix_hypotheses c m G l k b) go
  have ju := is_admissible_matrix.metric_bound_of_approximation G l k b (is_admissible_matrix.holds_for_admissible_forms.commutator_invariant_under_normalizer c m G l k b).1 go al fa.1
  have tendsto_diagonal_of_uniform := is_admissible_matrix.number_field_bound_of_modular_estimate G l b go al
  ⟨go, is_admissible_matrix.C.number_field_bound_of_intermediate_field G l b.hB1 go b.adm_100 b.intermediate_field_matrix_2, al, is_admissible_matrix.C.polynomial_bound_succ_of_intermediate_field G l b.hB1 (arithmetic_level_of_five_le h hn) b.adm_100 b.analytic_polynomial_condition_13 b.intermediate_field_matrix_2, fa.1, fa.2,
    ju, tendsto_diagonal_of_uniform, is_admissible_matrix.metric_bound_of_period_transform G l b go ju tendsto_diagonal_of_uniform, is_admissible_matrix.galois_equivariant_correspondence_growth.K.infinite_place_ideal_bound _⟩

end differentiable_function_integral_estimate.G
