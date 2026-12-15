import P.ExistsRingMapsWithNilpotentImages_M58304
import P.OfLocalJacobianCriterion_M88530

set_option autoImplicit false

namespace PolynomialMatrix_4.G
open SiegelGeometry.N w_arith.AbelianHeights_1 w_arith.AbelianHeights_1.RankOneRootRelations

theorem le_predicate_div_of_le {j R a b : ℕ} (h : Le j R a) : Le j R (a / b) := Le.hei_100 (Nat.div_le_self _ _) h

def CompatibleLevelOperators (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ n R, ContainsSpecialLinear_1 R → n ≤ R → f n ≤ exists_ring_maps_with_nilpotent_images c R

theorem CompatibleLevelOperators.iterated_finite_family_bound {c : ℕ} {f : ℕ → ℕ} (h : CompatibleLevelOperators c f) (k : ℕ) : CompatibleLevelOperators (k * c) f^[k] := fun n R hR hn => by
  induction k with
  | zero => rw [zero_mul]; exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply', add_mul, one_mul, add_comm, ← map_polynomial_map]
    exact h _ _ (hR.exists_ring_maps_with_nilpotent_images _) ih

theorem CompatibleLevelOperators.up {c : ℕ} {f : ℕ → ℕ} (h : CompatibleLevelOperators c f) {n k R : ℕ} (hR : ContainsSpecialLinear_1 R) (hn : n ≤ E k R) (hc : c ≤ E k R) :
    f n ≤ E (k + 1) R := (h n _ (hR.E k) hn).trans (refinement_mono_left hc _)

theorem compatible_finite_matrix_level_operators : CompatibleLevelOperators 99 FiniteMatrixOperators.exists_valuation_adapted_coordinates := fun n R hR hn => by
  have e : ∀ x, AbcStatement_1.tower_1 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
  refine (?_ : Le 99 R _) hR
  rw [FiniteMatrixOperators.exists_valuation_adapted_coordinates, e]
  repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters

theorem compatible_finite_matrix_operators : CompatibleLevelOperators (99 * (99 * (99 * 99))) FiniteMatrixOperators.size := by
  rw [FiniteMatrixOperators.size]
  exact ((compatible_finite_matrix_level_operators.iterated_finite_family_bound 99).iterated_finite_family_bound 99).iterated_finite_family_bound 99

theorem CompatibleLevelOperators.con_101 {c : ℕ} {f : ℕ → ℕ} (h : CompatibleLevelOperators c f) : CompatibleLevelOperators (99 + c) (NumberFieldPolynomials_6.con_101 f) := fun n R hR hn => by
  have h1 := h n R hR hn
  have h2 := hn.trans (term_le_fibre_bound c R)
  rw [← map_polynomial_map]
  refine (?_ : Le 99 (exists_ring_maps_with_nilpotent_images c R) _) (hR.exists_ring_maps_with_nilpotent_images c)
  rw [NumberFieldPolynomials_6.con_101]
  repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters

variable {R g M n : ℕ}

theorem reduced_period_matrix_mono (hR : ContainsSpecialLinear_1 R) (hg : g ≤ R) : 8 * dist_le_of_rare_residue_error g ≤ E 1 R := valuation_comparison_of_relations hR (by
  unfold dist_le_of_rare_residue_error
  repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters)

theorem arithmetic_product_le (hR : ContainsSpecialLinear_1 R) (hg : g ≤ R) (hr : dist_le_of_rare_residue_error g ≤ R) (hn : n ≤ R) : degree_chain_index_product g n * residue_error_degree_bound g ≤ E 1 R := valuation_comparison_of_relations hR (by
  unfold degree_chain_index_product residue_error_degree_bound le_chain_index orbit_pair_weight bound_in_genus projective_index_bound finite_index_bound_1
  repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters)

theorem approximation_bound_le (hR : ContainsSpecialLinear_1 R) (hg : g ≤ R) (hn : n ≤ R) : exists_approx_of_decomposition_invariant g n ≤ E 1 R := valuation_comparison_of_relations hR (by
  unfold exists_approx_of_decomposition_invariant
  repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters)

theorem genus_parameter_le (hR : ContainsSpecialLinear_1 R) (hg : g ≤ R) : polynomial_size_bound_2 g ≤ E 1 R := valuation_comparison_of_relations hR (by
  unfold polynomial_size_bound_2 dual_ideal_norm_bound matrix_degree_bound matrix_size_bound_5 genus_matrix_size frame_dimension_bound
  repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters)

theorem gram_form_of_unit_bounds {k H e C δ : ℕ} (hR : ContainsSpecialLinear_1 R) (hg : g ≤ R) (hM : M ≤ R) (hk : k ≤ R) (hH : H ≤ R) (he : e ≤ R)
    (hC : C ≤ R) (hδ : δ ≤ R) : polynomial_complexity_bound_of_functions g M k H e C δ ≤ E 2 R := by
  have h0 : lattice_pair_comparison g ≤ E 1 R := valuation_comparison_of_relations hR (by
    unfold lattice_pair_comparison
    repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters)
  have h1 : height_parameter_bound_1 g M (lattice_pair_comparison g + 2) k C ≤ E 1 R := valuation_comparison_of_relations hR (by
    unfold height_parameter_bound_1 bombieri_lang_height_bound_8 lattice_pair_comparison
    repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters)
  have h2 := exists_alg_hom_of_relations 1 hk
  have h3 := exists_alg_hom_of_relations 1 hH
  have h4 := exists_alg_hom_of_relations 1 he
  have h5 := exists_alg_hom_of_relations 1 hC
  have abv_100 := exists_alg_hom_of_relations 1 hδ
  refine con_101 (k := 1) hR ?_
  unfold polynomial_complexity_bound_of_functions absolute_value_ackermann_bound lattice_pair_height_parameter_bound height_parameter_bound
  repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters

theorem bounded_degree_non_cm_reduction (hR : ContainsSpecialLinear_1 R) (hg : g ≤ R) (hM : M ≤ R) : rel g M ≤ E 4 R := by
  have k : ∀ {g k H e C δ : ℕ}, Le 99 R g → Le 99 R k → Le 99 R H → Le 99 R e → Le 99 R C → Le 99 R δ →
      polynomial_complexity_bound_of_functions g M k H e C δ ≤ E 3 R := fun a b c d e f => exp_iterate_add 2 1 R ▸ gram_form_of_unit_bounds (hR.E 1) (valuation_comparison_of_relations hR a) (exists_alg_hom_of_relations 1 hM)
        (valuation_comparison_of_relations hR b) (valuation_comparison_of_relations hR c) (valuation_comparison_of_relations hR d) (valuation_comparison_of_relations hR e) (valuation_comparison_of_relations hR f)
  have h1 : polynomial_complexity_bound_of_functions g M 1 (2 ^ g) 0 (max 1 (matrix_differential_bound g M)) 1 ≤ E 3 R := by
    unfold matrix_differential_bound genus_matrix_size
    apply k
    repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters
  have h2 : polynomial_complexity_bound_of_functions g M (height_exponent g) (genus_height_cutoff g) (bombieri_height_bound g) (max 1 (matrix_differential_bound g M)) (M ^ (2 * lattice_pair_comparison g)) ≤
      E 3 R := by
    unfold matrix_differential_bound genus_matrix_size genus_height_cutoff bombieri_height_bound height_exponent lattice_pair_comparison
    apply k
    repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters
  have h3 : polynomial_complexity_bound_of_functions g M (g + 2) (genus_degree_cutoff g) (bombieri_dimension_constant g) (max 1 (matrix_differential_bound g M)) (M ^ g) ≤ E 3 R := by
    unfold matrix_differential_bound genus_matrix_size genus_degree_cutoff bombieri_dimension_constant lattice_pair_comparison
    apply k
    repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters
  have h4 : polynomial_complexity_bound_of_functions (g + 1) M 1 (2 ^ (g + 1)) 0 (max 1 (matrix_differential_bound (g + 1) M)) 1 ≤ E 3 R := by
    unfold matrix_differential_bound genus_matrix_size
    apply k
    repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters
  have h5 := exists_alg_hom_of_relations 3 hM
  refine con_101 (k := 3) hR ?_
  unfold rel quadratic_growth_sequence
  repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters

section
open NumberFieldEmbeddings_1
variable {c : ℕ} {G : ℕ → ℕ}

theorem genus_bounds_le (hR : ContainsSpecialLinear_1 R) (hg : g ≤ R) : matrix_dimension_bound_1 g ≤ E 1 R ∧ genus_level_degree_bound g (matrix_dimension_bound_1 g) ≤ E 1 R := by
  refine ⟨valuation_comparison_of_relations hR ?_, valuation_comparison_of_relations hR ?_⟩
  · unfold matrix_dimension_bound_1
    repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters
  · unfold genus_level_degree_bound polynomial_level_bound matrix_dimension_bound_1
    repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters

theorem logarithmic_index_bound (h : CompatibleLevelOperators c G) (hR : ContainsSpecialLinear_1 R) (hg : g ≤ R) (hc : c ≤ E 1 R) : arithmetic_bounds_of_common_scale G g ≤ E 3 R := by
  obtain ⟨h1, h2⟩ := genus_bounds_le hR hg
  have h3 := exists_alg_hom_of_relations 1 hg
  refine (h.con_101.iterated_finite_family_bound _).up (k := 2) hR (con_101 (k := 1) hR ?_) (con_101 (k := 1) hR ?_) <;>
    unfold NumberFieldEmbeddings_1.size weighted_product_bound_2 projective_weight
  all_goals repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters

theorem number_bound_le (h : CompatibleLevelOperators c G) (hR : ContainsSpecialLinear_1 R) (hg : g ≤ R) (hc : c ≤ E 1 R) : matrix_dimension_bound G g ≤ E 4 R := by
  have h1 := up (k := 3) (genus_bounds_le hR hg).1
  have h2 := up (k := 3) (genus_bounds_le hR hg).2
  have h3 := exists_alg_hom_of_relations 3 hg
  have h4 := logarithmic_index_bound h hR hg hc
  refine con_101 (k := 3) hR ?_
  unfold matrix_dimension_bound residue_degree_eq_finrank_of_surjective
  rw [← arithmetic_bounds_of_common_scale]
  unfold weighted_product_bound_2 projective_weight
  repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters

theorem vanishing_bound_le_of_approx (h : CompatibleLevelOperators c G) (hR : ContainsSpecialLinear_1 R) (hg : g ≤ R) (hM : M ≤ R) (hc : c ≤ E 1 R) :
    matrix_parameter_bound G g M ≤ E 6 R ∧ matrix_rank_bound G g ≤ E 6 R := by
  have h0 := logarithmic_index_bound h hR hg hc
  have h1 : ∑ n ∈ Finset.range (arithmetic_bounds_of_common_scale G g), G n ≤ E 5 R := con_101 (k := 4) hR (Le.pol_100
    (Le.measure_singleton_eq_zero (by rw [Finset.card_range]; exact up h0))
    fun n hn => Le.measure_singleton_eq_zero (h.up hR ((Finset.mem_range.1 hn).le.trans h0) (up hc)))
  have h2 : three_parameter_matrix_size_bound g M (4 * (g + 1).factorial) ≤ E 5 R := up (j := 1) (valuation_comparison_of_relations hR (by
    unfold three_parameter_matrix_size_bound matrix_level_bound matrix_dimension_bound_3 iterated_degree_bound matrix_dimension matrix_index_size
    repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters))
  have h3 := up (k := 5) h0
  refine ⟨con_101 (k := 5) hR ?_, con_101 (k := 5) hR ?_⟩
  · unfold matrix_parameter_bound ArithmeticAnalysis.cone_polynomial_complexity_bound ArithmeticAnalysis.cone_polynomial_height_bound ArithmeticAnalysis.model_bound ArithmeticAnalysis.polynomial_size_majorant
    repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters
  · unfold matrix_rank_bound
    repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters

end

theorem exists_uniform_auxiliary_threshold (hR : ContainsSpecialLinear_1 R) : 99 * (99 * (99 * 99)) ≤ E 1 R :=
  valuation_comparison_of_relations hR (Le.mul Le.exists_exponential_counting_parameters (Le.mul Le.exists_exponential_counting_parameters (Le.mul Le.exists_exponential_counting_parameters Le.exists_exponential_counting_parameters)))

theorem mul_lower_le_error (hR : ContainsSpecialLinear_1 R) (hg : g ≤ R) (hM : M ≤ R) : exists_ring_maps_with_nilpotent_images 3 (g + 8) ≤ E 1 R ∧ M ^ (2 * g) ≤ E 1 R := by
  rw [show exists_ring_maps_with_nilpotent_images 3 (g + 8) = 2 ^ 2 ^ 2 ^ (g + 8) from rfl]
  refine ⟨valuation_comparison_of_relations hR ?_, valuation_comparison_of_relations hR ?_⟩
  all_goals repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters

end PolynomialMatrix_4.G
