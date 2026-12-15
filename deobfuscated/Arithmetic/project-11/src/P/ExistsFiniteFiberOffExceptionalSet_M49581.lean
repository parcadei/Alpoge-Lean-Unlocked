module

public import P.ArithmeticCompatibilityOfThreeComparis_M91655
import P.PrimeIdealExtensionStep_M93096
import P.IsUnitOfSpecializedBlockMatrix_M20613

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

namespace Data_1
variable {k : ℕ} (D : Data_1 M k)

private theorem projective_kobayashi_chain_mono (v : Fin k) : Monotone fun j : ℕ => (D.z v).step (D.R v - j) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)

private theorem degree_filtration_eq_iinf (e : ℕ) :
    D.map_111 e = ⨅ v, PolynomialMatrices_2.prime_ideal_extension_step (D.g v) (fun j : ℕ => (D.z v).step (D.R v - j)) e := rfl

private theorem twice_bound_eq_sum_twice : 2 * D.arithmetic_compatibility_of_three_comparisons = ∑ v, 2 * D.R v := Finset.mul_sum _ _ _

theorem rectangular_matrix_image_bound (e : ℕ) : D.map_111 e = ⨅ v, (exists_common_integral_basis (D.z v) (D.R v)).exi_108 (induced_rectangular_matrix (D.g v) (2 * D.R v) e) :=
  iInf_congr fun v => PolynomialMatrices_2.rectangular_matrix_bound (D.det v) (D.projective_kobayashi_chain_mono v) (q := 2 * D.R v)
    (by rw [← (D.int v).2.1]; congr 1; push_cast; ring) e

theorem divisor_degree_bound_1 : Inv_100.divisor_degree_bound D.map_111 := fun α β e => le_iInf fun v =>
  (int_102.Sub.map_monomial_1 _ (iInf_le _ v)).trans (PolynomialMatrices_2.divisor_degree_bound_of_monotone (D.det v) (D.projective_kobayashi_chain_mono v) α β e)

theorem pullback_degree_filtration_eq {α β : K} (h : D.uniform_polynomial_criterion (β, -α)) (e : ℕ) : (D.map_111 (e + 1)).exi_108 (linear_form_mul_matrix α β e) = D.map_111 e := by
  rw [degree_filtration_eq_iinf, degree_filtration_eq_iinf, Fin_101.comap_finite_infimum]
  exact iInf_congr fun v => PolynomialMatrices_2.map_linear_form_matrix (D.det v) (D.projective_kobayashi_chain_mono v)
    (by simpa [polynomial_expression_bound_map_of_monomials, sub_eq_add_neg] using h.2 v) e

private theorem linear_form_preimage_eq_filtration {p : K × K} (hp : D.uniform_polynomial_criterion p) (e : ℕ) :
    (D.map_111 (e + 1)).exi_108 (linear_form_mul_matrix p.2 (-p.1) e) = D.map_111 e := by
  have h := D.pullback_degree_filtration_eq (α := -p.2) (β := p.1) (by simpa using hp) e
  have neg : linear_form_mul_matrix p.2 (-p.1) e = (-1 : K) • linear_form_mul_matrix (-p.2) p.1 e := by
    ext i j
    simp only [linear_form_mul_matrix, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [neg, int_102.Sub.matrix_map_unit_smul isUnit_one.neg, h]

private theorem nat_degree_composite_le : D.composite_factor_eq_mul.natDegree ≤ 2 * D.arithmetic_compatibility_of_three_comparisons := by
  rw [twice_bound_eq_sum_twice]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => PolynomialMatrices_1.nat_degree_row_pow_le _ _ _)

private theorem submodule_matrix_image_bound (e : ℕ) : int_102.Sub.exi_108 (M := M.toint_102) (rectangular_polynomial_matrix D.composite_factor_eq_mul e (e + 2 * D.arithmetic_compatibility_of_three_comparisons)) ⊥ = ⊥ :=
  polynomial_matrix_map_bound (PolynomialMatrixAction.product_ne_zero _ D.det) e _ D.nat_degree_composite_le

private theorem filtration_map_comparison (e : ℕ) :
    int_102.Sub.map (M := M.toint_102) (PolynomialMatrixAction.confluent_evaluation_matrix D.g (fun v => 2 * D.R v) (e + 2 * D.arithmetic_compatibility_of_three_comparisons)) ⊤ = ⊤ ∧
      int_102.Sub.exi_108 (M := M.toint_102) (PolynomialMatrixAction.confluent_evaluation_matrix D.g (fun v => 2 * D.R v) (e + 2 * D.arithmetic_compatibility_of_three_comparisons)) ⊥ =
        int_102.Sub.map (rectangular_polynomial_matrix D.composite_factor_eq_mul e (e + 2 * D.arithmetic_compatibility_of_three_comparisons)) ⊤ := by
  rw [twice_bound_eq_sum_twice]
  exact distinct_transform_block_matrix D.g D.det D.exists_uniform_weight_relation (fun v => 2 * D.R v) e

private theorem matrix_map_bound (e : ℕ) : D.map_111 e = (PolynomialMatrixAction.sigma_submodule (fun v => 2 * D.R v) fun v =>
    exists_common_integral_basis (D.z v) (D.R v)).exi_108 (PolynomialMatrixAction.confluent_evaluation_matrix D.g (fun v => 2 * D.R v) e) := by
  rw [PolynomialMatrixAction.induced_matrix_bound, rectangular_matrix_image_bound]

theorem map_congruence_submodule (e : ℕ) :
    int_102.Sub.map (M := M.toint_102) (rectangular_polynomial_matrix D.composite_factor_eq_mul e (e + 2 * D.arithmetic_compatibility_of_three_comparisons)) ⊤ ≤ D.map_111 (e + 2 * D.arithmetic_compatibility_of_three_comparisons) := by
  rw [← (D.filtration_map_comparison e).2, matrix_map_bound]
  exact int_102.Sub.monotone_setoid_comap _ bot_le

private theorem coefficient_matrix_map_eq_top (e : ℕ) : (D.map_111 (e + 2 * D.arithmetic_compatibility_of_three_comparisons)).exi_108 (rectangular_polynomial_matrix D.composite_factor_eq_mul e (e + 2 * D.arithmetic_compatibility_of_three_comparisons)) = ⊤ :=
  top_unique (int_102.Sub.map_le_iff_le_comap_2.1 (D.map_congruence_submodule e))

private theorem finite_place_approximation (p : K × K) (A : M.Sub (Fin 0)) : A.map (binary_monomial_row p 0) = ⊥ := by
  rw [int_102.Sub.sub_eq_of_is_empty A ⊥, int_102.Sub.map_bot_1]

theorem rank_map_eval_eq {p : K × K} (hp : D.uniform_polynomial_criterion p) (e : ℕ) :
    Fin_101.eta_100 (M := M) ((D.map_111 e).map (binary_monomial_row p e)) = D.lie_representation_of_adjoint_generation e := by
  rcases e with _ | e
  · rw [finite_place_approximation, Fin_101.bottom_weight_eq_zero, lie_representation_of_adjoint_generation, sub_self]
  · rw [lie_representation_of_adjoint_generation, MatrixPolynomials.bounded_multiplier_invariant hp.1 (D.map_111 (e + 1)), D.linear_form_preimage_eq_filtration hp, Nat.add_sub_cancel, add_sub_cancel_right]

theorem monotone_binary_monomial_image {p : K × K} (hp : p ≠ 0) : Monotone fun e => (D.map_111 e).map (binary_monomial_row p e) :=
  MatrixPolynomials.eval_mem_complexity_filtration_1 D.divisor_degree_bound_1 hp

private theorem graded_piece_rank_formula (e : ℕ) :
    Fin_101.eta_100 (D.map_111 (e + 2 * D.arithmetic_compatibility_of_three_comparisons)) = e * M.paired_integrals_eq_diagonal + ∑ v, ((D.z v).mul_volume_ball_le_lintegral_of_circle_average + D.R v * M.paired_integrals_eq_diagonal) := by
  obtain ⟨exists_theta_mem_mul_with_smul_identity, ker⟩ := D.filtration_map_comparison e
  rw [PolynomialMatrixAction.ratio_multiplier_invariant (D.submodule_matrix_image_bound e) ker, coefficient_matrix_map_eq_top, matrix_map_bound, int_102.Sub.map_inf_preimage_eq, exists_theta_mem_mul_with_smul_identity,
    top_inf_eq, PolynomialMatrixAction.rank_direct_sum, Fin_101.rank_top_eq_card, Fintype.card_fin, add_comm]
  refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
  rw [(D.int v).projection_coloring_eq, exists_common_integral_basis, rank_direct_sum_eq_sum, Finset.sum_range]

private theorem representation_eq_diagonal_of_large {e : ℕ} (he : 2 * D.arithmetic_compatibility_of_three_comparisons < e) : D.lie_representation_of_adjoint_generation e = M.paired_integrals_eq_diagonal := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 + 2 * D.arithmetic_compatibility_of_three_comparisons := ⟨e - 1 - 2 * D.arithmetic_compatibility_of_three_comparisons, by omega⟩
  rw [lie_representation_of_adjoint_generation, show d + 1 + 2 * D.arithmetic_compatibility_of_three_comparisons - 1 = d + 2 * D.arithmetic_compatibility_of_three_comparisons by omega, graded_piece_rank_formula, graded_piece_rank_formula]
  push_cast
  ring

theorem binary_monomial_map_eq_top {p : K × K} (hp : D.uniform_polynomial_criterion p) {e : ℕ} (he : 2 * D.arithmetic_compatibility_of_three_comparisons < e) : (D.map_111 e).map (binary_monomial_row p e) = ⊤ :=
  PolynomialMatrixAction.eq_of_rank_le le_top ((D.rank_map_eval_eq hp e).trans (D.representation_eq_diagonal_of_large he)).ge

theorem weighted_sum_bound_2 (e : ℕ) :
    Fin_101.eta_100 (D.map_111 (e + 2 * D.arithmetic_compatibility_of_three_comparisons)) = e * M.paired_integrals_eq_diagonal + ∑ v, ((D.z v).mul_volume_ball_le_lintegral_of_circle_average + D.R v * M.paired_integrals_eq_diagonal) := D.graded_piece_rank_formula e

private theorem coordinate_index_antitone : Antitone D.exists_common_coordinate_indexing := fun _ _ h =>
  Int.toNat_le_toNat (by have := Int.ceil_mono h; omega)

private theorem coordinate_index_left_locally_constant (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.exists_common_coordinate_indexing s = D.exists_common_coordinate_indexing a := by
  refine ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => ?_⟩
  rw [exists_common_coordinate_indexing, exists_common_coordinate_indexing, Int.ceil_eq_iff.2 ⟨by simpa using hs.1, hs.2.trans (Int.le_ceil a)⟩]

private theorem twice_bound_lt_coordinate_index : 2 * D.arithmetic_compatibility_of_three_comparisons < D.exists_common_coordinate_indexing (-D.arithmetic_compatibility_of_three_comparisons) := by
  rw [exists_common_coordinate_indexing, Int.ceil_neg, Int.floor_natCast]
  omega

private theorem coordinate_index_above_bound : D.exists_common_coordinate_indexing (D.arithmetic_compatibility_of_three_comparisons + 1) = 0 := by
  rw [exists_common_coordinate_indexing, Int.ceil_add_one, Int.ceil_natCast]
  omega

theorem binary_row_image_bound (p : K × K) (hp : D.uniform_polynomial_criterion p) : IsCompleteFiltration fun a => (D.map_111 (D.exists_common_coordinate_indexing a)).map (binary_monomial_row p _) := by
  refine IsCompleteFiltration.complete_filtration_of_local_constancy (fun a b h => D.monotone_binary_monomial_image hp.1 (D.coordinate_index_antitone h)) (fun a => ?_)
    ⟨_, D.binary_monomial_map_eq_top hp D.twice_bound_lt_coordinate_index⟩ ⟨D.arithmetic_compatibility_of_three_comparisons + 1, by rw [coordinate_index_above_bound, finite_place_approximation]⟩
  obtain ⟨ε, hε, h⟩ := D.coordinate_index_left_locally_constant a
  exact ⟨ε, hε, fun s hs => by rw [h s hs]⟩
open Classical in
def exi_113 (p : K × K) : M.F := if hp : D.uniform_polynomial_criterion p then (D.binary_row_image_bound p hp).adjoint_sub_eq_smul_imaginary_unit else 0
theorem step_eq_map_binary_monomial {p : K × K} (hp : D.uniform_polynomial_criterion p) (a : ℝ) : (D.exi_113 p).step a = (D.map_111 (D.exists_common_coordinate_indexing a)).map (binary_monomial_row p _) := by
  simp [exi_113, hp]

theorem add_degree_diagonal (e : ℕ) : D.map_product_le_add_degree e e = D.map_111 e := PolynomialMatrices_2.bounded_adjoin_representation_generator _
theorem product_degree_le_filtration {e e' : ℕ} (h : e ≤ e') : D.map_product_le_add_degree e e' ≤ D.map_111 e' := PolynomialMatrices_2.specialized_block_bound_monotone D.divisor_degree_bound_1 h

private theorem monomial_row_image_stable {p : K × K} (hp : p ≠ 0) {e e' : ℕ} (h : e ≤ e') :
    (D.map_product_le_add_degree e e').map (binary_monomial_row p e') = (D.map_111 e).map (binary_monomial_row p e) := PolynomialMatrices_2.map_block_binary_monomial hp h

private theorem degree_filtration_mono_1 {e e' E : ℕ} (h : e ≤ e') (h' : e' ≤ E) : D.map_product_le_add_degree e E ≤ D.map_product_le_add_degree e' E :=
  (PolynomialMatrices_2.block_specialization_le_iterate h h').trans (PolynomialMatrices_2.matrix_subspace_mono (D.product_degree_le_filtration h) E)

variable [Infinite K]

private theorem exists_between_not_mem {α β : K} (h : (α, β) ≠ 0) : ∃ p, D.uniform_polynomial_criterion p ∧ α * p.1 + β * p.2 ≠ 0 := by
  have : Infinite (OnePoint K) := .of_injective _ OnePoint.coe_injective
  have nodes : ∀ᶠ s : OnePoint K in cofinite, ∀ v, D.polynomial_expression_bound_map_of_monomials v (field_range_le_of_ratios_generate s) ≠ 0 :=
    eventually_all.2 fun v => MatrixPolynomials.ratio_linear_combination_ne_zero fun h => D.det v (by
      obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
      simp [Matrix.det_fin_two, h₀, h₁])
  obtain ⟨s, hs, hl⟩ := (nodes.and (MatrixPolynomials.ratio_linear_combination_ne_zero h)).exists
  exact ⟨field_range_le_of_ratios_generate s, ⟨one_point_factor_ne_zero s, hs⟩, hl⟩

private theorem exists_uniform_polynomial : ∃ p, D.uniform_polynomial_criterion p := (D.exists_between_not_mem (α := 1) (β := 0) (by simp)).imp fun _ h => h.1

theorem linear_form_image_stable {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    D.map_product_le_add_degree e (e' + 1) ⊓ (D.map_111 e').map (linear_form_mul_matrix α β e') = (D.map_product_le_add_degree e e').map (linear_form_mul_matrix α β e') := by
  refine le_antisymm ?_ (le_inf ?_ (int_102.Sub.map_monomial_1 _ (D.product_degree_le_filtration he)))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
    obtain ⟨p, hp, hl⟩ := D.exists_between_not_mem h
    refine PolynomialMatrices_2.block_le_linear_form_image (g := !![α, β; p.2, -p.1]) (fun h₀ => hl ?_) D.divisor_degree_bound_1
      ⟨PolynomialMatrices_1.matrix_row_nat_degree_le_one _ _, ?_⟩ e j
    · rw [Matrix.det_fin_two_of] at h₀
      linear_combination -h₀
    · rintro d _ rfl
      exact (congrArg (int_102.Sub.exi_108 · _) (affine_matrix_eq_coeff_matrix p.2 (-p.1) d).symm).trans (D.linear_form_preimage_eq_filtration hp d)
  · rw [affine_matrix_eq_coeff_matrix]
    exact PolynomialMatrices_2.coefficient_matrix_map_le he (by have := PolynomialMatrixAction.nat_degree_linear_factor_le_one α β; omega)

private theorem linear_form_preimage_inf_filtration {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    (D.map_product_le_add_degree e (e' + 1)).exi_108 (linear_form_mul_matrix α β e') ⊓ D.map_111 e' = D.map_product_le_add_degree e e' := by
  have := congrArg (int_102.Sub.exi_108 (linear_form_mul_matrix α β e')) (D.linear_form_image_stable h he)
  rwa [int_102.Sub.comap_inf_1, int_102.Sub.inf_comap_map_eq_sup, int_102.Sub.inf_comap_map_eq_sup, MatrixPolynomials.linear_form_preimage_bot h, sup_bot_eq, sup_bot_eq] at this

private theorem linear_form_preimage_of_criterion {p : K × K} (hp : D.uniform_polynomial_criterion p) {e e' : ℕ} (he : e ≤ e') :
    (D.map_product_le_add_degree e (e' + 1)).exi_108 (linear_form_mul_matrix p.2 (-p.1) e') = D.map_product_le_add_degree e e' := by
  rw [← D.linear_form_preimage_inf_filtration (MatrixPolynomials.rotated_pair_ne_zero hp.1) he, left_eq_inf, ← D.linear_form_preimage_eq_filtration hp]
  exact int_102.Sub.monotone_setoid_comap _ (D.product_degree_le_filtration (he.trans e'.le_succ))

theorem level_measure_formula (e j : ℕ) : Fin_101.eta_100 (D.map_product_le_add_degree e (e + j)) = Fin_101.eta_100 (D.map_111 e) + j * D.lie_representation_of_adjoint_generation e := by
  obtain ⟨p, hp⟩ := D.exists_uniform_polynomial
  induction j with
  | zero => simpa using congrArg Fin_101.eta_100 (D.add_degree_diagonal e)
  | succ j ih =>
    rw [← add_assoc, MatrixPolynomials.bounded_multiplier_invariant hp.1 (D.map_product_le_add_degree e (e + j + 1)), D.linear_form_preimage_of_criterion hp (Nat.le_add_right e j), ih,
      D.monomial_row_image_stable hp.1 (by omega), D.rank_map_eval_eq hp]
    push_cast
    ring

private theorem product_map_eq_filtration {e e' : ℕ} (he : 2 * D.arithmetic_compatibility_of_three_comparisons < e) (h : e ≤ e') : D.map_product_le_add_degree e e' = D.map_111 e' := by
  refine PolynomialMatrixAction.eq_of_rank_le (D.product_degree_le_filtration h) (le_of_eq ?_)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [level_measure_formula, D.representation_eq_diagonal_of_large he]
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 * D.arithmetic_compatibility_of_three_comparisons := ⟨e - 2 * D.arithmetic_compatibility_of_three_comparisons, by omega⟩
  rw [add_right_comm, weighted_sum_bound_2, weighted_sum_bound_2]
  push_cast
  ring

omit [Infinite K] in
private theorem valuation_comparison_bound_1 (e : ℕ) {e' : ℕ} (h : e' ≠ 0) : min e (2 * D.arithmetic_compatibility_of_three_comparisons + 1) ≤ e' + 2 * D.arithmetic_compatibility_of_three_comparisons := by omega

theorem degree_filtration_saturated (e : ℕ) : (D.map_product_le_add_degree_1 e).IsSaturated_1 := fun α β e' h => by
  rcases eq_or_ne e' 0 with rfl | lie_bracket_eq_zero_of_ne
  · exact int_102.Sub.sub_eq_of_is_empty _ _
  have deg := D.nat_degree_composite_le
  have lin := PolynomialMatrixAction.nat_degree_linear_factor_le_one α β
  have comm : rectangular_polynomial_matrix D.composite_factor_eq_mul (e' + 1) (e' + 2 * D.arithmetic_compatibility_of_three_comparisons + 1) * linear_form_mul_matrix α β e' =
      linear_form_mul_matrix α β (e' + 2 * D.arithmetic_compatibility_of_three_comparisons) * rectangular_polynomial_matrix D.composite_factor_eq_mul e' (e' + 2 * D.arithmetic_compatibility_of_three_comparisons) := by
    rw [affine_matrix_eq_coeff_matrix, affine_matrix_eq_coeff_matrix, PolynomialMatrixAction.polynomial_coefficient_matrix_mul _ (by omega), PolynomialMatrixAction.polynomial_coefficient_matrix_mul _ (by omega),
      mul_comm D.composite_factor_eq_mul]
  rw [map_product_le_add_degree_1, map_product_le_add_degree_1, add_right_comm e' 1, int_102.Sub.matrix_pullback_comp, comm, ← int_102.Sub.matrix_pullback_comp,
    ← D.linear_form_preimage_inf_filtration h (D.valuation_comparison_bound_1 e lie_bracket_eq_zero_of_ne), int_102.Sub.comap_inf_1, coefficient_matrix_map_eq_top, inf_top_eq]

set_option linter.unusedSectionVars false in
theorem degree_bound_monotone_1 : Monotone D.map_product_le_add_degree_1 := fun e₁ e₂ h e' => by
  rcases eq_or_ne e' 0 with rfl | lie_bracket_eq_zero_of_ne
  · exact (int_102.Sub.sub_eq_of_is_empty _ _).le
  · exact int_102.Sub.monotone_setoid_comap _ (D.degree_filtration_mono_1 (min_le_min_right _ h) (D.valuation_comparison_bound_1 e₂ lie_bracket_eq_zero_of_ne))

set_option linter.unusedSectionVars false in
theorem filtered_piece_zero_eq_bot (e' : ℕ) : D.map_product_le_add_degree_1 0 e' = ⊥ := by
  have bot : D.map_product_le_add_degree 0 (e' + 2 * D.arithmetic_compatibility_of_three_comparisons) = ⊥ :=
    (congrArg (PolynomialMatrices_2.is_unit_of_specialized_block_matrix · _) (int_102.Sub.sub_eq_of_is_empty (D.map_111 0) ⊥)).trans (PolynomialMatrices_2.extend_bottom_eq_bottom _ _)
  rw [map_product_le_add_degree_1, Nat.zero_min, bot, submodule_matrix_image_bound]

theorem degree_map_eq_top {e : ℕ} (he : 2 * D.arithmetic_compatibility_of_three_comparisons < e) (e' : ℕ) : D.map_product_le_add_degree_1 e e' = ⊤ := by
  rcases eq_or_ne e' 0 with rfl | lie_bracket_eq_zero_of_ne
  · exact int_102.Sub.sub_eq_of_is_empty _ _
  · rw [map_product_le_add_degree_1, D.product_map_eq_filtration (by omega) (D.valuation_comparison_bound_1 e lie_bracket_eq_zero_of_ne), coefficient_matrix_map_eq_top]

theorem degree_bound_le_of_le_1 {e e' : ℕ} (h : e ≤ e') : D.map_product_le_add_degree e e' ≤ D.map_product_le_add_degree_1 e e' := by
  rcases lt_or_ge (2 * D.arithmetic_compatibility_of_three_comparisons) e with he | he
  · exact le_top.trans_eq (D.degree_map_eq_top he e').symm
  · rw [map_product_le_add_degree_1, min_eq_left (he.trans (Nat.le_succ _))]
    exact int_102.Sub.map_le_iff_le_comap_2.1 (PolynomialMatrices_2.coefficient_matrix_map_le h (by have := D.nat_degree_composite_le; omega))

theorem degree_piece_le_of_le {e e' : ℕ} (h : e' ≤ e) : D.map_111 e' ≤ D.map_product_le_add_degree_1 e e' :=
  (D.add_degree_diagonal e').ge.trans ((D.degree_bound_le_of_le_1 le_rfl).trans (D.degree_bound_monotone_1 h e'))

omit [Infinite K] in
private theorem composite_factor_ne_zero {p : K × K} (hp : D.uniform_polynomial_criterion p) : PolynomialMatrices_1.val p (2 * D.arithmetic_compatibility_of_three_comparisons) D.composite_factor_eq_mul ≠ 0 := by
  have prod : ∀ s : Finset (Fin k), PolynomialMatrices_1.val p (∑ v ∈ s, 2 * D.R v) (∏ v ∈ s, matrix_row_polynomial (D.g v) 0 ^ (2 * D.R v)) ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [PolynomialMatrices_1.generating_point_specialization]
    | insert v s wed_100 ih =>
      rw [Finset.sum_insert wed_100, Finset.prod_insert wed_100, PolynomialMatrices_1.residue_congr_mul p (PolynomialMatrices_1.nat_degree_row_pow_le _ _ _)
        ((natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => PolynomialMatrices_1.nat_degree_row_pow_le _ _ _)),
        PolynomialMatrices_1.val_row_polynomial_pow]
      exact mul_ne_zero (pow_ne_zero _ (hp.2 v)) ih
  rw [twice_bound_eq_sum_twice]
  exact prod _

omit [Infinite K] in
private theorem monomial_row_image_le {p : K × K} (hp : D.uniform_polynomial_criterion p) (e e' : ℕ) :
    (D.map_product_le_add_degree_1 e e').map (binary_monomial_row p e') ≤ (D.map_111 e).map (binary_monomial_row p e) := by
  rcases eq_or_ne e' 0 with rfl | lie_bracket_eq_zero_of_ne
  · exact (finite_place_approximation p _).trans_le bot_le
  rw [← int_102.Sub.map_unit_smul (D.composite_factor_ne_zero hp).isUnit, ← PolynomialMatrices_2.monomial_row_mul_coefficient_matrix p D.nat_degree_composite_le rfl,
    ← int_102.Sub.ring_map_comp_compatible]
  refine (int_102.Sub.map_monomial_1 _ (int_102.Sub.map_comap_le_1 _ _)).trans ?_
  rw [D.monomial_row_image_stable hp.1 (D.valuation_comparison_bound_1 e lie_bracket_eq_zero_of_ne)]
  exact D.monotone_binary_monomial_image hp.1 (min_le_left _ _)

private theorem binary_monomial_pushforward_eq {p : K × K} (hp : D.uniform_polynomial_criterion p) (e : ℕ) :
    (D.map_product_le_add_degree_1 e e).map (binary_monomial_row p e) = (D.map_111 e).map (binary_monomial_row p e) :=
  (D.monomial_row_image_le hp e e).antisymm (int_102.Sub.map_monomial_1 _ (D.degree_piece_le_of_le le_rfl))

def model_at_level (e : ℕ) : SaturatedSiegelFamilyData M := ⟨D.map_product_le_add_degree_1 e, D.degree_filtration_saturated e⟩

private theorem finite_fiber_eq_pushforward (e : ℕ) {p : K × K} (hp : D.uniform_polynomial_criterion p) : (D.model_at_level e).exi_113 p = (D.map_111 e).map (binary_monomial_row p e) :=
  le_antisymm (iSup_le (D.monomial_row_image_le hp e)) (le_iSup_of_le (α := M.Sub Unit) e (D.binary_monomial_pushforward_eq hp e).ge)

theorem polynomial_rank_eq (e : ℕ) : (D.model_at_level e).exi_111 = D.lie_representation_of_adjoint_generation e := by
  obtain ⟨p, hp⟩ := D.exists_uniform_polynomial
  rw [← SaturatedSiegelFamilyData.fiber_rank_eq _ hp.1, D.finite_fiber_eq_pushforward e hp, D.rank_map_eval_eq hp]

theorem polynomial_measure_at_level_1 (e : ℕ) : (D.model_at_level e).polynomial_measure_principle := by
  refine ⟨e * D.lie_representation_of_adjoint_generation e - Fin_101.eta_100 (D.map_111 e), Set.forall_mem_range.2 fun j => ?_⟩
  refine ((D.model_at_level e).rank_difference_bound (Nat.le_add_left j e)).trans ?_
  have low : Fin_101.eta_100 (D.map_product_le_add_degree e (e + j)) ≤ Fin_101.eta_100 ((D.model_at_level e).b (e + j)) :=
    Fin_101.ratio_multiplier_mono (D.degree_bound_le_of_le_1 (Nat.le_add_right e j))
  rw [level_measure_formula] at low
  simp only [polynomial_rank_eq, Nat.cast_add]
  linarith

theorem fiber_eq_map_binary_monomial_1 (e : ℕ) {p : K × K} (hp : p ≠ 0) : (D.model_at_level e).exi_113 p = (D.map_product_le_add_degree_1 e e).map (binary_monomial_row p e) := by
  refine (PolynomialMatrixAction.eq_of_rank_le (le_iSup (α := M.Sub Unit) (fun e' => ((D.model_at_level e).b e').map (binary_monomial_row p e')) e)
    (le_of_eq ?_)).symm
  obtain ⟨p', hp'⟩ := D.exists_uniform_polynomial
  rw [show (⨆ e', _) = (D.model_at_level e).exi_113 p from rfl, SaturatedSiegelFamilyData.fiber_rank_eq _ hp, polynomial_rank_eq, ← D.rank_map_eval_eq hp', ← D.binary_monomial_pushforward_eq hp']
  rcases e with _ | e
  · rw [finite_place_approximation, finite_place_approximation]
  · exact ((D.model_at_level _).eventually_exists_ratio_multiplier_1 hp'.1 e).trans ((D.model_at_level _).eventually_exists_ratio_multiplier_1 hp e).symm

theorem fiber_eq_map_binary_monomial (e : ℕ) {p : K × K} (hp : D.uniform_polynomial_criterion p) : (D.model_at_level e).exi_113 p = (D.map_111 e).map (binary_monomial_row p e) :=
  D.finite_fiber_eq_pushforward e hp

private theorem row_power_matrix_map_eq {g : Matrix (Fin 2) (Fin 2) K} (hoff : D.uniform_polynomial_criterion (matrix_coordinate_pair g)) {e e' : ℕ} (he : e ≤ e')
    (q : ℕ) : (D.map_product_le_add_degree e (e' + q)).exi_108 (rectangular_polynomial_matrix (matrix_row_polynomial g 0 ^ q) e' (e' + q)) = D.map_product_le_add_degree e e' := by
  induction q with
  | zero => exact (congrArg (int_102.Sub.exi_108 · _) (PolynomialMatrixAction.coefficient_matrix_one_diag e')).trans (int_102.Sub.comap_valuation_eq_one_iff_3 _)
  | succ q ih =>
    have step := D.linear_form_preimage_of_criterion hoff (he.trans (Nat.le_add_right e' q))
    rw [matrix_coordinate_pair, neg_neg, affine_matrix_eq_coeff_matrix] at step
    rw [pow_succ', ← PolynomialMatrixAction.polynomial_coefficient_matrix_mul _ (e' := e' + q) (by have := PolynomialMatrices_1.nat_degree_row_pow_le g 0 q; omega),
      ← int_102.Sub.matrix_pullback_comp, ← ih]
    exact congrArg _ step

theorem model_map_induced_matrix {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D.uniform_polynomial_criterion (matrix_coordinate_pair g)) (e q j : ℕ) (hj : q ≤ j) :
    (D.map_product_le_add_degree e (e + j)).map (induced_rectangular_matrix g q _) = (D.model_at_level e).exists_glued_residue_data g q := by
  refine PolynomialMatrixAction.eq_of_rank_le ?_ (le_of_eq ?_)
  · refine (int_102.Sub.map_monomial_1 _ (D.degree_bound_le_of_le_1 (Nat.le_add_right e j))).trans ?_
    rw [PolynomialMatrixAction.map_induced_rectangular_matrix hg]
    exact le_iSup (α := M.Sub _) (fun n => (((D.model_at_level e).b n).exi_108 (symmetric_power_matrix g n)).map (trunc K q n)) (e + j)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have count := PolynomialMatrixAction.ratio_multiplier_invariant (polynomial_matrix_map_bound (pow_ne_zero q (PolynomialMatrices_1.matrix_row_ne_zero_of_det_ne_zero hg)) (e + i) q
      (PolynomialMatrices_1.nat_degree_row_pow_le g 0 q)) (PolynomialMatrices_2.comap_bot_eq_map_row_pow hg q (e + i)) (D.map_product_le_add_degree e (e + i + q))
    rw [D.row_power_matrix_map_eq hoff (Nat.le_add_right e i), add_assoc, level_measure_formula, level_measure_formula, Nat.cast_add] at count
    rw [SaturatedSiegelFamilyData.rank_glued_eq_mul _ hg, polynomial_rank_eq]
    linarith

theorem model_at_level_le {e : ℕ} {𝔟 : SaturatedSiegelFamilyData M} (h : D.map_111 e ≤ 𝔟.b e) : D.model_at_level e ≤ 𝔟 := by
  obtain ⟨p, hp⟩ := D.exists_uniform_polynomial
  have below : ∀ d ≤ e, D.map_111 d ≤ 𝔟.b d := fun d hd => Nat.decreasingInduction (fun d _ ih => by
    rw [← D.linear_form_preimage_eq_filtration hp, ← 𝔟.sat _ _ d (MatrixPolynomials.rotated_pair_ne_zero hp.1)]
    exact int_102.Sub.monotone_setoid_comap _ ih) h hd
  refine SaturatedSiegelFamilyData.le_iff_pointwise.2 fun e' => ?_
  rcases eq_or_ne e' 0 with rfl | lie_bracket_eq_zero_of_ne
  · exact (int_102.Sub.sub_eq_of_is_empty _ _).le
  rw [← (PolynomialMatrixAction.row_polynomial_product_comap_compatibility 𝔟 (fun v => 2 * D.R v) D.det).comap_eq e' (e' + 2 * D.arithmetic_compatibility_of_three_comparisons) (by rw [twice_bound_eq_sum_twice])]
  exact int_102.Sub.monotone_setoid_comap _ ((PolynomialMatrices_2.matrix_subspace_mono (below _ (min_le_left _ _)) _).trans
    (PolynomialMatrices_2.specialized_block_bound_monotone 𝔟.sat.mul (D.valuation_comparison_bound_1 e lie_bracket_eq_zero_of_ne)))

set_option linter.unusedSectionVars false in
theorem generated_polynomial_filtrations {𝒰 : Set (M.Sub Unit)} (h : ∀ v a, int_102.GeneratedSublattice 𝒰 Unit ((D.z v).step a)) (e e' : ℕ) :
    int_102.GeneratedSublattice 𝒰 (Fin e') (D.map_product_le_add_degree_1 e e') ∧ int_102.GeneratedSublattice 𝒰 (Fin e') (D.map_111 e') := by
  have word : ∀ n, int_102.GeneratedSublattice 𝒰 (Fin n) (D.map_111 n) := fun n =>
    PolynomialMatrices_2.generated_sublattice_finset_inf fun v => (PolynomialMatrices_2.generated_sublattice_finset_inf fun j => (h v _).comap _).map _
  exact ⟨(PolynomialMatrices_2.generated_sublattice_isup fun i => (word _).map _).comap _, word e'⟩

theorem finite_range_level_models : (Set.range fun a => D.model_at_level (D.exists_common_coordinate_indexing a)).Finite := by
  refine ((Set.finite_Iic (2 * D.arithmetic_compatibility_of_three_comparisons + 1)).image D.model_at_level).subset (Set.range_subset_iff.2 fun a => ?_)
  refine ⟨min (D.exists_common_coordinate_indexing a) (2 * D.arithmetic_compatibility_of_three_comparisons + 1), Set.mem_Iic.2 (min_le_right _ _), SaturatedSiegelFamilyData.ext (funext fun e' => ?_)⟩
  simp only [model_at_level, map_product_le_add_degree_1]
  rw [min_assoc, min_self]
theorem model_antitone : Antitone fun a => D.model_at_level (D.exists_common_coordinate_indexing a) := fun _ _ h => D.degree_bound_monotone_1 (D.coordinate_index_antitone h)
theorem model_eq_of_same_level (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.model_at_level (D.exists_common_coordinate_indexing s) = D.model_at_level (D.exists_common_coordinate_indexing a) :=
  (D.coordinate_index_left_locally_constant a).imp fun _ h => ⟨h.1, fun s hs => by rw [h.2 s hs]⟩
theorem model_eq_top : ∃ a, D.model_at_level (D.exists_common_coordinate_indexing a) = SaturatedSiegelFamilyData.const ⊤ :=
  ⟨-D.arithmetic_compatibility_of_three_comparisons, SaturatedSiegelFamilyData.ext (funext fun e => (D.degree_map_eq_top D.twice_bound_lt_coordinate_index e).trans (SaturatedSiegelFamilyData.const_top_apply e).symm)⟩
theorem model_eq_bot : ∃ a, D.model_at_level (D.exists_common_coordinate_indexing a) = SaturatedSiegelFamilyData.const ⊥ :=
  ⟨D.arithmetic_compatibility_of_three_comparisons + 1, SaturatedSiegelFamilyData.ext (funext fun e => (D.coordinate_index_above_bound ▸ D.filtered_piece_zero_eq_bot e).trans (SaturatedSiegelFamilyData.const_bot_apply e).symm)⟩
def exi_107 : FixedPairDecomposition M :=
  ⟨fun a => D.model_at_level (D.exists_common_coordinate_indexing a), D.finite_range_level_models, fun _ => D.polynomial_measure_at_level_1 _, D.model_antitone, D.model_eq_of_same_level, D.model_eq_top, D.model_eq_bot⟩
abbrev h (D : Data_1 M k) (h_arg_7201 : M.paired_integrals_eq_diagonal = 1) : FixedPairDecomposition M := D.exi_107
end Data_1
end weighted_atlas_transform
end Ari_102
