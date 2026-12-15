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

theorem rectangular_matrix_image_bound (e : ℕ) : D.map_111 e = ⨅ v, (exists_common_integral_basis (D.z v) (D.R v)).exi_108 (induced_rectangular_matrix (D.g v) (2 * D.R v) e) := by
  rw [degree_filtration_eq_iinf]
  refine iInf_congr fun v => PolynomialMatrices_2.rectangular_matrix_bound (D.det v) (D.projective_kobayashi_chain_mono v) ?_ e
  rw [← (D.int v).2.1]
  congr 1
  push_cast
  ring

theorem divisor_degree_bound_1 : Inv_100.divisor_degree_bound D.map_111 := fun α β e =>
  le_iInf fun v => (int_102.Sub.map_monomial_1 _ (iInf_le _ v)).trans (PolynomialMatrices_2.divisor_degree_bound_of_monotone (D.det v) (D.projective_kobayashi_chain_mono v) α β e)

private theorem linear_form_map_eq_filtration {α β : K} (h : ∀ v, D.g v 0 0 * β - D.g v 0 1 * α ≠ 0) (e : ℕ) :
    (D.map_111 (e + 1)).exi_108 (linear_form_mul_matrix α β e) = D.map_111 e := by
  rw [degree_filtration_eq_iinf, degree_filtration_eq_iinf, Fin_101.comap_finite_infimum]
  exact iInf_congr fun v => PolynomialMatrices_2.map_linear_form_matrix (D.det v) (D.projective_kobayashi_chain_mono v) (h v) e

theorem pullback_degree_filtration_eq {α β : K} (h : D.uniform_polynomial_criterion (β, -α)) (e : ℕ) : (D.map_111 (e + 1)).exi_108 (linear_form_mul_matrix α β e) = D.map_111 e :=
  D.linear_form_map_eq_filtration (fun v h0 => h.2 v (by simp only [polynomial_expression_bound_map_of_monomials]; linear_combination h0)) e

private theorem linear_form_preimage_eq_filtration {p : K × K} (hp : D.uniform_polynomial_criterion p) (e : ℕ) :
    (D.map_111 (e + 1)).exi_108 (linear_form_mul_matrix p.2 (-p.1) e) = D.map_111 e :=
  D.linear_form_map_eq_filtration (fun v h0 => hp.2 v (by simp only [polynomial_expression_bound_map_of_monomials]; linear_combination -h0)) e

private theorem twice_bound_eq_sum_twice : 2 * D.arithmetic_compatibility_of_three_comparisons = ∑ v, 2 * D.R v := by rw [arithmetic_compatibility_of_three_comparisons, Finset.mul_sum]

private theorem nat_degree_composite_le : D.composite_factor_eq_mul.natDegree ≤ 2 * D.arithmetic_compatibility_of_three_comparisons := by
  rw [twice_bound_eq_sum_twice]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => PolynomialMatrices_1.nat_degree_row_pow_le _ _ _)

private theorem submodule_matrix_image_bound (e : ℕ) : int_102.Sub.exi_108 (M := M.toint_102) (rectangular_polynomial_matrix D.composite_factor_eq_mul e (e + 2 * D.arithmetic_compatibility_of_three_comparisons)) ⊥ = ⊥ :=
  polynomial_matrix_map_bound (PolynomialMatrixAction.product_ne_zero (fun v => 2 * D.R v) D.det) e _ D.nat_degree_composite_le

private theorem filtration_map_comparison (e : ℕ) :
    int_102.Sub.map (M := M.toint_102) (PolynomialMatrixAction.confluent_evaluation_matrix D.g (fun v => 2 * D.R v) (e + 2 * D.arithmetic_compatibility_of_three_comparisons)) ⊤ = ⊤ ∧
      int_102.Sub.exi_108 (M := M.toint_102) (PolynomialMatrixAction.confluent_evaluation_matrix D.g (fun v => 2 * D.R v) (e + 2 * D.arithmetic_compatibility_of_three_comparisons)) ⊥ =
        int_102.Sub.map (rectangular_polynomial_matrix D.composite_factor_eq_mul e (e + 2 * D.arithmetic_compatibility_of_three_comparisons)) ⊤ := by
  rw [twice_bound_eq_sum_twice]
  exact distinct_transform_block_matrix D.g D.det D.exists_uniform_weight_relation _ e

private theorem matrix_map_bound (e : ℕ) : D.map_111 e = (PolynomialMatrixAction.sigma_submodule (fun v => 2 * D.R v) fun v =>
    exists_common_integral_basis (D.z v) (D.R v)).exi_108 (PolynomialMatrixAction.confluent_evaluation_matrix D.g (fun v => 2 * D.R v) e) := by
  rw [PolynomialMatrixAction.induced_matrix_bound, rectangular_matrix_image_bound]

theorem map_congruence_submodule (e : ℕ) :
    int_102.Sub.map (M := M.toint_102) (rectangular_polynomial_matrix D.composite_factor_eq_mul e (e + 2 * D.arithmetic_compatibility_of_three_comparisons)) ⊤ ≤ D.map_111 (e + 2 * D.arithmetic_compatibility_of_three_comparisons) := by
  rw [← (D.filtration_map_comparison e).2, matrix_map_bound]
  exact int_102.Sub.monotone_setoid_comap _ bot_le

private theorem coefficient_matrix_map_eq_top (e : ℕ) : (D.map_111 (e + 2 * D.arithmetic_compatibility_of_three_comparisons)).exi_108 (rectangular_polynomial_matrix D.composite_factor_eq_mul e (e + 2 * D.arithmetic_compatibility_of_three_comparisons)) = ⊤ :=
  eq_top_iff.2 (int_102.Sub.map_le_iff_le_comap_2.1 (D.map_congruence_submodule e))

private theorem finite_place_approximation (p : K × K) (A : M.Sub (Fin 0)) : A.map (binary_monomial_row p 0) = ⊥ := by
  rw [int_102.Sub.sub_eq_of_is_empty A ⊥, int_102.Sub.map_bot_1]

theorem weighted_sum_bound_2 (e : ℕ) :
    Fin_101.eta_100 (D.map_111 (e + 2 * D.arithmetic_compatibility_of_three_comparisons)) = e * M.paired_integrals_eq_diagonal + ∑ v, ((D.z v).mul_volume_ball_le_lintegral_of_circle_average + D.R v * M.paired_integrals_eq_diagonal) := by
  rw [PolynomialMatrixAction.ratio_multiplier_invariant (D.submodule_matrix_image_bound e) (D.filtration_map_comparison e).2, coefficient_matrix_map_eq_top, Fin_101.rank_top_eq_card,
    matrix_map_bound, int_102.Sub.map_inf_preimage_eq, (D.filtration_map_comparison e).1, top_inf_eq, PolynomialMatrixAction.rank_direct_sum, Fintype.card_fin, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [exists_common_integral_basis, rank_direct_sum_eq_sum, (D.int v).projection_coloring_eq]
  exact Fin.sum_univ_eq_sum_range (fun i => Fin_101.eta_100 ((D.z v).step (D.R v - i))) _

private theorem representation_eq_diagonal_of_large {e : ℕ} (he : 2 * D.arithmetic_compatibility_of_three_comparisons < e) : D.lie_representation_of_adjoint_generation e = M.paired_integrals_eq_diagonal := by
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 + 2 * D.arithmetic_compatibility_of_three_comparisons := ⟨e - 1 - 2 * D.arithmetic_compatibility_of_three_comparisons, by omega⟩
  rw [lie_representation_of_adjoint_generation, show n + 1 + 2 * D.arithmetic_compatibility_of_three_comparisons - 1 = n + 2 * D.arithmetic_compatibility_of_three_comparisons by omega, weighted_sum_bound_2, weighted_sum_bound_2]
  push_cast
  ring

theorem rank_map_eval_eq {p : K × K} (hp : D.uniform_polynomial_criterion p) (e : ℕ) :
    Fin_101.eta_100 (M := M) ((D.map_111 e).map (binary_monomial_row p e)) = D.lie_representation_of_adjoint_generation e := by
  cases e with
  | zero => simp [finite_place_approximation, lie_representation_of_adjoint_generation, Fin_101.bottom_weight_eq_zero]
  | succ e =>
    rw [lie_representation_of_adjoint_generation, MatrixPolynomials.bounded_multiplier_invariant hp.1 (D.map_111 (e + 1)), D.linear_form_preimage_eq_filtration hp e, Nat.add_sub_cancel]
    ring

theorem monotone_binary_monomial_image {p : K × K} (hp : p ≠ 0) : Monotone fun e => (D.map_111 e).map (binary_monomial_row p e) :=
  MatrixPolynomials.eval_mem_complexity_filtration_1 D.divisor_degree_bound_1 hp

theorem binary_monomial_map_eq_top {p : K × K} (hp : D.uniform_polynomial_criterion p) {e : ℕ} (he : 2 * D.arithmetic_compatibility_of_three_comparisons < e) : (D.map_111 e).map (binary_monomial_row p e) = ⊤ :=
  Fin_101.eq_of_le_of_rank_ge le_top (by simp [D.rank_map_eval_eq hp, D.representation_eq_diagonal_of_large he, Fin_101.rank_top_eq_card])

private theorem coordinate_index_antitone : Antitone D.exists_common_coordinate_indexing := fun a b h =>
  Int.toNat_le_toNat (by have := Int.ceil_mono h; omega)

private theorem coordinate_index_left_locally_constant (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.exists_common_coordinate_indexing s = D.exists_common_coordinate_indexing a :=
  ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => by
    have h : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    simp only [exists_common_coordinate_indexing, h]⟩

private theorem twice_bound_lt_coordinate_index : 2 * D.arithmetic_compatibility_of_three_comparisons < D.exists_common_coordinate_indexing (-D.arithmetic_compatibility_of_three_comparisons) := by
  simp only [exists_common_coordinate_indexing, Int.ceil_neg, Int.floor_natCast]
  omega

private theorem coordinate_index_above_bound : D.exists_common_coordinate_indexing (D.arithmetic_compatibility_of_three_comparisons + 1) = 0 := by
  simp [exists_common_coordinate_indexing]

theorem binary_row_image_bound (p : K × K) (hp : D.uniform_polynomial_criterion p) : IsCompleteFiltration fun a => (D.map_111 (D.exists_common_coordinate_indexing a)).map (binary_monomial_row p _) :=
  IsCompleteFiltration.complete_filtration_of_local_constancy (fun _ _ h => D.monotone_binary_monomial_image hp.1 (D.coordinate_index_antitone h))
    (fun a => (D.coordinate_index_left_locally_constant a).imp fun _ ⟨hε, h⟩ => ⟨hε, fun s hs => by rw [h s hs]⟩)
    ⟨-D.arithmetic_compatibility_of_three_comparisons, D.binary_monomial_map_eq_top hp D.twice_bound_lt_coordinate_index⟩ ⟨D.arithmetic_compatibility_of_three_comparisons + 1, D.coordinate_index_above_bound ▸ finite_place_approximation p _⟩
open Classical in
def exi_113 (p : K × K) : M.F := if hp : D.uniform_polynomial_criterion p then (D.binary_row_image_bound p hp).adjoint_sub_eq_smul_imaginary_unit else 0
theorem step_eq_map_binary_monomial {p : K × K} (hp : D.uniform_polynomial_criterion p) (a : ℝ) : (D.exi_113 p).step a = (D.map_111 (D.exists_common_coordinate_indexing a)).map (binary_monomial_row p _) := by
  simp [exi_113, hp]

theorem add_degree_diagonal (e : ℕ) : D.map_product_le_add_degree e e = D.map_111 e := PolynomialMatrices_2.bounded_adjoin_representation_generator _
theorem product_degree_le_filtration {e e' : ℕ} (h : e ≤ e') : D.map_product_le_add_degree e e' ≤ D.map_111 e' :=
  PolynomialMatrices_2.specialized_block_bound_monotone D.divisor_degree_bound_1 h

private theorem monomial_row_image_stable {p : K × K} (hp : p ≠ 0) {e e' : ℕ} (h : e ≤ e') :
    (D.map_product_le_add_degree e e').map (binary_monomial_row p e') = (D.map_111 e).map (binary_monomial_row p e) := PolynomialMatrices_2.map_block_binary_monomial hp h

private theorem composite_factor_ne_zero {p : K × K} (hp : D.uniform_polynomial_criterion p) : PolynomialMatrices_1.val p (2 * D.arithmetic_compatibility_of_three_comparisons) D.composite_factor_eq_mul ≠ 0 := by
  have key : ∀ s : Finset (Fin k), PolynomialMatrices_1.val p (∑ v ∈ s, 2 * D.R v)
      (∏ v ∈ s, matrix_row_polynomial (D.g v) 0 ^ (2 * D.R v)) = ∏ v ∈ s, D.polynomial_expression_bound_map_of_monomials v p ^ (2 * D.R v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [PolynomialMatrices_1.generating_point_specialization]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, PolynomialMatrices_1.residue_congr_mul p
        (PolynomialMatrices_1.nat_degree_row_pow_le _ _ _) ((natDegree_prod_le _ _).trans
          (Finset.sum_le_sum fun v _ => PolynomialMatrices_1.nat_degree_row_pow_le _ _ _)), ih,
        PolynomialMatrices_1.val_row_polynomial_pow]; rfl
  rw [twice_bound_eq_sum_twice, composite_factor_eq_mul, key]
  exact Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hp.2 v)

private theorem valuation_comparison_bound_1 (e : ℕ) {e' : ℕ} (h : e' ≠ 0) : min e (2 * D.arithmetic_compatibility_of_three_comparisons + 1) ≤ e' + 2 * D.arithmetic_compatibility_of_three_comparisons := by
  omega

private theorem monomial_row_image_le {p : K × K} (hp : D.uniform_polynomial_criterion p) (e e' : ℕ) :
    (D.map_product_le_add_degree_1 e e').map (binary_monomial_row p e') ≤ (D.map_111 e).map (binary_monomial_row p e) := by
  rcases Nat.eq_zero_or_pos e' with rfl | h
  · exact (finite_place_approximation p _).trans_le bot_le
  dsimp only [map_product_le_add_degree_1]
  rw [← int_102.Sub.map_unit_smul (D.composite_factor_ne_zero hp).isUnit (binary_monomial_row p e'),
    ← PolynomialMatrices_2.monomial_row_mul_coefficient_matrix p D.nat_degree_composite_le (e := e') (e' := e' + 2 * D.arithmetic_compatibility_of_three_comparisons) rfl, ← int_102.Sub.ring_map_comp_compatible]
  refine (int_102.Sub.map_monomial_1 _ (int_102.Sub.map_comap_le_1 _ _)).trans ?_
  rw [D.monomial_row_image_stable hp.1 (D.valuation_comparison_bound_1 e h.ne')]
  exact D.monotone_binary_monomial_image hp.1 (min_le_left _ _)

private theorem composite_factor_valuation_bound (α β : K) (e : ℕ) : rectangular_polynomial_matrix D.composite_factor_eq_mul (e + 1) (e + 2 * D.arithmetic_compatibility_of_three_comparisons + 1) * linear_form_mul_matrix α β e =
    linear_form_mul_matrix α β (e + 2 * D.arithmetic_compatibility_of_three_comparisons) * rectangular_polynomial_matrix D.composite_factor_eq_mul e (e + 2 * D.arithmetic_compatibility_of_three_comparisons) := by
  have := D.nat_degree_composite_le
  have := PolynomialMatrixAction.nat_degree_linear_factor_le_one α β
  rw [affine_matrix_eq_coeff_matrix, affine_matrix_eq_coeff_matrix, PolynomialMatrixAction.polynomial_coefficient_matrix_mul, PolynomialMatrixAction.polynomial_coefficient_matrix_mul, mul_comm D.composite_factor_eq_mul] <;> omega

variable [Infinite K]

set_option linter.unusedSectionVars false in
theorem degree_bound_monotone_1 : Monotone D.map_product_le_add_degree_1 := fun e e₂ h e' => by
  rcases Nat.eq_zero_or_pos e' with rfl | lie_bracket_eq_zero_of_ne
  · exact (int_102.Sub.sub_eq_of_is_empty _ _).le
  have h₁ := min_le_min_right (2 * D.arithmetic_compatibility_of_three_comparisons + 1) h
  exact int_102.Sub.monotone_setoid_comap _ ((PolynomialMatrices_2.block_specialization_le_iterate h₁ (D.valuation_comparison_bound_1 e₂ lie_bracket_eq_zero_of_ne.ne')).trans
    (PolynomialMatrices_2.matrix_subspace_mono (D.product_degree_le_filtration h₁) _))

set_option linter.unusedSectionVars false in
theorem filtered_piece_zero_eq_bot (e' : ℕ) : D.map_product_le_add_degree_1 0 e' = ⊥ := by
  dsimp only [map_product_le_add_degree_1]
  rw [Nat.zero_min]
  simp only [map_product_le_add_degree, int_102.Sub.sub_eq_of_is_empty (D.map_111 0) ⊥, int_102.Sub.map_bot_1, iSup_bot, D.submodule_matrix_image_bound]

set_option linter.unusedSectionVars false in
theorem generated_polynomial_filtrations {𝒰 : Set (M.Sub Unit)} (h : ∀ v a, int_102.GeneratedSublattice 𝒰 Unit ((D.z v).step a)) (e e' : ℕ) :
    int_102.GeneratedSublattice 𝒰 (Fin e') (D.map_product_le_add_degree_1 e e') ∧ int_102.GeneratedSublattice 𝒰 (Fin e') (D.map_111 e') := by
  have hG : ∀ n, int_102.GeneratedSublattice 𝒰 (Fin n) (D.map_111 n) := fun n =>
    PolynomialMatrices_2.generated_sublattice_finset_inf fun v => .map _ (PolynomialMatrices_2.generated_sublattice_finset_inf fun j => .comap _ (h v _))
  exact ⟨.comap _ (PolynomialMatrices_2.generated_sublattice_isup fun i => .map _ (hG _)), hG e'⟩


private theorem exists_between_not_mem {α β : K} (h : (α, β) ≠ 0) : ∃ p, D.uniform_polynomial_criterion p ∧ α * p.1 + β * p.2 ≠ 0 := by
  have wed_100 : ∀ v, (D.g v 0 0, D.g v 0 1) ≠ 0 := fun v h0 => D.det v (by simp_all [Matrix.det_fin_two])
  obtain ⟨s, hs, hs'⟩ := ((MatrixPolynomials.ratio_linear_combination_ne_zero h).and
    (Filter.eventually_all.2 fun v => MatrixPolynomials.ratio_linear_combination_ne_zero (wed_100 v))).exists
  exact ⟨field_range_le_of_ratios_generate s, ⟨one_point_factor_ne_zero s, hs'⟩, hs⟩

private theorem exists_uniform_polynomial : ∃ p, D.uniform_polynomial_criterion p :=
  (D.exists_between_not_mem (α := 1) (β := 0) (by simp)).imp fun _ h => h.1

theorem linear_form_image_stable {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    D.map_product_le_add_degree e (e' + 1) ⊓ (D.map_111 e').map (linear_form_mul_matrix α β e') = (D.map_product_le_add_degree e e').map (linear_form_mul_matrix α β e') := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  obtain ⟨q, hq, hq'⟩ := D.exists_between_not_mem h
  have hg : (!![α, β; -q.2, q.1]).det ≠ 0 := by simpa [Matrix.det_fin_two_of] using hq'
  have hs : PolynomialMatrixAction.PolynomialComapCompatibility D.map_111 (matrix_row_polynomial !![α, β; -q.2, q.1] 1) 1 := ⟨PolynomialMatrices_1.matrix_row_nat_degree_le_one _ _, by
    rintro n _ rfl
    rw [show matrix_row_polynomial !![α, β; -q.2, q.1] 1 = C (-q.2) * X + C q.1 from rfl, ← affine_matrix_eq_coeff_matrix]
    exact D.pullback_degree_filtration_eq (by simpa using hq) n⟩
  refine le_antisymm (PolynomialMatrices_2.block_le_linear_form_image hg D.divisor_degree_bound_1 hs e j)
    (le_inf ?_ (int_102.Sub.map_monomial_1 _ (D.product_degree_le_filtration he)))
  rw [affine_matrix_eq_coeff_matrix]
  exact PolynomialMatrices_2.coefficient_matrix_map_le he (by have := PolynomialMatrixAction.nat_degree_linear_factor_le_one α β; omega)

private theorem linear_form_preimage_inf_filtration {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    (D.map_product_le_add_degree e (e' + 1)).exi_108 (linear_form_mul_matrix α β e') ⊓ D.map_111 e' = D.map_product_le_add_degree e e' := by
  refine le_antisymm ?_ (le_inf (int_102.Sub.map_le_iff_le_comap_2.1 (le_inf_iff.1 (D.linear_form_image_stable h he).ge).1) (D.product_degree_le_filtration he))
  have h1 := int_102.Sub.monotone_setoid_comap (linear_form_mul_matrix α β e') (D.linear_form_image_stable h he).le
  rw [int_102.Sub.comap_inf_1, int_102.Sub.inf_comap_map_eq_sup, int_102.Sub.inf_comap_map_eq_sup, MatrixPolynomials.linear_form_preimage_bot h, sup_bot_eq, sup_bot_eq] at h1
  exact h1

private theorem linear_form_preimage_of_criterion {p : K × K} (hp : D.uniform_polynomial_criterion p) {e e' : ℕ} (he : e ≤ e') :
    (D.map_product_le_add_degree e (e' + 1)).exi_108 (linear_form_mul_matrix p.2 (-p.1) e') = D.map_product_le_add_degree e e' := by
  rw [← D.linear_form_preimage_inf_filtration (MatrixPolynomials.rotated_pair_ne_zero hp.1) he, left_eq_inf, ← D.linear_form_preimage_eq_filtration hp e']
  exact int_102.Sub.monotone_setoid_comap _ (D.product_degree_le_filtration (Nat.le_succ_of_le he))

theorem level_measure_formula (e j : ℕ) : Fin_101.eta_100 (D.map_product_le_add_degree e (e + j)) = Fin_101.eta_100 (D.map_111 e) + j * D.lie_representation_of_adjoint_generation e := by
  obtain ⟨p, hp⟩ := D.exists_uniform_polynomial
  induction j with
  | zero => simp [add_degree_diagonal]
  | succ j ih =>
    rw [← add_assoc, MatrixPolynomials.bounded_multiplier_invariant hp.1, D.linear_form_preimage_of_criterion hp (Nat.le_add_right e j), ih,
      D.monomial_row_image_stable hp.1 (by omega), D.rank_map_eval_eq hp]
    push_cast
    ring

private theorem filtration_growth_bound {e e' : ℕ} (h : e ≤ e') :
    Fin_101.eta_100 (D.map_product_le_add_degree e e') = Fin_101.eta_100 (D.map_111 e) + (e' - e : ℕ) * D.lie_representation_of_adjoint_generation e := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [level_measure_formula, Nat.add_sub_cancel_left]

private theorem product_map_eq_filtration {e e' : ℕ} (he : 2 * D.arithmetic_compatibility_of_three_comparisons < e) (h : e ≤ e') : D.map_product_le_add_degree e e' = D.map_111 e' := by
  refine Fin_101.eq_of_le_of_rank_ge (D.product_degree_le_filtration h) ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [level_measure_formula, D.representation_eq_diagonal_of_large he]
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 2 * D.arithmetic_compatibility_of_three_comparisons := ⟨e - 2 * D.arithmetic_compatibility_of_three_comparisons, by omega⟩
  rw [show n + 2 * D.arithmetic_compatibility_of_three_comparisons + j = n + j + 2 * D.arithmetic_compatibility_of_three_comparisons by omega, weighted_sum_bound_2, weighted_sum_bound_2]
  push_cast
  linarith

theorem degree_filtration_saturated (e : ℕ) : (D.map_product_le_add_degree_1 e).IsSaturated_1 := by
  intro α β e' h
  rcases Nat.eq_zero_or_pos e' with rfl | lie_bracket_eq_zero_of_ne
  · exact int_102.Sub.sub_eq_of_is_empty _ _
  dsimp only [map_product_le_add_degree_1]
  rw [show e' + 1 + 2 * D.arithmetic_compatibility_of_three_comparisons = e' + 2 * D.arithmetic_compatibility_of_three_comparisons + 1 by omega, int_102.Sub.matrix_pullback_comp, composite_factor_valuation_bound, ← int_102.Sub.matrix_pullback_comp,
    ← D.linear_form_preimage_inf_filtration h (D.valuation_comparison_bound_1 e lie_bracket_eq_zero_of_ne.ne'), int_102.Sub.comap_inf_1, coefficient_matrix_map_eq_top, inf_top_eq]

theorem degree_map_eq_top {e : ℕ} (he : 2 * D.arithmetic_compatibility_of_three_comparisons < e) (e' : ℕ) : D.map_product_le_add_degree_1 e e' = ⊤ := by
  rcases Nat.eq_zero_or_pos e' with rfl | lie_bracket_eq_zero_of_ne
  · exact int_102.Sub.sub_eq_of_is_empty _ _
  dsimp only [map_product_le_add_degree_1]
  rw [min_eq_right he, D.product_map_eq_filtration (by omega) (by omega), coefficient_matrix_map_eq_top]

theorem degree_bound_le_of_le_1 {e e' : ℕ} (h : e ≤ e') : D.map_product_le_add_degree e e' ≤ D.map_product_le_add_degree_1 e e' := by
  refine int_102.Sub.map_le_iff_le_comap_2.1 ?_
  rcases le_or_gt e (2 * D.arithmetic_compatibility_of_three_comparisons + 1) with h2 | h2
  · rw [min_eq_left h2]
    exact PolynomialMatrices_2.coefficient_matrix_map_le h (by have := D.nat_degree_composite_le; omega)
  · rw [min_eq_right h2.le, D.product_map_eq_filtration (e := 2 * D.arithmetic_compatibility_of_three_comparisons + 1) (e' := e' + 2 * D.arithmetic_compatibility_of_three_comparisons) (by omega) (by omega)]
    exact (int_102.Sub.map_monomial_1 _ le_top).trans (D.map_congruence_submodule e')

theorem degree_piece_le_of_le {e e' : ℕ} (h : e' ≤ e) : D.map_111 e' ≤ D.map_product_le_add_degree_1 e e' :=
  (D.add_degree_diagonal e').ge.trans ((D.degree_bound_le_of_le_1 le_rfl).trans (D.degree_bound_monotone_1 h e'))

def model_at_level (e : ℕ) : SaturatedSiegelFamilyData M := ⟨D.map_product_le_add_degree_1 e, D.degree_filtration_saturated e⟩

theorem fiber_eq_map_binary_monomial (e : ℕ) {p : K × K} (hp : D.uniform_polynomial_criterion p) : (D.model_at_level e).exi_113 p = (D.map_111 e).map (binary_monomial_row p e) :=
  le_antisymm (iSup_le fun e' => D.monomial_row_image_le hp e e')
    (le_iSup_of_le e (int_102.Sub.map_monomial_1 _ (D.degree_piece_le_of_le le_rfl)))

theorem polynomial_rank_eq (e : ℕ) : (D.model_at_level e).exi_111 = D.lie_representation_of_adjoint_generation e := by
  obtain ⟨p, hp⟩ := D.exists_uniform_polynomial
  rw [← SaturatedSiegelFamilyData.fiber_rank_eq _ hp.1, D.fiber_eq_map_binary_monomial e hp, D.rank_map_eval_eq hp]

theorem polynomial_measure_at_level_1 (e : ℕ) : (D.model_at_level e).polynomial_measure_principle := by
  have hb : ∀ j, ((e + j : ℕ) : ℝ) * (D.model_at_level e).exi_111 - Fin_101.eta_100 ((D.model_at_level e).b (e + j)) ≤
      e * D.lie_representation_of_adjoint_generation e - Fin_101.eta_100 (D.map_111 e) := fun j => by
    have := Fin_101.ratio_multiplier_mono (D.degree_bound_le_of_le_1 (Nat.le_add_right e j))
    rw [level_measure_formula] at this
    rw [polynomial_rank_eq]
    show _ - Fin_101.eta_100 (D.map_product_le_add_degree_1 e (e + j)) ≤ _
    push_cast
    linarith
  refine ⟨e * D.lie_representation_of_adjoint_generation e - Fin_101.eta_100 (D.map_111 e), ?_⟩
  rintro _ ⟨e', rfl⟩
  rcases le_total e' e with h | h
  · exact (SaturatedSiegelFamilyData.rank_difference_bound _ h).trans (hb 0)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact hb j

theorem fiber_eq_map_binary_monomial_1 (e : ℕ) {p : K × K} (hp : p ≠ 0) : (D.model_at_level e).exi_113 p = (D.map_product_le_add_degree_1 e e).map (binary_monomial_row p e) := by
  obtain ⟨q, hq⟩ := D.exists_uniform_polynomial
  have hlg : ∀ p : K × K, p ≠ 0 → Fin_101.eta_100 (M := M) ((D.map_product_le_add_degree_1 e e).map (binary_monomial_row p e)) =
      Fin_101.eta_100 (D.map_product_le_add_degree_1 e e) - Fin_101.eta_100 (D.map_product_le_add_degree_1 e (e - 1)) := fun p hp => by
    cases e with
    | zero => simp [finite_place_approximation, Fin_101.bottom_weight_eq_zero]
    | succ e => exact SaturatedSiegelFamilyData.eventually_exists_ratio_multiplier_1 (D.model_at_level (e + 1)) hp e
  have hq' : (D.map_product_le_add_degree_1 e e).map (binary_monomial_row q e) = (D.map_111 e).map (binary_monomial_row q e) :=
    le_antisymm (D.monomial_row_image_le hq e e) (int_102.Sub.map_monomial_1 _ (D.degree_piece_le_of_le le_rfl))
  refine (Fin_101.eq_of_le_of_rank_ge (le_iSup_of_le e le_rfl) ?_).symm
  show Fin_101.eta_100 ((D.model_at_level e).exi_113 p) ≤ Fin_101.eta_100 ((D.map_product_le_add_degree_1 e e).map (binary_monomial_row p e))
  rw [SaturatedSiegelFamilyData.fiber_rank_eq _ hp, polynomial_rank_eq, hlg p hp, ← hlg q hq.1, hq', D.rank_map_eval_eq hq]

private theorem row_power_matrix_map_eq {g : Matrix (Fin 2) (Fin 2) K} (hoff : D.uniform_polynomial_criterion (matrix_coordinate_pair g)) {e e' : ℕ} (he : e ≤ e')
    (q : ℕ) : (D.map_product_le_add_degree e (e' + q)).exi_108 (rectangular_polynomial_matrix (matrix_row_polynomial g 0 ^ q) e' (e' + q)) = D.map_product_le_add_degree e e' := by
  induction q with
  | zero => simp [PolynomialMatrixAction.coefficient_matrix_one_diag, int_102.Sub.comap_valuation_eq_one_iff_3]
  | succ q ih =>
    have h := D.linear_form_preimage_of_criterion hoff (he.trans (Nat.le_add_right e' q))
    simp only [matrix_coordinate_pair, neg_neg] at h
    rw [← add_assoc, pow_succ', ← PolynomialMatrixAction.polynomial_coefficient_matrix_mul (matrix_row_polynomial g 0) (e := e') (e' := e' + q)
      (by have := PolynomialMatrices_1.nat_degree_row_pow_le g 0 q; omega), ← int_102.Sub.matrix_pullback_comp,
      show rectangular_polynomial_matrix (matrix_row_polynomial g 0) (e' + q) (e' + q + 1) = linear_form_mul_matrix (g 0 0) (g 0 1) (e' + q) by rw [affine_matrix_eq_coeff_matrix]; rfl, h, ih]

theorem model_map_induced_matrix {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D.uniform_polynomial_criterion (matrix_coordinate_pair g)) (e q j : ℕ) (hj : q ≤ j) :
    (D.map_product_le_add_degree e (e + j)).map (induced_rectangular_matrix g q _) = (D.model_at_level e).exists_glued_residue_data g q := by
  refine Fin_101.eq_of_le_of_rank_ge ?_ ?_
  · rw [PolynomialMatrixAction.map_induced_rectangular_matrix hg]
    exact le_iSup_of_le (e + j) (int_102.Sub.map_monomial_1 _ (int_102.Sub.monotone_setoid_comap _ (D.degree_bound_le_of_le_1 (Nat.le_add_right e j))))
  obtain ⟨n, hn, smo_100⟩ : ∃ n, e + j = n + q ∧ e ≤ n := ⟨e + j - q, by omega, by omega⟩
  rw [SaturatedSiegelFamilyData.rank_glued_eq_mul _ hg, polynomial_rank_eq, hn]
  have h1 := Fin_101.weight_eq_map_add_inf_ker (induced_rectangular_matrix g q (n + q)) (D.map_product_le_add_degree e (n + q))
  rw [PolynomialMatrices_2.comap_bot_eq_map_row_pow hg, inf_comm, ← int_102.Sub.map_inf_preimage_eq, PolynomialMatrixAction.subspace_bound_of_trivial_kernel (polynomial_matrix_map_bound
    (pow_ne_zero _ (PolynomialMatrices_1.matrix_row_ne_zero_of_det_ne_zero hg)) n q (PolynomialMatrices_1.nat_degree_row_pow_le g 0 q)),
    D.row_power_matrix_map_eq hoff smo_100, D.filtration_growth_bound (by omega : e ≤ n + q), D.filtration_growth_bound smo_100,
    show n + q - e = n - e + q by omega] at h1
  push_cast at h1
  linarith

theorem model_at_level_le {e : ℕ} {𝔟 : SaturatedSiegelFamilyData M} (h : D.map_111 e ≤ 𝔟.b e) : D.model_at_level e ≤ 𝔟 := by
  have key : ∀ E i, E + i = e → D.map_111 E ≤ 𝔟.b E := by
    rintro E i rfl
    rw [← (PolynomialMatrixAction.PolynomialComapCompatibility.polynomial_size_x_pow 𝔟.sat i).comap_eq E (E + i) rfl]
    exact int_102.Sub.map_le_iff_le_comap_2.1 ((PolynomialMatrixAction.map_shift_le D.divisor_degree_bound_1 E i i le_rfl).trans h)
  refine SaturatedSiegelFamilyData.le_iff_pointwise.2 fun e' => ?_
  rcases Nat.eq_zero_or_pos e' with rfl | lie_bracket_eq_zero_of_ne
  · exact (int_102.Sub.sub_eq_of_is_empty _ _).le
  rw [← (PolynomialMatrixAction.row_polynomial_product_comap_compatibility 𝔟 (fun v => 2 * D.R v) D.det).comap_eq e' (e' + 2 * D.arithmetic_compatibility_of_three_comparisons) (by rw [twice_bound_eq_sum_twice])]
  exact int_102.Sub.monotone_setoid_comap _ ((PolynomialMatrices_2.matrix_subspace_mono (key _ (e - min e (2 * D.arithmetic_compatibility_of_three_comparisons + 1)) (by omega)) _).trans
    (PolynomialMatrices_2.specialized_block_bound_monotone 𝔟.sat.mul (D.valuation_comparison_bound_1 e lie_bracket_eq_zero_of_ne.ne')))

theorem finite_range_level_models : (Set.range fun a => D.model_at_level (D.exists_common_coordinate_indexing a)).Finite :=
  ((Set.finite_Iic (2 * D.arithmetic_compatibility_of_three_comparisons + 1)).image D.model_at_level).subset (by
    rintro _ ⟨a, rfl⟩
    refine ⟨min (D.exists_common_coordinate_indexing a) _, Set.mem_Iic.2 (min_le_right _ _), ?_⟩
    ext1
    funext e'
    simp only [model_at_level, map_product_le_add_degree_1, min_assoc, min_self])
theorem model_antitone : Antitone fun a => D.model_at_level (D.exists_common_coordinate_indexing a) :=
  fun _ _ h => SaturatedSiegelFamilyData.le_iff_pointwise.2 (D.degree_bound_monotone_1 (D.coordinate_index_antitone h))
theorem model_eq_of_same_level (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.model_at_level (D.exists_common_coordinate_indexing s) = D.model_at_level (D.exists_common_coordinate_indexing a) :=
  (D.coordinate_index_left_locally_constant a).imp fun _ ⟨hε, h⟩ => ⟨hε, fun s hs => by rw [h s hs]⟩
theorem model_eq_top : ∃ a, D.model_at_level (D.exists_common_coordinate_indexing a) = SaturatedSiegelFamilyData.const ⊤ :=
  ⟨-D.arithmetic_compatibility_of_three_comparisons, SaturatedSiegelFamilyData.ext (funext fun e' => (D.degree_map_eq_top D.twice_bound_lt_coordinate_index e').trans (SaturatedSiegelFamilyData.const_top_apply e').symm)⟩
theorem model_eq_bot : ∃ a, D.model_at_level (D.exists_common_coordinate_indexing a) = SaturatedSiegelFamilyData.const ⊥ :=
  ⟨D.arithmetic_compatibility_of_three_comparisons + 1, SaturatedSiegelFamilyData.ext (funext fun e' => by rw [D.coordinate_index_above_bound]; exact (D.filtered_piece_zero_eq_bot e').trans (SaturatedSiegelFamilyData.const_bot_apply e').symm)⟩
def exi_107 : FixedPairDecomposition M :=
  ⟨fun a => D.model_at_level (D.exists_common_coordinate_indexing a), D.finite_range_level_models, fun _ => D.polynomial_measure_at_level_1 _, D.model_antitone, D.model_eq_of_same_level, D.model_eq_top, D.model_eq_bot⟩
abbrev h (D : Data_1 M k) (h_arg_7201 : M.paired_integrals_eq_diagonal = 1) : FixedPairDecomposition M := D.exi_107
end Data_1
end weighted_atlas_transform
end Ari_102
