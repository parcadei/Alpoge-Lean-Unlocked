import P.MappedPolynomialMemWittRelationSpan_M63488
import P.ConfigurationSubgroupMono_M54125

noncomputable section
namespace w_arith.A
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm

section alg
variable {K : Type} [Field K] {d r : ℕ}

def linear_factor_of_ker_le (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) (i : Fin d) : MvPolynomial (IntegralLieBracketBasis r × Fin d) K :=
  if j ≤ (i : ℕ) then enlarged_index_coordinate_polynomial K d r h i else distinguished_coordinate_monomial K d r κ δ i

theorem auxiliary_coefficient_eq_prod (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) :
    auxiliary_coefficient_polynomial_1 K d r h κ δ j = ∏ i, linear_factor_of_ker_le (r := r) h κ δ j i := by
  unfold auxiliary_coefficient_polynomial_1 linear_factor_of_ker_le
  rw [Finset.prod_ite]
  congr 2
  ext i
  simp [not_le]

theorem coordinate_polynomial_product_formula (h : MvPolynomial (Fin 2) K) (κ δ : ℕ) {j : ℕ} (hj : j < d) :
    auxiliary_coefficient_polynomial_1 K d r h κ δ j = enlarged_index_coordinate_polynomial K d r h ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, linear_factor_of_ker_le (r := r) h κ δ j i ∧
    auxiliary_coefficient_polynomial_1 K d r h κ δ (j + 1) = distinguished_coordinate_monomial K d r κ δ ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, linear_factor_of_ker_le (r := r) h κ δ j i := by
  constructor
  · rw [auxiliary_coefficient_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    simp [linear_factor_of_ker_le]
  · rw [auxiliary_coefficient_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    · simp [linear_factor_of_ker_le]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have eva_108 : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [linear_factor_of_ker_le]
      by_cases h1 : j ≤ (i : ℕ)
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg (by omega), if_neg h1]

theorem total_degree_prod_variables_le (s : Finset (Fin d)) (y : IntegralLieBracketBasis r) :
    (∏ i ∈ s, (X (y, i) : MvPolynomial (IntegralLieBracketBasis r × Fin d) K)).totalDegree ≤ s.card := by
  refine (totalDegree_finset_prod _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  rw [totalDegree_X]

theorem coordinate_total_degree_le_1 (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hh : h.IsHomogeneous δ) (i : Fin d) :
    (enlarged_index_coordinate_polynomial K d r h i).totalDegree ≤ δ := by
  have H : (enlarged_index_coordinate_polynomial K d r h i).IsHomogeneous (1 * δ) := by
    unfold enlarged_index_coordinate_polynomial
    rw [aeval_def]
    refine hh.eval₂ _ _ (fun c => isHomogeneous_C _ c) (fun k => ?_)
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  rw [one_mul] at H
  exact H.totalDegree_le

theorem weighted_coordinate_total_degree_le (κ δ : ℕ) (i : Fin d) :
    (distinguished_coordinate_monomial K d r κ δ i).totalDegree ≤ δ + coordinate_offset d κ i + coordinate_offset d κ i * d := by
  unfold distinguished_coordinate_monomial
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((total_degree_prod_variables_le _ _).trans ?_))
    exact (Finset.card_le_univ _).trans (by simp)

end alg

theorem mem_weight_filtration_of_total_degree_le {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {N : ℕ} (hf : f.totalDegree ≤ N) :
    disjoint_average_norm_dist_bounds p dep K f ∈ weight_filtration_1 p dep K 1 (N : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine mem_iff_support_weight_le.2 fun b hb => ?_
  rw [mem_weighted_polynomial_subspace_iff.1 (homogeneous_transform_mem (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem permutation_index_add_le_half {d : ℕ} (hd : 1 ≤ d) {r : ℕ} (hr : 2 ≤ r) (s l m κ : ℕ) {j : ℕ} (hj : j < d) :
    d * (κ + (d + 1) * configuration_permutation_subgroup d κ j) + configuration_permutation_subgroup d κ (j + 1) * d + 3 * configuration_permutation_subgroup d κ (j + 1) + κ ≤ pow_mul_unit_identity d r s l m κ / 2 := by
  have hG : configuration_permutation_subgroup d κ (j + 1) = 8 * d * configuration_permutation_subgroup d κ j := by unfold configuration_permutation_subgroup; ring
  have has_independent_restrictions := configuration_subgroup_lower_bound hd κ j
  have hmono := configuration_subgroup_mono hd κ (show j + 1 ≤ d + 1 by omega)
  have h1r : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h_loc_24641 : 50 * d * configuration_permutation_subgroup d κ (d + 1) ≤ pow_mul_unit_identity d r s l m κ / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have e1 := Nat.mul_le_mul_right (configuration_permutation_subgroup d κ (d + 1)) (Nat.mul_le_mul_left (100 * d) h1r)
    have e2 : 100 * d * r ^ 4 * configuration_permutation_subgroup d κ (d + 1) ≤ pow_mul_unit_identity d r s l m κ := by
      unfold pow_mul_unit_identity
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    calc 50 * d * configuration_permutation_subgroup d κ (d + 1) * 2 = 100 * d * 1 * configuration_permutation_subgroup d κ (d + 1) := by ring
      _ ≤ _ := e1.trans e2
  have ha : (d + 1) * configuration_permutation_subgroup d κ j ≤ configuration_permutation_subgroup d κ (j + 1) := by
    rw [hG]; exact Nat.mul_le_mul_right _ (by omega)
  have hb := Nat.mul_le_mul_left d ha
  have hc : configuration_permutation_subgroup d κ (j + 1) ≤ d * configuration_permutation_subgroup d κ (j + 1) := Nat.le_mul_of_pos_left _ hd
  have h_le_3399 := Nat.mul_le_mul_left (50 * d) hmono
  nlinarith

theorem polynomial_coordinate_bound_1 : witt_span_weight_filtration_condition := by
  intro lattice_period_condition_holds h_arg_13439 h_lt_325 s l m κ d r k hd hr hl hk p _ hkp h δ log_height_linear_family hh hδ j hj
  have hB := permutation_index_add_le_half hd hr s l m κ hj
  obtain ⟨Q₁, Q₂, Q₃, Q₄, h1, h2, h3, h4, hE⟩ :=
    h_lt_325 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r h δ (configuration_permutation_subgroup d κ (j + 1)) ⟨j, hj⟩ log_height_linear_family hh
  obtain ⟨h_le_4490, h_loc_18682⟩ := coordinate_polynomial_product_formula (K := Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (r := r) h κ δ hj
  set i0 : Fin d := ⟨j, hj⟩ with mul_vec_mem_kernel
  set G := configuration_permutation_subgroup d κ (j + 1) with h_loc_7129
  set R := ∏ i ∈ Finset.univ.erase i0, linear_factor_of_ker_le (K := Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (r := r) h κ δ j i with hR
  set C' := (∏ i' ∈ Finset.univ.erase i0,
    (X (IntegralLieBracketBasis.c, i') : MvPolynomial (IntegralLieBracketBasis r × Fin d) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p))) ^ G with hC'
  have hmi : distinguished_coordinate_monomial (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r κ δ i0 = X (IntegralLieBracketBasis.c, i0) ^ δ * X (IntegralLieBracketBasis.m, i0) ^ G * C' := rfl
  have combine_polynomial_atlases : (X (IntegralLieBracketBasis.c, i0) : MvPolynomial (IntegralLieBracketBasis r × Fin d) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) ^ G * C' =
      (∏ i, X (IntegralLieBracketBasis.c, i)) ^ G := by
    rw [hC', ← mul_pow]
    exact congrArg (· ^ G) (Finset.mul_prod_erase Finset.univ
      (fun i => (X (IntegralLieBracketBasis.c, i) : MvPolynomial (IntegralLieBracketBasis r × Fin d) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p))) (Finset.mem_univ i0))
  have key : auxiliary_coefficient_polynomial_1 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r h κ δ (j + 1) =
      auxiliary_coefficient_polynomial_1 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r h κ δ j * (C' * Q₁) + (∏ i, X (IntegralLieBracketBasis.c, i)) ^ G * (R * Q₂) +
      polynomial_weight_submodule (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r 4 i0 * (R * C' * Q₃) + polynomial_weight_submodule (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r 5 i0 * (R * C' * Q₄) := by
    rw [h_loc_18682, h_le_4490, hmi, hE, ← combine_polynomial_atlases]; ring
  have val_151 : 1 ≤ k := by
    have := (bilinear_weight_le s l m κ hd hr).2.1
    omega
  have hrel : ∀ t : Fin 7, disjoint_average_norm_dist_bounds p (presentation_degree d r m) _ (polynomial_weight_submodule (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r t i0) ∈
      witt_polynomial_span p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r m k := by
    intro t
    have a1 := lattice_period_condition_holds p r m k t val_151
    obtain ⟨evr_100, blm_100, -⟩ := h_arg_13439 p d r m k i0
    have a2 := evr_100 (Submodule.mem_map_of_mem a1)
    rw [AlgHom.toLinearMap_apply, blm_100] at a2
    exact a2
  have h_loc_4437 : ∀ i : Fin d, (linear_factor_of_ker_le (K := Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (r := r) h κ δ j i).totalDegree ≤ κ + (d + 1) * configuration_permutation_subgroup d κ j := by
    intro i
    unfold linear_factor_of_ker_le
    split_ifs with hji
    · exact (coordinate_total_degree_le_1 h hh i).trans (by omega)
    · refine (weighted_coordinate_total_degree_le κ δ i).trans ?_
      have : coordinate_offset d κ i ≤ configuration_permutation_subgroup d κ j := configuration_subgroup_mono hd κ (by omega)
      have := Nat.mul_le_mul_right d this
      unfold coordinate_offset at *
      nlinarith
  have h_loc_13445 : R.totalDegree ≤ d * (κ + (d + 1) * configuration_permutation_subgroup d κ j) := by
    refine (totalDegree_finset_prod _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h_loc_4437 i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have h_loc_18780 : C'.totalDegree ≤ G * d := by
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((total_degree_prod_variables_le _ _).trans ?_))
    exact (Finset.card_le_univ _).trans (by simp)
  have h0 : ∀ l : IntegralLieBracketBasis r × Fin d, 1 ≤ presentation_degree d r m l := fun _ => Nat.succ_pos m
  have hD : ∀ y : MvPolynomial (IntegralLieBracketBasis r × Fin d) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p),
      y.totalDegree ≤ pow_mul_unit_identity d r s l m κ / 2 →
      disjoint_average_norm_dist_bounds p (presentation_degree d r m) _ y ∈ weight_filtration_1 p (presentation_degree d r m) _ 1 ((pow_mul_unit_identity d r s l m κ / 2 : ℕ) : ℝ) :=
    fun y hy => mem_weight_filtration_of_total_degree_le h0 y hy
  rw [key, map_add, map_add, map_add]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> rw [map_mul] <;> refine Submodule.mul_mem_mul ?_ (hD _ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · exact (totalDegree_mul _ _).trans (by omega)
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow, map_prod]
    exact Submodule.mem_span_singleton_self _
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 4))
  · have e1 := totalDegree_mul (R * C') Q₃
    have e2 := totalDegree_mul R C'
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 5))
  · have e1 := totalDegree_mul (R * C') Q₄
    have e2 := totalDegree_mul R C'
    omega

end w_arith.A
