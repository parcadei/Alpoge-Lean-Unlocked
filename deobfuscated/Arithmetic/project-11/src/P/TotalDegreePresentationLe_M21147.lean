import P.EvalCompRename_M16505
import P.ExistsFourAuxiliaryPolynomials_M79689
import P.RemainingSizeBounds_M02868

section

noncomputable section

namespace ExplicitBounds_1.PolynomialDegree_4

open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial ExplicitBounds_1.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section Factors

variable {K : Type} [Field K] {d r : ℕ}

private def block_auxiliary_polynomial (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) (i : Fin d) :
    MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r × Fin d) K :=
  if j ≤ (i : ℕ) then indexed_bivariate_lift K d r h i else distinguished_coordinate_monomial K d r κ δ i

private theorem specialized_polynomial_eq_prod (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) :
    auxiliary_coefficient_polynomial_1 K d r h κ δ j = ∏ i, block_auxiliary_polynomial (r := r) h κ δ j i := by
  simp only [auxiliary_coefficient_polynomial_1, block_auxiliary_polynomial, Finset.prod_ite, not_le]

private theorem auxiliary_coeff_eq_translated (h : MvPolynomial (Fin 2) K) (κ δ : ℕ) {j : ℕ}
    (hj : j < d) :
    auxiliary_coefficient_polynomial_1 K d r h κ δ j = indexed_bivariate_lift K d r h ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, block_auxiliary_polynomial (r := r) h κ δ j i ∧
      auxiliary_coefficient_polynomial_1 K d r h κ δ (j + 1) = distinguished_coordinate_monomial K d r κ δ ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, block_auxiliary_polynomial (r := r) h κ δ j i := by
  simp only [specialized_polynomial_eq_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d)),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
  refine ⟨by simp [block_auxiliary_polynomial], ?_⟩
  congr 1
  · simp [block_auxiliary_polynomial]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have eva_108 : (i : ℕ) ≠ j := fun e ↦ (Finset.mem_erase.1 hi).1 (Fin.ext e)
  simp only [block_auxiliary_polynomial]
  split_ifs <;> first | rfl | omega

private theorem total_degree_presentation_le (s : Finset (Fin d)) (y : w_arith.translated_modular_norm.IntegralLieBracketBasis r) :
    (∏ i ∈ s, (X (y, i) : MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r × Fin d) K)).totalDegree ≤ d := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ ↦ (totalDegree_X _).le).trans ?_
  simpa using s.card_le_univ

private theorem translated_total_degree_le (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hh : h.IsHomogeneous δ) (i : Fin d) : (indexed_bivariate_lift K d r h i).totalDegree ≤ δ := by
  have H : (indexed_bivariate_lift K d r h i).IsHomogeneous (1 * δ) := by
    rw [indexed_bivariate_lift, aeval_def]
    refine hh.eval₂ _ _ (fun c ↦ isHomogeneous_C _ c) fun k ↦ ?_
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  rw [one_mul] at H
  exact H.totalDegree_le

private theorem auxiliary_coordinate_total_degree_le (κ δ : ℕ) (i : Fin d) :
    (distinguished_coordinate_monomial K d r κ δ i).totalDegree ≤
      δ + coordinate_exponent d κ i + coordinate_exponent d κ i * d := by
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
    (add_le_add ?_ ?_)) ?_) <;> refine (totalDegree_pow _ _).trans ?_
  · simp
  · simp
  · exact Nat.mul_le_mul_left _ (total_degree_presentation_le _ _)

end Factors

private theorem norm_mem_weight_filtration {ι : Type} {p : ℕ}
    [Fact p.Prime] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K]
    (f : MvPolynomial ι K) {N : ℕ} (hf : f.totalDegree ≤ N) : disjoint_average_norm_dist_bounds p dep K f ∈ weight_filtration_1 p dep K 1 N := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha ↦
    mem_binary_padic_weight_filtration_of_le (average_mem_weight_filtration h0 (isHomogeneous_monomial _ rfl)) ?_
  exact_mod_cast (le_totalDegree ha).trans hf

private theorem configuration_subgroup_inclusion {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) : w_arith.translated_modular_norm.configuration_permutation_subgroup d κ i ≤
    w_arith.translated_modular_norm.configuration_permutation_subgroup d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

private theorem permutation_degree_bound {d : ℕ} (hd : 1 ≤ d) {r : ℕ} (hr : 2 ≤ r) (s l m κ : ℕ)
    {j : ℕ} (hj : j < d) :
    d * (κ + (d + 1) * w_arith.translated_modular_norm.configuration_permutation_subgroup d κ j) + w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (j + 1) * d + 3 * w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (j +
        1) + κ ≤
      w_arith.translated_modular_norm.pow_mul_unit_identity d r s l m κ / 2 := by
  have hG : w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (j + 1) = 8 * d * w_arith.translated_modular_norm.configuration_permutation_subgroup d κ j := by unfold w_arith.translated_modular_norm.configuration_permutation_subgroup; ring
  have hκ : κ + 1 ≤ w_arith.translated_modular_norm.configuration_permutation_subgroup d κ j := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have has_independent_restrictions : 8 * d * (κ + 1) ≤ w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (j + 1) := hG ▸ Nat.mul_le_mul_left _ hκ
  have h_le_3399 := Nat.mul_le_mul_left (50 * d) (configuration_subgroup_inclusion hd κ (show j + 1 ≤ d + 1 by omega))
  have h_loc_24641 : 50 * d * w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (d + 1) ≤ w_arith.translated_modular_norm.pow_mul_unit_identity d r s l m κ / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num), w_arith.translated_modular_norm.pow_mul_unit_identity]
    calc 50 * d * w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (d + 1) * 2 = 100 * d * 1 * w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (d + 1) := by ring
      _ ≤ 100 * d * r ^ 4 * (w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s + 1) + w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (d + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))) (Nat.le_add_left                      _ _)
  have ha : (d + 1) * w_arith.translated_modular_norm.configuration_permutation_subgroup d κ j ≤ w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (j + 1) := by
    rw [hG]; exact Nat.mul_le_mul_right _ (by omega)
  have hb := Nat.mul_le_mul_left d ha
  have hc : w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (j + 1) ≤ d * w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (j + 1) := Nat.le_mul_of_pos_left _ hd
  nlinarith

theorem binary_form_weight_bound (s l m κ d r k : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (hk : w_arith.translated_modular_norm.pow_mul_unit_identity d r s l m κ ≤ k) (p : ℕ) [Fact p.Prime] (hp : k < p)
    (h : MvPolynomial (Fin 2) (padic_matrix_set_transform p)) (δ : ℕ) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ κ) (j : ℕ) (hj : j < d) :
    disjoint_average_norm_dist_bounds p (presentation_multiindex d r m) _ (auxiliary_coefficient_polynomial_1 (padic_matrix_set_transform p) d r h κ δ (j + 1)) ∈
      (Submodule.span (padic_matrix_set_transform p)
          {(∏ i, disjoint_average_norm_dist_bounds p (presentation_multiindex d r m) _ (X (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i))) ^ w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (j +
              1)} ⊔
              multiindex_presentation_submodule p (padic_matrix_set_transform p) d r m k ⊔
        Submodule.span (padic_matrix_set_transform p)
          {disjoint_average_norm_dist_bounds p (presentation_multiindex d r m) _ (auxiliary_coefficient_polynomial_1 (padic_matrix_set_transform p) d r h κ δ j)}) *
      weight_filtration_1 p (presentation_multiindex d r m) _ 1 ((w_arith.translated_modular_norm.pow_mul_unit_identity d r s l m κ / 2 : ℕ) : ℝ) := by
  have hB := permutation_degree_bound hd hr s l m κ hj
  obtain ⟨h_le_4490, h_loc_18682⟩ := auxiliary_coeff_eq_translated (r := r) h κ δ hj
  obtain ⟨Q₁, Q₂, Q₃, Q₄, h1, h2, h3, h4, hE⟩ :=
    exists_four_auxiliary_polynomials (padic_matrix_set_transform p) d r h δ (w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (j + 1)) ⟨j, hj⟩ h0 hh
  set i₀ : Fin d := ⟨j, hj⟩
  set G := w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (j + 1)
  set R := ∏ i ∈ Finset.univ.erase i₀, block_auxiliary_polynomial (K := padic_matrix_set_transform p) (r := r) h κ δ j i
  set C := (∏ i ∈ Finset.univ.erase i₀, (X (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i) : MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r ×
      Fin d) (padic_matrix_set_transform p))) ^ G
  have combine_polynomial_atlases :
      (X (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i₀) : MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r × Fin d) (padic_matrix_set_transform p)) ^ G * C = (∏ i, X
          (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i)) ^ G := by
    rw [← mul_pow, Finset.mul_prod_erase Finset.univ
        (fun i ↦ X (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i)) (Finset.mem_univ i₀)]
  have key : auxiliary_coefficient_polynomial_1 (padic_matrix_set_transform p) d r h κ δ (j + 1) =
      auxiliary_coefficient_polynomial_1 (padic_matrix_set_transform p) d r h κ δ j * (C * Q₁) + (∏ i, X (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i)) ^ G * (R * Q₂) +
        presentation_coordinates (padic_matrix_set_transform p) d r 4 i₀ * (R * C * Q₃) + presentation_coordinates (padic_matrix_set_transform p) d r 5 i₀ * (R * C * Q₄) := by
    have hm : distinguished_coordinate_monomial (padic_matrix_set_transform p) d r κ δ i₀ = X (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i₀) ^ δ * X
        (w_arith.translated_modular_norm.IntegralLieBracketBasis.m, i₀) ^ G * C := rfl
    rw [h_loc_18682, h_le_4490, hm, hE, ← combine_polynomial_atlases]
    ring
  have val_151 : 1 ≤ k := by have := (remaining_size_bounds s l m κ d r hd hr).1; omega
  have hrel (t : Fin 7) : disjoint_average_norm_dist_bounds p (presentation_multiindex d r m) _ (presentation_coordinates (padic_matrix_set_transform p) d r t i₀) ∈
      multiindex_presentation_submodule p (padic_matrix_set_transform p) d r m k := by
    have := map_box_slice_le p d r m k i₀
      (Submodule.mem_map_of_mem (translated_relation_mem_submodule p r m k t val_151))
    rwa [AlgHom.toLinearMap_apply, average_norm_rename] at this
  have h_loc_4437 (i : Fin d) :
      (block_auxiliary_polynomial (K := padic_matrix_set_transform p) (r := r) h κ δ j i).totalDegree ≤ κ + (d + 1) * w_arith.translated_modular_norm.configuration_permutation_subgroup d κ j :=
          by
    unfold block_auxiliary_polynomial
    split_ifs with hji
    · exact (translated_total_degree_le h hh i).trans (by omega)
    · refine (auxiliary_coordinate_total_degree_le κ δ i).trans ?_
      have := configuration_subgroup_inclusion hd κ (show (i : ℕ) + 1 ≤ j by omega)
      have := Nat.mul_le_mul_right d this
      unfold coordinate_exponent
      nlinarith
  have hR : R.totalDegree ≤ d * (κ + (d + 1) * w_arith.translated_modular_norm.configuration_permutation_subgroup d κ j) := by
    refine (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ h_loc_4437 i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have hC : C.totalDegree ≤ G * d := (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (total_degree_presentation_le _ _))
  have hD (y : MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r × Fin d) (padic_matrix_set_transform p)) (hy : y.totalDegree ≤ w_arith.translated_modular_norm.pow_mul_unit_identity d
      r s l m κ / 2) :
      disjoint_average_norm_dist_bounds p (presentation_multiindex d r m) _ y ∈
        weight_filtration_1 p (presentation_multiindex d r m) _ 1 ((w_arith.translated_modular_norm.pow_mul_unit_identity d r s l m κ / 2 : ℕ) : ℝ) :=
    norm_mem_weight_filtration (fun _ ↦ Nat.succ_pos m) y hy
  have h_mem_2328 := totalDegree_mul R C
  rw [key, map_add, map_add, map_add]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> rw [map_mul] <;>
    refine Submodule.mul_mem_mul ?_ (hD _ ((totalDegree_mul _ _).trans (by omega)))
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · rw [map_pow, map_prod]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 4))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 5))

end ExplicitBounds_1.PolynomialDegree_4
