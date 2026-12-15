module
public import P.MatrixRelationOfRowFactorization_M20624

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.skolem_bound_condition

open Height MvPolynomial Module NumberField w_arith.V.EffectiveForm_1

theorem degree_bound_dominates_products {g n D : ℕ} (hD : D ≤ 2 * g ^ 3) :
    4 * g ^ 4 + 2 * (n + 1) * (8 * g ^ 4 + 1) * D ≤ arithmetic_degree_bound_1 g n ∧
      2 * (n + 1) * D ≤ arithmetic_degree_bound_1 g n + 1 := by
  have hg3 : g ^ 3 ≤ (g + 1) ^ 8 :=
    (Nat.pow_le_pow_left (Nat.le_succ g) 3).trans (Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num))
  have h_le_4488 : g ^ 4 ≤ (g + 1) ^ 8 :=
    (Nat.pow_le_pow_left (Nat.le_succ g) 4).trans (Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num))
  have h_le_5170 : g ^ 7 ≤ (g + 1) ^ 8 :=
    (Nat.pow_le_pow_left (Nat.le_succ g) 7).trans (Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num))
  have e1 : 2 * (n + 1) * (8 * g ^ 4 + 1) * D ≤ 2 * (n + 1) * (8 * g ^ 4 + 1) * (2 * g ^ 3) :=
    Nat.mul_le_mul_left _ hD
  have e2 : 2 * (n + 1) * D ≤ 2 * (n + 1) * (2 * g ^ 3) := Nat.mul_le_mul_left _ hD
  have map_ring_bifiltration_exp_mul_exp := Nat.mul_le_mul_left (n + 1) hg3
  have lie_bracket_matrix_intertwine := Nat.mul_le_mul_left (n + 1) h_le_4488
  have trace_matrix_mul_vec_eq_zero := Nat.mul_le_mul_left (n + 1) h_le_5170
  unfold arithmetic_degree_bound_1
  constructor
  · nlinarith
  · nlinarith

theorem theta_table_size_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {g n M D : ℕ} (hD : D ≤ 2 * g ^ 3) :
    (2 * (n + 1) * (8 * g ^ 4 + 1) * D + 1) * G (g + arithmetic_degree_bound_1 g n + M) +
      theta_table_size g M D (2 * (n + 1) * (8 * g ^ 4 + 1)) ≤ G^[99] (g + n + M) := by
  set b := g + n + M with hb
  have hk : 1000 ≤ G^[2] b := hG.thousand_le_majorant b
  have c : ∀ k, k ≤ 1000 → ∀ i, 2 ≤ i → k ≤ G^[i] b := fun k hk' i hi => hG.up (hk'.trans hk) hi
  have hgb : g ≤ G^[2] b := le_trans (by omega) (hG.le_iterate_of_growth 2 b)
  have hMb : M ≤ G^[2] b := le_trans (by omega) (hG.le_iterate_of_growth 2 b)
  have hn1 : n + 1 ≤ G^[2] b := le_trans (by omega) (hG.add_le_iterate_succ_of_le_iterate_2 2 b)
  have level_subgroup_of_matrix_and_polynomial : g ^ 4 ≤ G^[3] b := hG.pow_le_span_bounded_monomials hgb (c 4 (by norm_num) 2 le_rfl)
  have lift_compatibility_of_intertwining : g ^ 3 ≤ G^[3] b := hG.pow_le_span_bounded_monomials hgb (c 3 (by norm_num) 2 le_rfl)
  have determinant_product_equations_of_pos : 4 * g ^ 4 ≤ G^[4] b := hG.mat_101 (c 4 (by norm_num) 3 (by norm_num)) level_subgroup_of_matrix_and_polynomial
  have PolynomialDifferentials_2 : D ≤ G^[4] b := hD.trans (hG.mat_101 (c 2 (by norm_num) 3 (by norm_num)) lift_compatibility_of_intertwining)
  have intermediate_field_property_2 : D + 1 ≤ G^[5] b := hG.lev_100 PolynomialDifferentials_2 (c 1 (by norm_num) 4 (by norm_num))
  have differential_control_of_integrality : 8 * g ^ 4 ≤ G^[4] b := hG.mat_101 (c 8 (by norm_num) 3 (by norm_num)) level_subgroup_of_matrix_and_polynomial
  have field_condition_of_matrix_valuation : 8 * g ^ 4 + 1 ≤ G^[5] b := hG.lev_100 differential_control_of_integrality (c 1 (by norm_num) 4 (by norm_num))
  have polynomial_bound_by_sixth_power : 2 * (n + 1) ≤ G^[3] b := hG.mat_101 (c 2 (by norm_num) 2 le_rfl) hn1
  have linear_independence_eq : 2 * (n + 1) * (8 * g ^ 4 + 1) ≤ G^[6] b := hG.mat_101 (hG.up polynomial_bound_by_sixth_power (by norm_num)) field_condition_of_matrix_valuation
  have h_le_4129 : 2 * (n + 1) * (8 * g ^ 4 + 1) * D ≤ G^[7] b := hG.mat_101 linear_independence_eq (hG.up PolynomialDifferentials_2 (by norm_num))
  have h_le_5626 : 2 * (n + 1) * (8 * g ^ 4 + 1) * D + 1 ≤ G^[8] b := hG.lev_100 h_le_4129 (c 1 (by norm_num) 7 (by norm_num))
  have g1 : g + 1 ≤ G^[3] b := hG.lev_100 hgb (c 1 (by norm_num) 2 le_rfl)
  have matrix_bound_of_auxiliary_estimates : (g + 1) ^ 8 ≤ G^[4] b := hG.pow_le_span_bounded_monomials g1 (c 8 (by norm_num) 3 (by norm_num))
  have h_loc_18083 : 100 * (g + 1) ^ 8 ≤ G^[5] b := hG.mat_101 (c 100 (by norm_num) 4 (by norm_num)) matrix_bound_of_auxiliary_estimates
  have hn' : arithmetic_degree_bound_1 g n ≤ G^[6] b := hG.mat_101 h_loc_18083 (hG.up hn1 (by norm_num))
  have hb' : g + arithmetic_degree_bound_1 g n + M ≤ G^[8] b :=
    hG.lev_100 (hG.lev_100 (hG.up hgb (by norm_num)) hn') (hG.up hMb (by norm_num))
  have t1 : (2 * (n + 1) * (8 * g ^ 4 + 1) * D + 1) * G (g + arithmetic_degree_bound_1 g n + M) ≤ G^[10] b :=
    hG.mat_101 (hG.up h_le_5626 (by norm_num)) (hG.apply_le_iterate_succ hb')
  have card_prod_le_succ : ∀ {α β : Type} {i : ℕ}, Nat.card α ≤ G^[i] b → Nat.card β ≤ G^[i] b →
      Nat.card (α × β) ≤ G^[i + 1] b := fun ha hb => (Nat.card_prod _ _).le.trans (hG.mat_101 ha hb)
  have card_fun_le_shifted_bound : ∀ {α β : Type} [Finite α] {i : ℕ}, Nat.card α ≤ G^[i] b → Nat.card β ≤ G^[i] b →
      Nat.card (α → β) ≤ G^[i + 1] b := fun ha hb => Nat.card_fun.le.trans (hG.pow_le_span_bounded_monomials hb ha)
  have exists_least_finite_coeff_set : ∀ {k i : ℕ}, k ≤ G^[i] b → Nat.card (Fin k) ≤ G^[i] b := fun h => by simpa using h
  have preserves_invariant_tensors : Nat.card (Fin g → Fin M) ≤ G^[3] b := card_fun_le_shifted_bound (exists_least_finite_coeff_set hgb) (exists_least_finite_coeff_set hMb)
  have ScaledLaurentMonomialData : Nat.card (Der_100 g M) ≤ G^[4] b := card_prod_le_succ preserves_invariant_tensors preserves_invariant_tensors
  have h_le_6939 : Nat.card (rank_condition_space g M) ≤ G^[4] b := (Finite.card_subtype_le _).trans ScaledLaurentMonomialData
  have T1 : Nat.card (Fin (2 * (n + 1) * (8 * g ^ 4 + 1)) → Fin (4 * g ^ 4) × rank_condition_space g M →
      Fin (D + 1)) ≤ G^[7] b :=
    card_fun_le_shifted_bound (exists_least_finite_coeff_set (hG.up linear_independence_eq le_rfl)) (card_fun_le_shifted_bound (card_prod_le_succ (exists_least_finite_coeff_set determinant_product_equations_of_pos) h_le_6939) (exists_least_finite_coeff_set intermediate_field_property_2))
  have adjoint_translation_formula : Nat.card (Fin (4 * g ^ 4) → Der_100 g M × Der_100 g M) ≤ G^[6] b :=
    card_fun_le_shifted_bound (exists_least_finite_coeff_set (hG.up determinant_product_equations_of_pos (by norm_num))) (card_prod_le_succ ScaledLaurentMonomialData ScaledLaurentMonomialData)
  have AdjointGeneratingTriple : Nat.card (Fin (2 * (n + 1) * (8 * g ^ 4 + 1) * D) → Fin (4 * g ^ 4) ×
      (Fin g → rank_condition_space g M) ×
      Fin g) ≤ G^[8] b :=
    card_fun_le_shifted_bound (exists_least_finite_coeff_set h_le_4129) (card_prod_le_succ (exists_least_finite_coeff_set (hG.up determinant_product_equations_of_pos (by norm_num)))
      (card_prod_le_succ (card_fun_le_shifted_bound (exists_least_finite_coeff_set (hG.up hgb (by norm_num))) h_le_6939) (exists_least_finite_coeff_set (hG.up hgb (by norm_num)))))
  have hS : theta_table_size g M D (2 * (n + 1) * (8 * g ^ 4 + 1)) ≤ G^[10] b :=
    card_prod_le_succ (hG.up T1 (by norm_num)) (card_prod_le_succ (hG.up adjoint_translation_formula (by norm_num)) AdjointGeneratingTriple)
  exact hG.up (hG.lev_100 t1 hS) (by norm_num)

theorem skolem_bound_of_polynomial_conditions (hL : polynomial_degree_constraint) (hS : nonvanishing_on_product_of_separating_family) (hP : tensor_evaluation_renamed_product)
    (hC : determinant_twisted_substitution_identity) : skolem_bound_condition := by
  intro M₁ G G' hGG' hsep h_loc_19600 h_loc_4271 g n hg
  obtain ⟨hpos, h_loc_24606⟩ := hsep g (arithmetic_degree_bound_1 g n) hg
  refine ⟨hpos, fun M hM hdvd τ hτ L _ _ i y hy H Λ h_loc_14348 D hD Ψ hΨ hhom => ?_⟩
  obtain ⟨h_loc_18111, h_le_3676⟩ := degree_bound_dominates_products (n := n) hD
  have hconst := theta_table_size_le_iterate hGG'.1 hD (n := n) (M := M)
  set m := 2 * (n + 1) * (8 * g ^ 4 + 1) with hm
  obtain ⟨hD0, h_loc_18451⟩ := (h_loc_4271 g (arithmetic_degree_bound_1 g n) hg).2 M hM hdvd τ hτ L i y hy
  have h_loc_9143 := siegel_period_matrix_substitution hL hS hP hC (n' := arithmetic_degree_bound_1 g n) (m := m) hτ i H Λ
    h_loc_14348 hD0 Ψ hΨ hhom (by omega)
    (h_loc_24606 M hM hdvd τ hτ L i y hy)
    ((h_loc_19600 g (arithmetic_degree_bound_1 g n) hg).2 M hM hdvd τ hτ L i y hy (4 * g ^ 4) (m * D) (by omega))
  have h_loc_758 : embedded_coordinate_condition i (fun E : Fin g → rank_condition_space g M =>
      theta_matrix_value M τ (Subtype.val ∘ E)) (fun E => (Matrix.of fun a l => H (E a) l).det) :=
    ⟨Λ.det, funext fun E => by simp [matrix_relation_of_row_factorization i h_loc_14348 E]⟩
  have hei_109 := h_loc_18451 _ h_loc_758
  have log_height_linear_family : 0 ≤ logHeight y := logHeight_nonneg _
  have h_le_6417 : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ m := by
    have : 0 < m := by positivity
    exact Nat.one_le_cast.mpr this
  have hε : (m * D : ℝ) * (1 / (arithmetic_degree_bound_1 g n + 1)) ≤ 8 * g ^ 4 + 1 := by
    have h1 : m * D ≤ (8 * g ^ 4 + 1) * (arithmetic_degree_bound_1 g n + 1) := by
      have h2 : m * D = (8 * g ^ 4 + 1) * (2 * (n + 1) * D) := by rw [hm]; ring
      rw [h2]
      exact Nat.mul_le_mul_left _ h_le_3676
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    exact_mod_cast h1
  have hmn : (m : ℝ) * (1 / (n + 1)) * logHeight y = 2 * (8 * g ^ 4 + 1) * logHeight y := by
    rw [hm]
    push_cast
    field_simp
  have h_le_6265 : Real.log (theta_table_size g M D m) ≤ theta_table_size g M D m := Real.log_le_self (Nat.cast_nonneg _)
  have h_loc_11814 : ((m * D + 1 : ℕ) : ℝ) * G (g + arithmetic_degree_bound_1 g n + M) + theta_table_size g M D m ≤
      G' (g + n + M) := by
    exact_mod_cast hconst.trans (hGG'.2 _)
  have A1 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hei_109) (by positivity : (0 : ℝ) ≤ m * D)
  have A2 := mul_le_mul_of_nonneg_right hε log_height_linear_family
  have root_pairing_trichotomy_2 := mul_le_mul_of_nonneg_right (by linarith [h_loc_11814, h_le_6265] :
    ((m * D + 1 : ℕ) : ℝ) * G (g + arithmetic_degree_bound_1        g n + M) + Real.log (theta_table_size g M D m) ≤ G' (g + n + M)) h_le_6417
  have derivative_independence : (G' (g + n + M) : ℝ) * finrank ℚ L ≤ m * (G' (g + n + M) * finrank ℚ L) :=
    le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) h_le_6417) hm1
  push_cast at h_loc_9143 root_pairing_trichotomy_2
  have differential_independence_3 : (m : ℝ) * ((D - 1 / (n + 1)) * logHeight y - G' (g + n + M) * finrank ℚ L) ≤
      m * coeffHeight_1 (aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ :
        MvPolynomial (Fin (4 * g ^ 4) × rank_condition_space g M) L) := by
    linarith
  exact le_of_mul_le_mul_left differential_independence_3 (by linarith)

end w_arith.AbelianHeights_1.GradedOperatorExpansion.skolem_bound_condition
