import P.NormSumLeCardMul_M92273
import P.Jump_M35996

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.polynomial_degree_bound_35

open MvPolynomial Matrix w_arith.AbelianHeights_1 w_arith.AbelianHeights_1.GradedOperatorExpansion NumberFieldEmbeddings_1 ArithmeticAnalysis ComplexArithmetic.K w_arith.V.EffectiveForm_1
open scoped Nat

variable {g M s D : ℕ}

section FiltrationBreakpoints
variable {G : ℕ → ℕ} {b : ℕ}

private theorem add_le' (h : Num_100 G) {i j x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  h.lev_100 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

private theorem mul_le' (h : Num_100 G) {i j x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  h.mat_101 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

private theorem pow_le_iterate_max_succ_2 (h : Num_100 G) {i j x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  h.pow_le_span_bounded_monomials (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem factorial_bounds_le_window_iterate (h : Num_100 G) (hg : g ≤ b) (hM : M ≤ b) :
    (M ^ g * M ^ g) ^ g ≤ G^[99] b ∧ coset_polynomial_size g ≤ G^[99] b ∧
      g ! * (M * 12 ^ (4 * (g + 1)! * g)) ^ g ≤ G^[99] b := by
  have hg0 : g ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hg
  have first_period_eq : M ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hM
  have hc : ∀ c ≤ 1000, c ≤ G^[2] b := fun c hc => hc.trans (h.thousand_le_majorant b)
  have hσ := (card_sym_square_le_1 g).trans (mul_le' h hg0 hg0)
  have hMg := pow_le_iterate_max_succ_2 h first_period_eq hg0
  have hK := mul_le' h (hc 4 (by norm_num)) (h.factorial_mul_exp_pow_le (add_le' h hg0 (hc 1 (by norm_num))))
  have h12 := pow_le_iterate_max_succ_2 h (hc 12 (by norm_num)) (mul_le' h hK hg0)
  have ha := pow_le_iterate_max_succ_2 h (mul_le' h hMg hMg) hg0
  have hb : coset_polynomial_size g ≤ _ := add_le' h (mul_le' h hg0 (add_le' h (add_le' h (hc 1 (by norm_num))
    (mul_le' h (hc 2 (by norm_num)) hg0)) hσ)) (h.factorial_mul_exp_pow_le hg0)
  have hd := mul_le' h (h.factorial_mul_exp_pow_le hg0) (pow_le_iterate_max_succ_2 h (mul_le' h first_period_eq h12) hg0)
  exact ⟨h.up ha (by norm_num), h.up hb (by norm_num), h.up hd (by norm_num)⟩

theorem family_bounds_le_window_iterate (h : Num_100 G) (hg : g ≤ b) (hM : M ≤ b) (hs : s ≤ b) (hD : D ≤ b) :
    ((M ^ g * M ^ g) * (M ^ g * M ^ g)) ^ s * (s * (M ^ g * M ^ g) ^ g * g) ^ D ≤ G^[99] b ∧
      s * (degree_bound_of_growth g D + Fintype.card (Sym2 (Fin g))) ≤ G^[99] b ∧
      ((g + 1) ^ D * ((g ! * (M * 12 ^ (4 * (g + 1)! * g)) ^ g) ^ D *
        (2 ^ D * ((M * D + 1) ^ D * 12 ^ (4 * (g + 1)! * g)) ^ 2))) ^ s ≤ G^[99] b := by
  have hg0 : g ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hg
  have first_period_eq : M ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hM
  have hs0 : s ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hs
  have hD0 : D ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hD
  have hc : ∀ c ≤ 1000, c ≤ G^[2] b := fun c hc => hc.trans (h.thousand_le_majorant b)
  have hσ := (card_sym_square_le_1 g).trans (mul_le' h hg0 hg0)
  have hMg := pow_le_iterate_max_succ_2 h first_period_eq hg0
  have h_loc_10984 := mul_le' h hMg hMg
  have hK := mul_le' h (hc 4 (by norm_num)) (h.factorial_mul_exp_pow_le (add_le' h hg0 (hc 1 (by norm_num))))
  have h12 := pow_le_iterate_max_succ_2 h (hc 12 (by norm_num)) (mul_le' h hK hg0)
  have h_le_7921 : coset_polynomial_size g ≤ G^[7] b := by
    exact add_le' h (mul_le' h hg0 (add_le' h (add_le' h (hc 1 (by norm_num)) (mul_le' h (hc 2 (by norm_num)) hg0))
      hσ)) (h.factorial_mul_exp_pow_le hg0)
  have hg1 := add_le' h hg0 (hc 1 (by norm_num))
  have h_le_2560 := mul_le' h (h.factorial_mul_exp_pow_le hg0) (pow_le_iterate_max_succ_2 h (mul_le' h first_period_eq h12) hg0)
  have ha := mul_le' h (pow_le_iterate_max_succ_2 h (mul_le' h h_loc_10984 h_loc_10984) hs0) (pow_le_iterate_max_succ_2 h (mul_le' h (mul_le' h hs0
    (pow_le_iterate_max_succ_2 h h_loc_10984 hg0)) hg0) hD0)
  have hf : degree_bound_of_growth g D ≤ _ := add_le' h (add_le' h (add_le' h (mul_le' h hD0 (add_le' h h_le_7921 hσ))
      (add_le' h (add_le' h (mul_le' h (hc 2 (by norm_num)) (add_le' h hD0 (mul_le' h (hc 2 (by norm_num)) hg0))) hσ)
        (h.two_pow_succ_le_of_scale_separation hD0))) hσ) (pow_le_iterate_max_succ_2 h hg1 hD0)
  have hb := mul_le' h hs0 (add_le' h hf hσ)
  have hd := pow_le_iterate_max_succ_2 h (mul_le' h (pow_le_iterate_max_succ_2 h hg1 hD0) (mul_le' h (pow_le_iterate_max_succ_2 h h_le_2560 hD0)
      (mul_le' h (h.two_pow_succ_le_of_scale_separation hD0) (pow_le_iterate_max_succ_2 h (mul_le' h (pow_le_iterate_max_succ_2 h (add_le' h (mul_le' h first_period_eq hD0)
        (hc 1 (by norm_num))) hD0) h12) (hc 2 (by norm_num)))))) hs0
  exact ⟨h.up ha (by norm_num), h.up hb (by norm_num), h.up hd (by norm_num)⟩

end FiltrationBreakpoints

theorem card_rank_functions_le : Fintype.card (Fin g → rank_condition_space g M) ≤ (M ^ g * M ^ g) ^ g := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_left ((Fintype.card_subtype_le _).trans_eq (by simp [Fintype.card_prod, Fintype.card_fun])) g

theorem card_rank_indices_le : Fintype.card ((Fin s → Der_100 g M × Der_100 g M) ×
    (Fin D → Fin s × (Fin g → rank_condition_space g M) × Fin g)) ≤
    ((M ^ g * M ^ g) * (M ^ g * M ^ g)) ^ s * (s * (M ^ g * M ^ g) ^ g * g) ^ D := by
  have hE : Nat.card (rank_condition_space g M) ≤ M ^ g * M ^ g := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype_le _).trans_eq (by simp [Fintype.card_prod, Fintype.card_fun])
  rw [← Nat.card_eq_fintype_card]
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  rw [show s * (M ^ g * M ^ g) ^ g * g = s * ((M ^ g * M ^ g) ^ g * g) by ring]
  gcongr

theorem period_matrix_eq_det (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → rank_condition_space g M) :
    (M : ℂ) ^ g * period_rank_value M τ E = (of fun i k => (M : ℂ) * period_polynomial_coordinate τ (E i) k).det := by
  have e : (of fun i k => (M : ℂ) * period_polynomial_coordinate τ (E i) k) = (M : ℂ) • of fun i k => period_polynomial_coordinate τ (E i) k := by
    ext i k
    rfl
  rw [e, det_smul, Fintype.card_fin]
  rfl

theorem siegel_family_bounds_of_lift {G G' : ℕ → ℕ} (hG : Lift G G') (hM : 0 < M) :
    SiegelFamilyBounds M (period_rank_value (g := g) M) (M ^ g) (G' (g + M)) := by
  obtain ⟨h1, h2, h3⟩ := factorial_bounds_le_window_iterate hG.1 (b := g + M) (Nat.le_add_right g M) (Nat.le_add_left M g)
  refine ⟨pow_pos hM g, ?_, fun E => ?_, fun Ω _ h_mem_2487 E => ?_⟩
  · exact (Fintype.card_congr' rfl).trans_le (card_rank_functions_le.trans (h1.trans (hG.2 _)))
  · have h := has_bounded_polynomial_representation_1.det (H := {ξ | Adj_101 (exists_pos_period_on M ξ)}) (A := 1 + 2 * g)
      (F := fun ξ => of fun i k => (M : ℂ) * period_polynomial_coordinate (exists_pos_period_on M ξ) (E i) k) fun i k => scaled_period_coordinate_degree (E i) k
    rw [Fintype.card_fin] at h
    refine (h.mono (h2.trans (hG.2 _))).congr fun ξ _ => ?_
    rw [Nat.cast_pow, period_matrix_eq_det]
  · rw [Nat.cast_pow, period_matrix_eq_det]
    refine (norm_det_le_pow _ fun i k => scaled_period_coordinate_norm_le (K := 4 * (g + 1)!) (by positivity) h_mem_2487 _ _).trans ?_
    exact_mod_cast h3.trans (hG.2 _)

theorem transformed_siegel_family_bounds (hH : theta_polynomial_linearity_and_product_formula) {G G' : ℕ → ℕ} (hG : Lift G G') (hM : 0 < M) :
    SiegelFamilyBounds M (fun τ => theta_derivative_coefficient (g := g) (M := M) (s := s) (D := D) τ) (M ^ (g * D))
      (G' (g + M + s + D)) := by
  obtain ⟨h1, h2, h3⟩ := family_bounds_le_window_iterate hG.1 (g := g) (M := M) (s := s) (D := D) (b := g + M + s + D) (by omega) (by omega) (by omega) (by omega)
  refine ⟨pow_pos hM _, ?_, fun q => ?_, fun Ω h_loc_17991 h_mem_2487 q => ?_⟩
  · exact (Fintype.card_congr' rfl).trans_le (card_rank_indices_le.trans (h1.trans (hG.2 _)))
  · have h := has_bounded_polynomial_representation_1.witt_filtration_finset_prod (H := {ξ | Adj_101 (exists_pos_period_on M ξ)}) (s := Finset.univ) fun j _ => period_matrix_degree_bound q j
    rw [Finset.card_univ, Fintype.card_fin] at h
    refine (h.mono (h2.trans (hG.2 _))).congr fun ξ hξ => ?_
    rw [Nat.cast_pow, scaled_period_product hH hξ]
  · rw [Nat.cast_pow, scaled_period_product hH h_loc_17991, norm_prod]
    calc ∏ j, ‖period_matrix_coordinate q j Ω‖ ≤ ∏ _j : Fin s, ((g : ℝ) + 1) ^ D * ((g ! * ((M : ℝ) * 12 ^ (4 * (g + 1)! * g)) ^ g) ^ D *
          (2 ^ D * (((M : ℝ) * D + 1) ^ D * 12 ^ (4 * (g + 1)! * g)) ^ 2)) := by
          gcongr with j
          exact period_family_norm_estimate hM (by positivity) (by exact_mod_cast h_mem_2487) q j
      _ ≤ _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact_mod_cast h3.trans (hG.2 _)

end w_arith.AbelianHeights_1.GradedOperatorExpansion.polynomial_degree_bound_35

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion

open w_arith.AbelianHeights_1.GradedOperatorExpansion.polynomial_degree_bound_35

theorem polynomial_degree_le : polynomial_degree_bound_35 := fun hH _ _ hG _ _ hM =>
  ⟨siegel_family_bounds_of_lift hG hM, fun _ _ => transformed_siegel_family_bounds hH hG hM⟩

end w_arith.AbelianHeights_1.GradedOperatorExpansion
