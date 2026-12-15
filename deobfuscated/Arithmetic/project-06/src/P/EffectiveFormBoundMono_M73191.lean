import P.PlaceSelectionHeightInequality_M39165
import P.Jump_M35996

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open Ari_102 NumberField Module AbcStatement_1 Height w_arith.V
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open w_arith.V.ArithmeticReduction (AdmissiblePolynomialFamily framed_exponent_bounds_1)
open w_arith.V.EffectiveForm_1 (Num_100 Bounded_1 projective_coset_condition)

private def presentation_adjoint_span (g D c s m : ℕ) : ℕ := g * ((D + c + s + 3) * m * g + 2)

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (hg : g ≤ g') :
    Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem arithmetic_polynomial_mono {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {𝓜 : ProjectiveImageCriterion γ s Φ B}
    {g g' : ℕ} (h : projective_coset_condition g 𝓜) (hg : g ≤ g') : projective_coset_condition g' 𝓜 :=
  ⟨h.1.trans hg, effective_form_bound_mono h.2.1 hg, ⟨h.2.2.1.1.trans hg, fun k => effective_form_bound_mono (h.2.2.1.2 k) hg⟩,
    fun f => ⟨(h.2.2.2.1 f).1.trans hg, fun k => effective_form_bound_mono ((h.2.2.2.1 f).2 k) hg⟩,
    fun β => effective_form_bound_mono (h.2.2.2.2 β) hg⟩

private theorem le_iterate_of_le_of_le {G : ℕ → ℕ} (hG : Num_100 G) {b x : ℕ} (hx : x ≤ b) (i : ℕ) : x ≤ G^[i] b :=
  hx.trans (hG.le_iterate_of_growth i b)

private theorem window_twice_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) (i b : ℕ) : 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := hG.add_two_le_majorant_1 (G^[i] b)
  omega

private theorem add_le_succ_iterate {G : ℕ → ℕ} (hG : Num_100 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hji : j ≤ i) : x + y ≤ G^[i + 1] b :=
  hG.lev_100 hx (hG.up hy hji)

private theorem add_le_iterate_succ {G : ℕ → ℕ} (hG : Num_100 G) {i j b x y : ℕ} (hx : x ≤ G^[j] b) (hy : y ≤ G^[i] b)
    (hji : j ≤ i) : x + y ≤ G^[i + 1] b :=
  hG.lev_100 (hG.up hx hji) hy

private theorem polynomial_complexity_le_seven_iterates {G : ℕ → ℕ} (hG : Num_100 G) {g D c s m b : ℕ} (hg : g ≤ b) (h_loc_1476 : D + c ≤ G g)
    (hs : s ≤ b) (hm : m ≤ b) : presentation_adjoint_span g D c s m ≤ G^[7] b := by
  have h1 : D + c ≤ G^[1] b := by
    rw [Function.iterate_one]; exact h_loc_1476.trans (hG.1 hg)
  have h2 : D + c + s ≤ G^[2] b := add_le_succ_iterate hG h1 (le_iterate_of_le_of_le hG hs 0) (by norm_num)
  have h3 : D + c + s + 3 ≤ G^[3] b := hG.lev_100 h2 ((by norm_num : 3 ≤ 1000).trans (hG.thousand_le_majorant b))
  have h4 : (D + c + s + 3) * m ≤ G^[4] b := hG.mat_101 h3 (le_iterate_of_le_of_le hG hm 3)
  have h5 : (D + c + s + 3) * m * g ≤ G^[5] b := hG.mat_101 h4 (le_iterate_of_le_of_le hG hg 4)
  have abv_100 : (D + c + s + 3) * m * g + 2 ≤ G^[6] b := hG.lev_100 h5 (window_twice_le_iterate hG 4 b)
  exact hG.mat_101 (le_iterate_of_le_of_le hG hg 6) abv_100

private theorem nested_growth_iterate_bounds {G : ℕ → ℕ} (hG : Num_100 G) {g l b : ℕ} (hg : g ≤ b) (hl : l ≤ G^[7] b) :
    G (g + l) ≤ G^[9] b ∧ g + G (g + l) ≤ G^[10] b ∧ G (g + G (g + l)) ≤ G^[11] b := by
  have h_loc_9582 : g + l ≤ G^[8] b := add_le_iterate_succ hG (le_iterate_of_le_of_le hG hg 0) hl (by norm_num)
  have h_loc_102 : G (g + l) ≤ G^[9] b := hG.apply_le_iterate_succ h_loc_9582
  have hlo_156 : g + G (g + l) ≤ G^[10] b := add_le_iterate_succ hG (le_iterate_of_le_of_le hG hg 0) h_loc_102 (by norm_num)
  exact ⟨h_loc_102, hlo_156, hG.apply_le_iterate_succ hlo_156⟩

private theorem three_mul_product_add_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {g m b : ℕ} (hg : g ≤ b) (hm : m ≤ b) :
    3 * m * g + 4 ≤ G^[5] b := by
  have h2 : 3 * m ≤ G^[3] b :=
    hG.mat_101 ((by norm_num : 3 ≤ 1000).trans (hG.thousand_le_majorant b)) (le_iterate_of_le_of_le hG hm 2)
  have h3 : 3 * m * g ≤ G^[4] b := hG.mat_101 h2 (le_iterate_of_le_of_le hG hg 3)
  have h4 : 4 ≤ G^[4] b := hG.up ((by norm_num : 4 ≤ 1000).trans (hG.thousand_le_majorant b)) (by norm_num)
  exact hG.lev_100 h3 h4

private theorem nested_window_bound_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {g g' m D l k W A C₁ : ℕ} (hg : g ≤ g') (hm : m ≤ g')
    (hD : D ≤ G g) (hl : l ≤ G^[7] g') (h_loc_1877 : k + W ≤ G (g + l)) (hA : A = W + 1) (hC₁ : C₁ = 3 * m * g + 4) :
    G (g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W + 1) ≤ G^[19] g' := by
  obtain ⟨h_loc_102, hlo_156, -⟩ := nested_growth_iterate_bounds hG hg hl
  have hk : k ≤ G^[9] g' := le_trans (by omega) h_loc_102
  have hW : W ≤ G^[9] g' := le_trans (by omega) h_loc_102
  have hA' : A ≤ G^[10] g' := by
    rw [hA]
    exact hG.lev_100 hW ((by norm_num : 1 ≤ 2).trans (window_twice_le_iterate hG 8 g'))
  have hD' : D ≤ G^[1] g' := by rw [Function.iterate_one]; exact hD.trans (hG.1 hg)
  have hC' : C₁ ≤ G^[5] g' := hC₁ ▸ three_mul_product_add_le_iterate hG hg hm
  have s1 : g' + (g + G (g + l)) ≤ G^[11] g' := add_le_iterate_succ hG (le_iterate_of_le_of_le hG le_rfl 0) hlo_156 (by norm_num)
  have s2 : g' + (g + G (g + l)) + l ≤ G^[12] g' := add_le_succ_iterate hG s1 hl (by norm_num)
  have mul_vec_eq_zero_of_det_ne_zero : g' + (g + G (g + l)) + l + D ≤ G^[13] g' := add_le_succ_iterate hG s2 hD' (by norm_num)
  have determinant_product_equations_of_pos : g' + (g + G (g + l)) + l + D + (k + A) ≤ G^[14] g' :=
    add_le_succ_iterate hG mul_vec_eq_zero_of_det_ne_zero (add_le_iterate_succ hG hk hA' (by norm_num)) (by norm_num)
  have det_102 : g' + (g + G (g + l)) + l + D + (k + A) + C₁ ≤ G^[15] g' := add_le_succ_iterate hG determinant_product_equations_of_pos hC' (by norm_num)
  have dominates_ackermann_of_graded_generators : g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W ≤ G^[16] g' := add_le_succ_iterate hG det_102 hW (by norm_num)
  have inv_seven_mem_valuation_subring : g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W + 1 ≤ G^[17] g' :=
    hG.lev_100 dominates_ackermann_of_graded_generators ((by norm_num : 1 ≤ 2).trans (window_twice_le_iterate hG 15 g'))
  exact hG.up (hG.apply_le_iterate_succ inv_seven_mem_valuation_subring) (by norm_num)

private theorem three_mul_add_one_le_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 3 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith
  exact h2.trans (h1.trans (hG.2 b))

theorem number_field_multivariate_condition : number_field_polynomial_coefficient_condition := by
  intro h_mem_504 h_arg_3057 G G' hG h_loc_2306 h_arg_13254 γ Φ B _ _ _ s 𝓜 I g δ C hs h_arg_197 h_arg_12123 adm_100 hδ hC
  have h_loc_19712 : Num_100 G := hG.1
  obtain ⟨D, c₀, h_loc_1476, h_arg_1178⟩ := h_loc_2306 γ Φ B s 𝓜 g hs adm_100
  have hsg : s ≤ g := by have := adm_100.1; omega
  have h_le_4314 : Fintype.card Φ ≤ g := by have := adm_100.1; omega
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_mem_990 : max C 0 ≤ g := max_le hC hg0
  obtain ⟨l, h_arg_66⟩ : ∃ l, l = presentation_adjoint_span g D c₀ s (Fintype.card Φ) := ⟨_, rfl⟩
  have hl : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ := by
    have hX : (0 : ℝ) ≤ ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ := by positivity
    have e1 : (l : ℝ) * δ = (((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2) * (g * δ) := by
      rw [h_arg_66, presentation_adjoint_span]; push_cast; ring
    rw [e1]
    have h2 := mul_le_mul_of_nonneg_left h_mem_990 hX
    have h3 : (0 : ℝ) ≤ ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_left hδ h3
    rw [mul_one] at h4
    linarith
  obtain ⟨n, W, k, h_loc_18800, hn, h_arg_9289⟩ := h_arg_1178 l
  have h_le_5533 : g ≤ g + G (g + l) := Nat.le_add_right _ _
  obtain ⟨e, he, hF⟩ := h_arg_13254 γ Φ B s 𝓜 I n k (g + G (g + l)) C h_arg_197 h_arg_12123 (arithmetic_polynomial_mono adm_100 h_le_5533) hn
    (by omega) (hC.trans (by exact_mod_cast h_le_5533))
  refine ⟨e, he.trans (hG.le (nested_growth_iterate_bounds h_loc_19712 le_rfl (h_arg_66 ▸ polynomial_complexity_le_seven_iterates h_loc_19712 le_rfl h_loc_1476 hsg h_le_4314)).2.2
    (by norm_num)), fun g' r hg' hr => ?_⟩
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.mp h)
    linarith
  have h_le_2981 : l ≤ G^[7] g' := h_arg_66 ▸ polynomial_complexity_le_seven_iterates h_loc_19712 (by omega) h_loc_1476 (by omega) (by omega)
  obtain ⟨A, hA⟩ : ∃ A, A = W + 1 := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 3 * Fintype.card Φ * g + 4 := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g₂, g₂ = g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W + 1 := ⟨_, rfl⟩
  have hG₂ : G g₂ ≤ G' g' :=
    hG.le (hg₂ ▸ nested_window_bound_le_iterate h_loc_19712 (by omega) (by omega) (le_trans (by omega) h_loc_1476) h_le_2981 (by omega) hA hC₁)
      (by norm_num)
  have hsize : ∀ κ ∈ {κ : AdmissiblePolynomialFamily Φ B s | κ.BoundedAdjointLattice l c₀ W A}, EffectiveForm_1.FiniteIndexData.admissible_family_condition g₂ κ := by
    intro κ hκ
    obtain ⟨h_loc_8836, hκ⟩ := hκ
    refine ⟨fun i => (h_loc_8836 i).trans (by omega), ?_⟩
    rcases hκ with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · have := min_le_right (l + c₀ + ∑ i, (κ.e i).natAbs) W
      omega
    · omega
  have hmax : max k A ≤ k + A := max_le (by omega) (by omega)
  have h_loc_12135 : (g' : ℝ) ≤ g₂ := by exact_mod_cast (show g' ≤ g₂ by omega)
  obtain ⟨ρ', h_loc_17569, h_arg_14175⟩ := hF {κ | κ.BoundedAdjointLattice l c₀ W A} l D (max k A) g₂ (C₁ : ℝ) r (by omega)
    (by exact_mod_cast (show C₁ ≤ g₂ by omega))
    (by have := mul_le_mul_of_nonneg_right h_loc_12135 hr0.le; linarith) hsize (h_arg_9289 A I h_arg_197)
  have h_lt_1294 : 0 < ρ' := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G g₂) : (0 : ℝ) ≤ G g₂) (not_lt.mp h)
    linarith
  have h_loc_13875 : (0 : ℝ) < 3 * W + 1 := by positivity
  have h_loc_13771 : (3 * W + 1 : ℝ) ≤ G' g' := by
    have := three_mul_add_one_le_window h_loc_19712 g₂
    exact_mod_cast (show 3 * W + 1 ≤ G' g' by omega)
  have h_le_5658 : (G g₂ : ℝ) ≤ G' g' := by exact_mod_cast hG₂
  have h_le_6531 : 1 ≤ G' g' := by have := h_loc_19712.weight_lt_of_boundary_bound g₂; omega
  refine ⟨min ρ' (1 / (3 * W + 1 : ℝ)), ?_, ?_⟩
  · rcases min_cases ρ' (1 / (3 * W + 1 : ℝ)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · have := mul_le_mul_of_nonneg_right h_le_5658 h_lt_1294.le
      linarith
    · rw [mul_one_div, le_div_iff₀ h_loc_13875]; linarith
  intro F _ _ J c t ϑ v h_le_7493 h_arg_7972 hc theta_pos_1 wed_100 h_loc_19869 hW h_loc_1938 a b h_loc_2605
  have h_loc_8282 : IsUnit (eval_nested_mv_polynomial c t 𝓜.dl) := isUnit_iff_ne_zero.2 h_loc_19869
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (h_arg_197 F c t ϑ v h_arg_7972 h_loc_8282 hW h_loc_1938).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', h_loc_5865⟩ :=
    h_arg_3057 γ Φ B s 𝓜 l D c₀ W A (by omega) F v a b hInv
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ finrank ℚ F := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    exact_mod_cast this
  obtain ⟨h_arg_11588, h_arg_2881⟩ := h_mem_504 F
  have hm0 : 0 < min ρ' (1 / (3 * W + 1 : ℝ)) := lt_min h_lt_1294 (by positivity)
  have h_le_1814 : min ρ' (1 / (3 * W + 1 : ℝ)) ≤ 1 / (3 * W + 1 : ℝ) := min_le_right _ _
  have polynomial_condition_6 : 1 / (3 * W + 1 : ℝ) ≤ 1 := by
    rw [div_le_one h_loc_13875]
    have : (0 : ℝ) ≤ W := Nat.cast_nonneg W
    linarith
  have h_loc_10918 : 1 ≤ min ρ' (1 / (3 * W + 1 : ℝ)) * J := ((h_arg_2881 _).1).trans h_le_7493
  have h_loc_16021 : 0 < J := by
    rcases le_or_gt J 0 with h_loc_16021 | h_loc_16021
    · linarith [mul_nonpos_of_nonneg_of_nonpos hm0.le h_loc_16021]
    · exact h_loc_16021
  have h_loc_12174 : (3 * W + 1 : ℝ) ≤ J := by
    have h1 : 1 ≤ 1 / (3 * W + 1 : ℝ) * J := h_loc_10918.trans (mul_le_mul_of_nonneg_right h_le_1814 h_loc_16021.le)
    rw [one_div_mul_eq_div, le_div_iff₀ h_loc_13875, one_mul] at h1
    exact h1
  have h_le_4818 : min ρ' (1 / (3 * W + 1 : ℝ)) * J ≤ J := by
    have := mul_le_mul_of_nonneg_right (h_le_1814.trans polynomial_condition_6) h_loc_16021.le
    linarith
  have h_loc_22888 : min ρ' (1 / (3 * W + 1 : ℝ)) * J ≤ ρ' * J := mul_le_mul_of_nonneg_right (min_le_left _ _) h_loc_16021.le
  have hFE : logarithmic_field_height F ≤ J := by
    rw [← h_arg_11588]
    exact (((h_arg_2881 1).2.2 _ h_le_6531).trans h_le_7493).trans h_le_4818
  have has_matrix_derivative_at_ratio : (0 : ℝ) < finrank ℚ F := by linarith
  have hle_101 : ∀ f, logHeight₁ (v f) ≤ finrank ℚ F * max C 0 * J := by
    intro f
    have h := wed_100 f
    simp only [AbcStatement_1.ht] at h
    rw [div_le_iff₀ has_matrix_derivative_at_ratio] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0) (mul_nonneg h_loc_16021.le has_matrix_derivative_at_ratio.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * finrank ℚ F * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (finrank ℚ F : ℝ) * max C 0 * J :=
          Finset.sum_le_sum fun f _ => hle_101 f
      _ = Fintype.card Φ * finrank ℚ F * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_loc_12600 : ∑ f, ht (v f) ≤ Fintype.card Φ * g * J := by
    calc ∑ f, ht (v f) ≤ ∑ _f : Φ, (g : ℝ) * J :=
          Finset.sum_le_sum fun f _ => (wed_100 f).trans (mul_le_mul_of_nonneg_right hC h_loc_16021.le)
      _ = Fintype.card Φ * g * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_le_3989 : (A : ℝ) = W + 1 := by rw [hA]; push_cast; ring
  have h_ne_zero_1198 : (0 : ℝ) < A := by rw [h_le_3989]; positivity
  have tan_101 : (0 : ℝ) ≤ (W : ℝ) / (A : ℝ) := by positivity
  have tangent_size_one_of_height_axioms : (W : ℝ) / (A : ℝ) ≤ 1 := by
    rw [div_le_one h_ne_zero_1198, h_le_3989]; linarith
  have pol_110 : (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ)) ≤
      3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) := by
    have e1 : (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) / (A : ℝ)) := by ring
    rw [e1]
    calc 3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) / (A : ℝ))
        ≤ 3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) * ((W : ℝ) / (A : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) tan_101
      _ ≤ 3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) * 1 := mul_le_mul_of_nonneg_left tangent_size_one_of_height_axioms (by positivity)
      _ = 3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) := mul_one _
  have polynomial_relation_iff : (W : ℝ) * (3 * finrank ℚ F) ≤ finrank ℚ F * J := by
    have := mul_le_mul_of_nonneg_left h_loc_12174 has_matrix_derivative_at_ratio.le
    linarith
  have h_loc_5449 : (0 : ℝ) ≤ finrank ℚ F * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left h_loc_2605 (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl h_loc_5449
  have root_relations := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine h_arg_14175 F J c t ϑ v u a' b' (((h_arg_2881 _).2.2 _ hG₂).trans (h_le_7493.trans h_loc_22888)) h_arg_7972
    (fun g => (hc g).trans h_loc_22888) theta_pos_1 wed_100 ?_ h_loc_19869 hW h_loc_1938
    (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · intro j
    refine (hu j).trans ?_
    have h_loc_2034 : (C₁ : ℝ) = 3 * Fintype.card Φ * g + 4 := by rw [hC₁]; push_cast; ring
    rw [h_loc_2034]
    linarith
  · have hsplit : (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ) + 3 * finrank ℚ F) =
        (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ)) + (W : ℝ) * (3 * finrank ℚ F) := by ring
    rw [hsplit] at h_loc_5865
    linarith

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
