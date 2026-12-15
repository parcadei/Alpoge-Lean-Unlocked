import P.InvariantFamilyPolynomialBounds_M48614
import P.AdaptedFamilyMono_M28497

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open w_arith.V.is_adapted_family w_arith.V.EffectiveForm_1.FiniteIndexData.IntegralPolynomialModels

theorem finite_support_polynomial_bound : polynomial_criterion_of_finite_index_lift := by
  intro witt_variable_renaming_of_polynomial_bounds G G' h_loc_18270 wide algebra short bound γ α β σ _ _ _ _ den num e u n k d a a' κ E g
    r₁ hn hsize hden hnum hr₁
  classical
  have hG : Num_100 G := h_loc_18270.1
  have hg1 : 1 ≤ g := by omega
  set r : ℝ := min r₁ 1 with h_arg_1849
  have h_loc_23712 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hr : 1 ≤ g * r := by
    rcases min_cases r₁ 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h_arg_1849, h] <;> linarith
  have hr1 : r ≤ 1 := min_le_right _ _
  have hr0 : 0 < r := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg g : (0 : ℝ) ≤ g)
    linarith
  let _ : Fintype (indexed_polynomial_ring σ κ) :=
    @Fintype.ofFinite _ (Finsupp.finite_of_degree_eq κ).to_subtype
  set m : ℕ := Fintype.card (indexed_polynomial_ring σ κ) with hm
  have h_le_4818 : m ≤ (κ + 1) ^ Fintype.card σ := card_fixed_degree_le σ κ
  set c₀ := (algebra d g n k a a' κ E hn).choose with hc₀
  have h_le_5016 : c₀ ≤ G (d + g + n + k + a + a' + κ + E) :=
    (algebra d g n k a a' κ E hn).choose_spec.1
  set PeriodGrowthBounds : ℕ := G (d + m) with h_le_1542
  have h_le_5179 : (short d (indexed_polynomial_ring σ κ)).choose ≤ PeriodGrowthBounds :=
    (short d (indexed_polynomial_ring σ κ)).choose_spec.1
  set N₂ : ℕ := G (g + 1) with hN₂
  set W₀ : ℕ := κ * k + PeriodGrowthBounds + 2 with h_loc_19809
  set ModularBranchData : ℕ := G g * (k + 1) + 2 * d with h_mem_1963
  set T : ℕ := k + a * k + (d + 1 + E) * ModularBranchData + 2 * W₀ with hT
  set A : ℕ := c₀ * T + 1 + a' * W₀ + d * a' * W₀ with hA
  set Γ : ℕ → ℕ := fun j => 4 * A * g * (4 * W₀ * d * g + 1) ^ j with hΓ
  have h_loc_23877 : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j :=
    geometric_sum_le_quarter_term A W₀ d g hr
  set h_loc_3423 : ℕ := ∑ j ∈ Finset.range d, Γ j with h_le_292
  set K₁ : ℕ := k + d * (2 * ModularBranchData + W₀ + m * W₀ + m.factorial) with hK₁
  set k₀ : ℕ := G (d + g + n + k + a + a' + κ + E + h_loc_3423) with hk₀
  set k' : ℕ := k₀ + k + 2 + T + h_loc_3423 + N₂ + K₁ with hk'
  have h_lt_883 : 0 < k' := by omega
  set ρ' := (wide d (parameter_index_type α β (indexed_polynomial_ring σ κ))
    (β ⊕ Bool ⊕ (indexed_polynomial_ring σ κ) × (indexed_polynomial_ring σ κ)) n (d + 1) k' hn h_lt_883).choose with h_loc_17569
  have h_loc_21368 := (wide d (parameter_index_type α β (indexed_polynomial_ring σ κ))
    (β ⊕ Bool ⊕ (indexed_polynomial_ring σ κ) × (indexed_polynomial_ring σ κ)) n (d + 1) k' hn h_lt_883).choose_spec.1
  set X : ℕ := d + Fintype.card (parameter_index_type α β (indexed_polynomial_ring σ κ)) +
    Fintype.card (β ⊕ Bool ⊕ (indexed_polynomial_ring σ κ) × (indexed_polynomial_ring σ κ)) + n +
    (d + 1) + k' with hX
  set R : ℕ := 4 * g * (PeriodGrowthBounds + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * G X with hR
  have h_loc_22470 : R ≤ G' g := by
    have h0 : ∀ x, x ≤ g → x ≤ G^[0] g := fun x h => h
    have has_matrix_derivative_at_ratio := h0 d (by omega)
    have form_nonneg_of_mem := h0 n (by omega)
    have matrix_comparison_of_local_data := h0 k (by omega)
    have ha0 := h0 a (by omega)
    have h_lt_1251 := h0 a' (by omega)
    have h_loc_8506 := h0 κ (by omega)
    have h_loc_1940 := h0 E (by omega)
    have hα0 := h0 (Fintype.card α) (by omega)
    have h_ne_zero_1056 := h0 (Fintype.card β) (by omega)
    have h_le_6533 := h0 (Fintype.card σ) (by omega)
    have h1 := le_iterate_of_growth hG 1 g
    have h2 := le_iterate_of_growth hG 2 g
    have h4 := le_iterate_of_growth hG 4 g
    have h_loc_9582 := le_iterate_of_growth hG 8 g
    have thr_100 : m ≤ G^[3] g := h_le_4818.trans (pow_le_span_bounded_monomials hG (lev_100 hG h_loc_8506 h1) h_le_6533)
    have h_le_5671 : PeriodGrowthBounds ≤ G^[5] g := apply_le_iterate_succ hG (le_iterate_of_le_of_le hG (lev_100 hG has_matrix_derivative_at_ratio thr_100) le_rfl)
    have h_le_7706 : N₂ ≤ G^[3] g := apply_le_iterate_succ hG (lev_100 hG (h0 g le_rfl) h1)
    have h_le_6655 : c₀ ≤ G^[2] g :=
      h_le_5016.trans (apply_le_iterate_succ hG (le_iterate_of_le_of_le hG (lev_100 hG (h0 g le_rfl) (h0 g le_rfl))
        le_rfl |>.trans' (by omega)))
    have h_le_740 : W₀ ≤ G^[7] g := lev_100 hG (lev_100 hG (mat_101 hG h_loc_8506 matrix_comparison_of_local_data) h_le_5671) h2 |>.trans
      (maj_100 hG (by norm_num) g)
    have h_le_7003 : ModularBranchData ≤ G^[4] g := (lev_100 hG (mat_101 hG (apply_le_iterate_succ hG (h0 g le_rfl))
      (lev_100 hG matrix_comparison_of_local_data h1)) (mat_101 hG h2 has_matrix_derivative_at_ratio)).trans (maj_100 hG (by norm_num) g)
    have h_le_889 : T ≤ G^[9] g := (lev_100 hG (lev_100 hG (lev_100 hG matrix_comparison_of_local_data (mat_101 hG ha0 matrix_comparison_of_local_data))
      (mat_101 hG (lev_100 hG (lev_100 hG has_matrix_derivative_at_ratio h1) h_loc_1940) h_le_7003)) (mat_101 hG h2 h_le_740)).trans
      (maj_100 hG (by norm_num) g)
    have h_le_3046 : A ≤ G^[13] g := (lev_100 hG (lev_100 hG (lev_100 hG (mat_101 hG h_le_6655 h_le_889) h1)
      (mat_101 hG h_lt_1251 h_le_740)) (mat_101 hG (mat_101 hG has_matrix_derivative_at_ratio h_lt_1251) h_le_740)).trans
      (maj_100 hG (by norm_num) g)
    have h_le_8282 : 4 * W₀ * d * g + 1 ≤ G^[11] g := (lev_100 hG (mat_101 hG (mat_101 hG
      (mat_101 hG h4 h_le_740) has_matrix_derivative_at_ratio) (h0 g le_rfl)) h1).trans (maj_100 hG (by norm_num) g)
    have h_le_292 : h_loc_3423 ≤ G^[17] g := by
      have hle : h_loc_3423 ≤ d * (4 * A * g * (4 * W₀ * d * g + 1) ^ d) := by
        refine (Finset.sum_le_card_nsmul (Finset.range d) Γ (4 * A * g * (4 * W₀ * d * g + 1) ^ d)
          fun j hj => ?_).trans_eq (by rw [Finset.card_range, smul_eq_mul])
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
          (Finset.mem_range.mp hj).le)
      exact hle.trans ((mat_101 hG has_matrix_derivative_at_ratio (mat_101 hG (mat_101 hG (mat_101 hG h4 h_le_3046) (h0 g le_rfl))
        (pow_le_span_bounded_monomials hG h_le_8282 has_matrix_derivative_at_ratio))).trans (maj_100 hG (by norm_num) g))
    have h_le_3688 : k₀ ≤ G^[19] g := apply_le_iterate_succ hG ((lev_100 hG (le_iterate_of_le_of_le hG
      (lev_100 hG (h0 g le_rfl) (h0 g le_rfl)) (by norm_num : 1 ≤ 1) |>.trans' (by omega)) h_le_292).trans
      (maj_100 hG (by norm_num) g))
    have h_le_2595 : K₁ ≤ G^[12] g := (lev_100 hG matrix_comparison_of_local_data (mat_101 hG has_matrix_derivative_at_ratio (lev_100 hG (lev_100 hG (lev_100 hG
      (mat_101 hG h2 h_le_7003) h_le_740) (mat_101 hG thr_100 h_le_740)) (factorial_mul_exp_pow_le hG thr_100)))).trans
      (maj_100 hG (by norm_num) g)
    have h_le_8821 : k' ≤ G^[25] g := (lev_100 hG (lev_100 hG (lev_100 hG (lev_100 hG (lev_100 hG
      (lev_100 hG h_le_3688 matrix_comparison_of_local_data) h2) h_le_889) h_le_292) h_le_7706) h_le_2595).trans
      (maj_100 hG (by norm_num) g)
    have h_le_5071 : Fintype.card (parameter_index_type α β (indexed_polynomial_ring σ κ)) ≤ G^[8] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      exact (lev_100 hG (lev_100 hG hα0 h_ne_zero_1056) (lev_100 hG h4 (lev_100 hG thr_100
        (mat_101 hG thr_100 (mat_101 hG thr_100 h2))))).trans (maj_100 hG (by norm_num) g)
    have h_le_1152 : Fintype.card (β ⊕ Bool ⊕ (indexed_polynomial_ring σ κ) ×
        (indexed_polynomial_ring σ κ)) ≤ G^[6] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
      exact (lev_100 hG h_ne_zero_1056 (lev_100 hG h2 (mat_101 hG thr_100 thr_100))).trans
        (maj_100 hG (by norm_num) g)
    have h_le_1295 : X ≤ G^[30] g := (lev_100 hG (lev_100 hG (lev_100 hG (lev_100 hG (lev_100 hG has_matrix_derivative_at_ratio
      h_le_5071) h_le_1152) form_nonneg_of_mem) (lev_100 hG has_matrix_derivative_at_ratio h1)) h_le_8821).trans (maj_100 hG (by norm_num) g)
    have hR : R ≤ G^[40] g := (lev_100 hG (lev_100 hG (mat_101 hG (mat_101 hG h4 (h0 g le_rfl))
      (lev_100 hG h_le_5671 h1)) (lev_100 hG (mat_101 hG (mat_101 hG h_loc_9582 h_loc_1940) (pow_le_span_bounded_monomials hG has_matrix_derivative_at_ratio h2)) h1))
      (mat_101 hG (lev_100 hG h_le_7706 h1) (apply_le_iterate_succ hG h_le_1295))).trans
      (maj_100 hG (by norm_num) g)
    have hj := h_loc_18270.2 g
    rw [Function.iterate_one] at hj
    exact hR.trans ((iterate_le_jump_2 hG (by norm_num) g).trans hj)
  have h_lt_205 : (0 : ℝ) < R := by positivity
  have h_loc_4634 : (R : ℝ) = 4 * g * (PeriodGrowthBounds + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * G X := by
    rw [hR]
    push_cast
    ring
  have h_lt_1294 : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le h_loc_21368) (Nat.cast_nonneg _)
  set ρ : ℝ := 1 / R with hρ
  have h_lt_505 : 0 < ρ := by positivity
  have hR₁ : (0 : ℝ) ≤ 4 * g * (PeriodGrowthBounds + 1) := by positivity
  have hR₂ : (0 : ℝ) ≤ 8 * E * d ^ 2 := by positivity
  have h_loc_19996 : (0 : ℝ) ≤ (N₂ + 1) * G X := by positivity
  have h_le_5827 : ρ ≤ 1 := by
    rw [hρ, div_le_one h_lt_205, h_loc_4634]
    linarith
  have h_le_7490 : (4 * g * (PeriodGrowthBounds + 1) : ℝ) ≤ R := by
    rw [h_loc_4634]
    linarith
  have h_loc_18951 : ρ ≤ r / (4 * (PeriodGrowthBounds + 1)) := by
    rw [hρ, div_le_div_iff₀ h_lt_205 (by positivity), one_mul]
    have h1 : r * (4 * g * (PeriodGrowthBounds + 1)) ≤ r * R := mul_le_mul_of_nonneg_left h_le_7490 hr0.le
    have h2 := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 4 * (PeriodGrowthBounds + 1))
    linarith
  have h_loc_12641 : ρ ≤ 1 / (8 * E * d ^ 2 + 1) := by
    rw [hρ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [h_loc_4634]
    linarith
  have h_le_7320 : ρ ≤ ρ' / (N₂ + 1) := by
    rw [hρ, div_le_div_iff₀ h_lt_205 (by positivity), one_mul]
    have h1 : ((N₂ + 1) * G X : ℝ) ≤ R := by
      rw [h_loc_4634]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 h_lt_1294.le
    have h3 := mul_le_mul_of_nonneg_left h_loc_21368 (by positivity : (0 : ℝ) ≤ N₂ + 1)
    linarith
  refine ⟨ρ, ?_, finite_variable_denominator_bound witt_variable_renaming_of_polynomial_bounds hG wide algebra short bound den num e u hn hg1
    (by omega) (by omega) hden hnum hr0 hr1 (min_le_left _ _) h_le_5179 h_loc_19809 h_mem_1963 hT hA h_loc_23877 hK₁ le_rfl
    h_lt_883 h_lt_505 h_le_5827 h_loc_18951 h_loc_12641 h_le_7320⟩
  rw [hρ, mul_one_div, le_div_iff₀ h_lt_205, one_mul]
  exact_mod_cast h_loc_22470

end w_arith.V.EffectiveForm_1.FiniteIndexData
