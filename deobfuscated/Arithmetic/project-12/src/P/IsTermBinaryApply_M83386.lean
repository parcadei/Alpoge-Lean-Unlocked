import P.FieldValuedPoint_M60787

noncomputable section

namespace w_arith.ExtValProp

open Classical w_arith.PolyValuations w_arith.BaseValGeom IntermediateField

namespace primitive_derivation_of_smooth_presentation


theorem rep {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (eta_100 γ, -sum_109 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [eta_100, sum_109]

theorem lex_real_part_of_pair (r : ℝ) (n : ℤ) :
    eta_100 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [eta_100]

theorem mem_level_of_galois_compatibility (r : ℝ) (n : ℤ) :
    sum_109 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [sum_109]

theorem lex_value_lt_iff_1 (r s : ℝ) (m n : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex (s, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔
      r < s ∨ r = s ∧ m < n := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem val_131 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : eta_100 (x * y) = eta_100 x + eta_100 y := by
  rw [rep hx, rep hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, lex_real_part_of_pair]

theorem mul_103 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : sum_109 (x * y) = sum_109 x + sum_109 y := by
  rw [rep hx, rep hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, mem_level_of_galois_compatibility]
  ring


section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuation_max_four_eq (w : Valuation F Γ) (a : Fin 4 → F) :
    n746359 w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem valuation_size_transform (w : Valuation F Γ) (a : Fin 4 → F) : n746359 w (exi_116 a) = n746359 w a := by
  rw [valuation_max_four_eq, valuation_max_four_eq]; simp [exi_116, max_comm]

theorem pair_ratio_swap_blocks (w : Valuation F Γ) (a : Fin 4 → F) :
    e721402 w (exi_116 a) = max (w (a 2)) (w (a 3)) / n746359 w a := by
  rw [e721402, valuation_size_transform]; simp [exi_116]

theorem coordinate_transform_involutive (a : Fin 4 → F) : exi_116 (exi_116 a) = a := by
  funext i; fin_cases i <;> rfl

theorem valuation_two_le_one_1 (w : Valuation F Γ) : w 2 ≤ 1 := by
  have : (2 : F) = 1 + 1 := by norm_num
  rw [this]; exact (Valuation.map_add w 1 1).trans (by simp)

theorem valuation_four_eq_two_sq (w : Valuation F Γ) : w 4 = w 2 ^ 2 := by
  rw [← map_pow]; norm_num

theorem valuation_four_le_one (w : Valuation F Γ) : w 4 ≤ 1 := by
  rw [valuation_four_eq_two_sq]; exact pow_le_one₀ zero_le (valuation_two_le_one_1 w)

theorem valuation_factor_ne_zero (w : Valuation F Γ) (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) : n746359 w a ≠ 0 := by
  rw [valuation_max_four_eq]; intro h0
  have : w (a 0) ≤ 0 := h0 ▸ le_max_of_le_left (le_max_left _ _)
  exact h 0 ((Valuation.zero_iff w).mp (le_antisymm this zero_le))

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem transform_false (a : Fin 4 → F) : max_101 false a = a := rfl
theorem bool_transform_true (a : Fin 4 → F) : max_101 true a = exi_116 a := rfl

theorem directional_tuple_valuation_invariant (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) : n746359 w (max_101 s a) = n746359 w a := by
  cases s
  · rfl
  · exact valuation_size_transform w a

theorem quad_ratio_eq_block_height (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (s : Bool)
    (hR : measure_regular_on D w δ (max_101 s a)) : e721402 w (max_101 s a) = scaled_from_cols_weight_le w a := by
  have hN : 0 < n746359 w a := zero_lt_iff.mpr (valuation_factor_ne_zero w a ha)
  have hM : n746359 w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := valuation_max_four_eq w a
  have hem : e721402 w a = max (w (a 0)) (w (a 1)) / n746359 w a := rfl
  have h_loc_3235 := pair_ratio_swap_blocks w a
  have aev_102 : scaled_from_cols_weight_le w a = min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / n746359 w a := rfl
  set p := max (w (a 0)) (w (a 1))
  set q := max (w (a 2)) (w (a 3))
  have mat_106 : p ≤ n746359 w a := hM ▸ le_max_left _ _
  have h_loc_8304 : q ≤ n746359 w a := hM ▸ le_max_right _ _
  cases s
  · rw [transform_false] at hR ⊢
    rw [hem, aev_102]; congr 1
    unfold measure_regular_on at hR
    split_ifs at hR with h
    · rw [hem, div_lt_one₀ hN] at h
      have : p < q := by
        rw [hM] at h; rcases lt_max_iff.mp h with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      exact (min_eq_left this.le).symm
    · rw [hem, div_lt_one₀ hN, not_lt] at h
      have h1 := hR.1
      rw [h_loc_3235, div_eq_one_iff_eq hN.ne'] at h1
      rw [le_antisymm mat_106 h, h1, min_self]
  · rw [bool_transform_true] at hR ⊢
    rw [h_loc_3235, aev_102]; congr 1
    unfold measure_regular_on at hR
    split_ifs at hR with h
    · rw [h_loc_3235, div_lt_one₀ hN] at h
      have : q < p := by
        rw [hM] at h; rcases lt_max_iff.mp h with h | h
        · exact h
        · exact absurd h (lt_irrefl _)
      exact (min_eq_right this.le).symm
    · rw [h_loc_3235, div_lt_one₀ hN, not_lt] at h
      have h1 := hR.1
      rw [coordinate_transform_involutive, hem, div_eq_one_iff_eq hN.ne'] at h1
      rw [le_antisymm h_loc_8304 h, h1, min_self]

theorem local_statistic_eq_pow_sub (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    loc_100 a = a 2 ^ 8 - a 3 ^ 8 := by
  rw [loc_100]; linear_combination heq

theorem local_value_cond_swap (w : Valuation F Γ) (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (s : Bool) : o097893 w (max_101 s a) = o097893 w a := by
  cases s
  · rfl
  · rw [bool_transform_true, o097893, o097893, valuation_size_transform, local_statistic_eq_pow_sub a heq]; rfl

theorem eventually_eq_of_pow_eq (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : SquareCornerBounds w a) :
    w (a 0) = w (a 1) ∧ w (a 2) = w (a 3) := by
  have hN : 0 < n746359 w a := zero_lt_iff.mpr (valuation_factor_ne_zero w a ha)
  have h_loc_9978 : 0 < n746359 w a ^ 8 := pow_pos hN 8
  set m := min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3)))
  have hb : w (loc_100 a) < m ^ 8 := by
    have h1 : o097893 w a < (m / n746359 w a) ^ 8 :=
      lt_of_lt_of_le hn (mul_le_of_le_one_left zero_le (valuation_four_le_one w))
    rw [o097893, div_pow] at h1
    exact (div_lt_div_iff_of_pos_right h_loc_9978).mp h1
  have key : ∀ x y : F, loc_100 a = x ^ 8 - y ^ 8 → m ≤ max (w x) (w y) → w x = w y := by
    intro x y hxy hm
    by_contra eva_108
    have h_loc_17294 : m ^ 8 ≤ max (w x) (w y) ^ 8 := pow_le_pow_left₀ zero_le hm 8
    rcases lt_or_gt_of_ne eva_108 with h | h
    · have h_loc_9582 : w (x ^ 8) < w (y ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [hxy, Valuation.map_sub_eq_of_lt_right _ h_loc_9582, map_pow] at hb
      rw [max_eq_right h.le] at h_loc_17294; exact absurd (lt_of_lt_of_le hb h_loc_17294) (lt_irrefl _)
    · have h_loc_9582 : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [hxy, Valuation.map_sub_eq_of_lt_left _ h_loc_9582, map_pow] at hb
      rw [max_eq_left h.le] at h_loc_17294; exact absurd (lt_of_lt_of_le hb h_loc_17294) (lt_irrefl _)
  exact ⟨key _ _ rfl (min_le_left _ _), key _ _ (local_statistic_eq_pow_sub a heq) (min_le_right _ _)⟩
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem pair_swap_apply (a : Fin 4 → F) (k : Fin 4) : exi_116 a k = a (![2, 3, 0, 1] k) := by
  fin_cases k <;> rfl

theorem minor_valuation_le_sup (w : Valuation F Γ) (a : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D (exi_116 a) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2) := by
  apply Finset.sup_le
  rintro ⟨i, j⟩ -
  have : exi_101 D (exi_116 a) i j = exi_101 D a (![2, 3, 0, 1] i) (![2, 3, 0, 1] j) := by
    simp only [exi_101, pair_swap_apply]
  rw [this]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2)) (Finset.mem_univ (_, _))

theorem differential_height_bool_transform (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) :
    f670928 D w (max_101 s a) = f670928 D w a := by
  cases s
  · rfl
  · rw [bool_transform_true, f670928, f670928, valuation_size_transform]
    congr 1
    apply le_antisymm (minor_valuation_le_sup w a)
    have := minor_valuation_le_sup (D := D) w (exi_116 a)
    rwa [coordinate_transform_involutive] at this

theorem minor_bound_transform (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) :
    o153732 D w (max_101 s a) = o153732 D w a := by
  cases s
  · rfl
  · rw [bool_transform_true, o153732, o153732, valuation_size_transform, max_comm]; rfl

theorem valuation_entry_le_factor_mul_norm_sq (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (i j : Fin 4) :
    w (exi_101 D a i j) ≤ f670928 D w a * n746359 w a ^ 2 := by
  have hN : 0 < n746359 w a ^ 2 := pow_pos (zero_lt_iff.mpr (valuation_factor_ne_zero w a ha)) 2
  rw [f670928, div_mul_cancel₀ _ hN.ne']
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem normalized_statistic_identity_1 (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x * y = a 1 * a 3) :
    generic_fiber_trdeg_formula D a ^ 2 =
      (exi_101 D a 3 1 / y ^ 2) ^ 4 * (loc_100 a / y ^ 8) ^ 2 / ((x / y) ^ 4 * (4 * (x / y) ^ 8)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : generic_fiber_trdeg_formula D a = exi_101 D a 3 1 ^ 2 * loc_100 a / (2 * (a 1 * a 3) ^ 6) := by
    simp only [generic_fiber_trdeg_formula, lam]; field_simp
  rw [e, ← hxy]; field_simp; ring

theorem corner_differential_bound (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (hme_100 : Com_101 D a)
    (hz : value_group_condition D w δ a X) (hn : SquareCornerBounds w a) (h2 : (2 : F) ≠ 0) : w (generic_fiber_trdeg_formula D a) ≤ X := by
  obtain ⟨s, hR, hz2, -⟩ := hz
  have ha := hme_100.ne
  have hN : 0 < n746359 w a := zero_lt_iff.mpr (valuation_factor_ne_zero w a ha)
  obtain ⟨hei_103, h23⟩ := eventually_eq_of_pow_eq w a ha hme_100.eq hn
  have hem := quad_ratio_eq_block_height w δ a ha s hR
  have hpos : p531163 D w (max_101 s a) ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
  rw [p531163, hem, local_value_cond_swap w a hme_100.eq, differential_height_bool_transform] at hpos
  rw [max_eq_right hn.le] at hpos
  have hnA : n746359 w a = max (w (a 1)) (w (a 3)) := by rw [valuation_max_four_eq, hei_103, h23, max_self, max_self]
  have aev_102 : scaled_from_cols_weight_le w a = min (w (a 1)) (w (a 3)) / n746359 w a := by
    rw [scaled_from_cols_weight_le, hei_103, h23, max_self, max_self]
  have hep : w (exi_101 D a 3 1) / n746359 w a ^ 2 ≤ f670928 D w a := by
    rw [div_le_iff₀ (pow_pos hN 2)]; exact valuation_entry_le_factor_mul_norm_sq w a ha 3 1
  have hw1 : w (a 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (ha 1)
  have h_le_4175 : w (a 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (ha 3)
  have hne_108 : 0 < scaled_from_cols_weight_le w a := by
    rw [aev_102]; apply div_pos _ hN
    rcases min_choice (w (a 1)) (w (a 3)) with h | h <;> rw [h] <;> exact zero_lt_iff.mpr ‹_›
  have hden : 0 < scaled_from_cols_weight_le w a ^ 4 * (w 4 * scaled_from_cols_weight_le w a ^ 8) := by
    have : (0 : Γ) < w 4 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2))
    exact mul_pos (pow_pos hne_108 4) (mul_pos this (pow_pos hne_108 8))
  suffices h : w (generic_fiber_trdeg_formula D a) ^ 2 ≤ X ^ 2 from
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  refine le_trans ?_ hpos
  calc w (generic_fiber_trdeg_formula D a) ^ 2
      = (w (exi_101 D a 3 1) / n746359 w a ^ 2) ^ 4 * o097893 w a ^ 2 / (scaled_from_cols_weight_le w a ^ 4 * (w 4 * scaled_from_cols_weight_le w a ^ 8)) := by
        rw [o097893, aev_102, hnA]
        rcases le_total (w (a 1)) (w (a 3)) with h | h
        · rw [min_eq_left h, max_eq_right h, ← map_pow,
            normalized_statistic_identity_1 a ha (a 1) (a 3) (ha 1) (ha 3) rfl]
          simp only [map_div₀, map_mul, map_pow]
        · rw [min_eq_right h, max_eq_left h, ← map_pow,
            normalized_statistic_identity_1 a ha (a 3) (a 1) (ha 3) (ha 1) (mul_comm _ _)]
          simp only [map_div₀, map_mul, map_pow]
    _ ≤ f670928 D w a ^ 4 * o097893 w a ^ 2 / (scaled_from_cols_weight_le w a ^ 4 * (w 4 * scaled_from_cols_weight_le w a ^ 8)) := by
        rw [div_le_div_iff_of_pos_right hden]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hep 4) le_rfl
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

def is_term_binary_apply (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (a 0 ^ 7 * exi_101 D a 1 0 / a 1) / (2 * a 1 ^ 4 * a 3 ^ 4)
def span_pow_le_derivation_filtration (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (a 2 ^ 7 * exi_101 D a 3 2 / a 3) / (2 * a 1 ^ 4 * a 3 ^ 4)

theorem derivation_eighth_power_sum (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (h_loc_9582 : (8 : F) ≠ 0) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  apply mul_left_cancel₀ h_loc_9582
  norm_num at h
  linear_combination h

theorem derivation_difference_eq (a : Fin 4 → F) (hme_100 : Com_101 D a) (h_loc_9582 : (8 : F) ≠ 0) : generic_fiber_trdeg_formula D a = span_pow_le_derivation_filtration D a - is_term_binary_apply D a := by
  have h1 := hme_100.ne 1
  have h3 := hme_100.ne 3
  have hd := derivation_eighth_power_sum (D := D) a hme_100.eq h_loc_9582
  have exists_mvpolynomial_of_bivariate : a 1 * a 2 ^ 7 * exi_101 D a 3 2 - a 0 ^ 7 * a 3 * exi_101 D a 1 0 = exi_101 D a 3 1 * loc_100 a := by
    simp only [exi_101, loc_100]
    linear_combination (-(a 1 * a 3)) * hd + (a 1 * D (a 3)) * hme_100.eq
  have hlo_102 : a 2 ^ 7 * exi_101 D a 3 2 / a 3 - a 0 ^ 7 * exi_101 D a 1 0 / a 1 = lam D a * loc_100 a := by
    rw [lam]; field_simp
    linear_combination exists_mvpolynomial_of_bivariate
  simp only [generic_fiber_trdeg_formula, is_term_binary_apply, span_pow_le_derivation_filtration]
  rw [← sub_div, ← mul_sub, hlo_102]; ring
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem valuation_two_pos (w : Valuation F Γ) (h2 : (2 : F) ≠ 0) : 0 < w 2 :=
  zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h2)

theorem nonarchimedean_prod_bound (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : o153732 D w a * f670928 D w a ≤ w 2 * X) (i j : Fin 4) (g : F)
    (hg : w g ≤ max (w (exi_101 D a 0 1)) (w (exi_101 D a 2 3))) :
    w (exi_101 D a i j) * w g / (w 2 * n746359 w a ^ 4) ≤ X := by
  have hN : 0 < n746359 w a := zero_lt_iff.mpr (valuation_factor_ne_zero w a ha)
  have hN2 : 0 < n746359 w a ^ 2 := pow_pos hN 2
  rw [div_le_iff₀ (mul_pos (valuation_two_pos w h2) (pow_pos hN 4))]
  have hg' : w g ≤ o153732 D w a * n746359 w a ^ 2 := by
    rw [o153732, div_mul_cancel₀ _ hN2.ne']; exact hg
  calc w (exi_101 D a i j) * w g ≤ (f670928 D w a * n746359 w a ^ 2) * (o153732 D w a * n746359 w a ^ 2) :=
        mul_le_mul' (valuation_entry_le_factor_mul_norm_sq w a ha i j) hg'
    _ = (o153732 D w a * f670928 D w a) * n746359 w a ^ 4 := by
        rw [show n746359 w a ^ 4 = n746359 w a ^ 2 * n746359 w a ^ 2 by rw [← pow_add]]
        simp only [mul_comm, mul_assoc, mul_left_comm]
    _ ≤ (w 2 * X) * n746359 w a ^ 4 := mul_le_mul' hnn le_rfl
    _ = X * (w 2 * n746359 w a ^ 4) := by simp only [mul_comm, mul_left_comm]

theorem first_pair_derivation_bound (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : o153732 D w a * f670928 D w a ≤ w 2 * X) (hei_103 : w (a 0) = w (a 1)) (hnA : n746359 w a = w (a 3)) :
    w (is_term_binary_apply D a) ≤ X * (w (a 1) / w (a 3)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : is_term_binary_apply D a = exi_101 D a 3 1 * exi_101 D a 1 0 / (2 * a 3 ^ 4) * (a 1 / a 3) * (a 0 / a 1) ^ 7 := by
    simp only [is_term_binary_apply, lam]; field_simp
  have hw1 : w (a 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr h1
  rw [e, map_mul, map_mul, map_pow, map_div₀ w (a 0), hei_103, div_self hw1, one_pow, mul_one,
    map_div₀ w (a 1) (a 3)]
  apply mul_le_mul' _ le_rfl
  have := nonarchimedean_prod_bound w a ha X h2 hnn 3 1 (exi_101 D a 1 0) (by
    rw [show exi_101 D a 1 0 = -exi_101 D a 0 1 by simp only [exi_101]; ring, Valuation.map_neg]
    exact le_max_left _ _)
  rw [hnA] at this
  simpa only [map_div₀, map_mul, map_pow] using this

theorem second_pair_derivation_bound (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : o153732 D w a * f670928 D w a ≤ w 2 * X) (h23 : w (a 2) = w (a 3)) (hnA : n746359 w a = w (a 1)) :
    w (span_pow_le_derivation_filtration D a) ≤ X * (w (a 3) / w (a 1)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : span_pow_le_derivation_filtration D a = exi_101 D a 3 1 * exi_101 D a 3 2 / (2 * a 1 ^ 4) * (a 3 / a 1) * (a 2 / a 3) ^ 7 := by
    simp only [span_pow_le_derivation_filtration, lam]; field_simp
  have h_le_4175 : w (a 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr h3
  rw [e, map_mul, map_mul, map_pow, map_div₀ w (a 2), h23, div_self h_le_4175, one_pow, mul_one,
    map_div₀ w (a 3) (a 1)]
  apply mul_le_mul' _ le_rfl
  have := nonarchimedean_prod_bound w a ha X h2 hnn 3 1 (exi_101 D a 3 2) (by
    rw [show exi_101 D a 3 2 = -exi_101 D a 2 3 by simp only [exi_101]; ring, Valuation.map_neg]
    exact le_max_right _ _)
  rw [hnA] at this
  simpa only [map_div₀, map_mul, map_pow] using this

theorem corner_height_product_bound (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (hX : X ≠ 0)
    (hme_100 : Com_101 D a) (h2 : (2 : F) ≠ 0) (h_loc_9582 : (8 : F) ≠ 0) (hz : value_group_condition D w δ a X) (hn : SquareCornerBounds w a)
    (hnn : o153732 D w a * f670928 D w a ≤ w 2 * X) :
    w (is_term_binary_apply D a) ≤ X ∧ w (span_pow_le_derivation_filtration D a) ≤ X ∧ (w (a 1) < w (a 3) → w (is_term_binary_apply D a) < X) ∧
      (w (a 3) < w (a 1) → w (span_pow_le_derivation_filtration D a) < X) := by
  have ha := hme_100.ne
  obtain ⟨hei_103, h23⟩ := eventually_eq_of_pow_eq w a ha hme_100.eq hn
  have hE := corner_differential_bound w δ a X hme_100 hz hn h2
  have he := derivation_difference_eq a hme_100 h_loc_9582
  have h_loc_24386 : 0 < X := zero_lt_iff.mpr hX
  have hw1 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 1))
  have h_le_4175 : 0 < w (a 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 3))
  have hnA : n746359 w a = max (w (a 1)) (w (a 3)) := by rw [valuation_max_four_eq, hei_103, h23, max_self, max_self]
  rcases le_total (w (a 1)) (w (a 3)) with h | h
  · have hA := first_pair_derivation_bound w a ha X h2 hnn hei_103 (by rw [hnA, max_eq_right h])
    have hA' : w (is_term_binary_apply D a) ≤ X :=
      hA.trans (mul_le_of_le_one_right zero_le ((div_le_one₀ h_le_4175).mpr h))
    have hB : w (span_pow_le_derivation_filtration D a) ≤ X := by
      rw [show span_pow_le_derivation_filtration D a = generic_fiber_trdeg_formula D a + is_term_binary_apply D a by rw [he]; ring]
      exact (Valuation.map_add w _ _).trans (max_le hE hA')
    refine ⟨hA', hB, fun hl => ?_, fun hl => absurd h (not_le.mpr hl)⟩
    exact lt_of_le_of_lt hA (mul_lt_of_lt_one_right h_loc_24386 ((div_lt_one₀ h_le_4175).mpr hl))
  · have hB := second_pair_derivation_bound w a ha X h2 hnn h23 (by rw [hnA, max_eq_left h])
    have hB' : w (span_pow_le_derivation_filtration D a) ≤ X :=
      hB.trans (mul_le_of_le_one_right zero_le ((div_le_one₀ hw1).mpr h))
    have hA : w (is_term_binary_apply D a) ≤ X := by
      rw [show is_term_binary_apply D a = span_pow_le_derivation_filtration D a - generic_fiber_trdeg_formula D a by rw [he]; ring]
      exact (Valuation.map_sub w _ _).trans (max_le hB' hE)
    refine ⟨hA, hB', fun hl => absurd h (not_le.mpr hl), fun hl => ?_⟩
    exact lt_of_le_of_lt hB (mul_lt_of_lt_one_right h_loc_24386 ((div_lt_one₀ hw1).mpr hl))

theorem height_product_le_twice (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (hme_100 : Com_101 D a)
    (hz : value_group_condition D w δ a X) (hX : X ≤ w 2 * (scaled_from_cols_weight_le w a * f670928 D w a) ^ 2) :
    o153732 D w a * f670928 D w a ≤ w 2 * X := by
  obtain ⟨s, hR, hz2, hN⟩ := hz
  have hem := quad_ratio_eq_block_height w δ a hme_100.ne s hR
  rw [valuation_threshold, if_pos, minor_bound_transform, differential_height_bool_transform] at hN
  · exact hN
  · rw [hz2, hem, differential_height_bool_transform]; exact pow_le_pow_left₀ zero_le hX 2
end

theorem matrix_bounds_of_pow {x : Γ} (hx : x ≠ 0) (n : ℕ) : eta_100 (x ^ n) = n * eta_100 x := by
  induction n with
  | zero => simp [eta_100]; rfl
  | succ n ih => rw [pow_succ, val_131 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem sum_compl_coordinates_pow {x : Γ} (hx : x ≠ 0) (n : ℕ) : sum_109 (x ^ n) = n * sum_109 x := by
  induction n with
  | zero => simp [sum_109]; rfl
  | succ n ih => rw [pow_succ, mul_103 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem log_coord_div {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : eta_100 (x / y) = eta_100 x - eta_100 y := by
  have := val_131 (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at this; linarith

theorem multiplier_one : eta_100 (1 : Γ) = 0 := by simp [eta_100]; rfl

theorem lto_106 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : eta_100 x < eta_100 y) : x < y := by
  rw [rep hx, rep hy, lex_value_lt_iff_1]; exact Or.inl h

theorem fir_103 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x < y) (finite_criterion_of_specialization : sum_109 x = sum_109 y) :
    eta_100 x < eta_100 y := by
  rw [rep hx, rep hy, lex_value_lt_iff_1, finite_criterion_of_specialization] at h
  rcases h with h | ⟨_, h⟩
  · exact h
  · exact absurd h (lt_irrefl _)

theorem order_nonneg_of_log_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) (hl : eta_100 x = eta_100 y)
    (finite_criterion_of_specialization : sum_109 y = 0) : 0 ≤ sum_109 x := by
  by_contra hc
  apply absurd h (not_le.mpr _)
  rw [rep hx, rep hy, lex_value_lt_iff_1, hl, finite_criterion_of_specialization]
  exact Or.inr ⟨rfl, by omega⟩

theorem eqo_102 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : eta_100 x = eta_100 y) (h2 : sum_109 x = sum_109 y) :
    x = y := by
  rw [rep hx, rep hy, h1, h2]

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem directional_lt_of_base_lt_10 (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g h : F} (hgh : S.wei_121 g < S.wei_121 h) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    intro h0; rw [h0, map_zero] at hgh; exact absurd hgh (not_lt.mpr zero_le)
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hh)
  have h_loc_15944 := (Valuation.ne_zero_iff S.wei_121).mpr hg
  have h_loc_13966 := (Valuation.ne_zero_iff S.wei_121).mpr hh
  have l := fir_103 h_loc_15944 h_loc_13966 hgh (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1])
  rw [← S.size d, ← S.size d] at l
  exact lto_106 ((Valuation.ne_zero_iff _).mpr hg) ((Valuation.ne_zero_iff _).mpr hh) l

theorem directional_eq_of_base_eq (S : DirectionalValuationData 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0) (finite_criterion_of_specialization : sum_109 X = 0)
    (h0 : S.wei_121 g = X) (hd : ∀ d, S.w d g ≤ X) : ∀ d, S.w d g = X := by
  have hg : g ≠ 0 := by intro h; rw [h, map_zero] at h0; exact hX h0.symm
  have nd : ∀ d, S.w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hg
  have hl : ∀ d, eta_100 (S.w d g) = eta_100 X := fun d => by rw [S.size d, h0]
  have hnn : ∀ d, 0 ≤ sum_109 (S.w d g) := fun d => order_nonneg_of_log_eq (nd d) hX (hd d) (hl d) finite_criterion_of_specialization
  intro d
  have hle := single_le_finsum d (S.fin g) hnn
  rw [S.sum g] at hle
  exact eqo_102 (nd d) hX (hl d) (by rw [finite_criterion_of_specialization]; exact le_antisymm hle (hnn d))

theorem base_lt_of_directional_lt (S : DirectionalValuationData 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0) (finite_criterion_of_specialization : sum_109 X = 0)
    (h0 : S.wei_121 g ≤ X) (hd : ∀ d, S.w d g ≤ X) (d1 : S.Dir) (h1 : S.w d1 g < X) : S.wei_121 g < X := by
  by_contra hc
  have := directional_eq_of_base_eq S g X hX finite_criterion_of_specialization (le_antisymm h0 (not_lt.mp hc)) hd d1
  exact absurd h1 (by rw [this]; exact lt_irrefl _)
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem local_statistic_lt_min (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (hn : SquareCornerBounds w a) :
    w (loc_100 a) < w 4 * min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ^ 8 := by
  have h_loc_9978 : 0 < n746359 w a ^ 8 := pow_pos (zero_lt_iff.mpr (valuation_factor_ne_zero w a ha)) 8
  have h := hn
  rw [SquareCornerBounds, o097893, scaled_from_cols_weight_le, div_pow, ← mul_div_assoc] at h
  exact (div_lt_div_iff_of_pos_right h_loc_9978).mp h

theorem local_statistic_lt_four_mul_pow (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : SquareCornerBounds w a) :
    w (loc_100 a) < w (4 * a 1 ^ 8) ∧ w (loc_100 a) < w (4 * a 3 ^ 8) := by
  obtain ⟨hei_103, h23⟩ := eventually_eq_of_pow_eq w a ha heq hn
  have h := local_statistic_lt_min w a ha hn
  rw [hei_103, h23, max_self, max_self] at h
  rw [map_mul, map_pow, map_mul, map_pow]
  exact ⟨h.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (min_le_left _ _) 8)),
    h.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (min_le_right _ _) 8))⟩

theorem square_corner_bounds_of_statistic (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (h1 : w (loc_100 a) < w (4 * a 1 ^ 8)) (h3 : w (loc_100 a) < w (4 * a 3 ^ 8)) : SquareCornerBounds w a := by
  have h_loc_9978 : 0 < n746359 w a ^ 8 := pow_pos (zero_lt_iff.mpr (valuation_factor_ne_zero w a ha)) 8
  rw [SquareCornerBounds, o097893, scaled_from_cols_weight_le, div_pow, ← mul_div_assoc, div_lt_div_iff_of_pos_right h_loc_9978]
  rw [map_mul, map_pow] at h1 h3
  rcases min_choice (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h <;> rw [h]
  · exact h1.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (le_max_right _ _) 8))
  · exact h3.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (le_max_right _ _) 8))

theorem square_corner_bounds_transfer (S : DirectionalValuationData 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : SquareCornerBounds S.wei_121 a) : SquareCornerBounds (S.w d) a := by
  obtain ⟨h1, h3⟩ := local_statistic_lt_four_mul_pow S.wei_121 a ha heq hn
  exact square_corner_bounds_of_statistic (S.w d) a ha (directional_lt_of_base_lt_10 S d h1) (directional_lt_of_base_lt_10 S d h3)

theorem square_corner_bounds_of_height_one (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (hme_100 : Com_101 D a)
    (hz : value_group_condition D w δ a X) (aev_102 : scaled_from_cols_weight_le w a = 1) (hX : X < w 2 * f670928 D w a ^ 2) : SquareCornerBounds w a := by
  obtain ⟨s, hR, hz2, -⟩ := hz
  have hem := quad_ratio_eq_block_height w δ a hme_100.ne s hR
  have hpos : p531163 D w (max_101 s a) ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
  rw [p531163, hem, aev_102, local_value_cond_swap w a hme_100.eq, differential_height_bool_transform, one_pow, one_pow, mul_one, one_mul] at hpos
  by_contra hn
  rw [SquareCornerBounds, aev_102, one_pow, mul_one, not_lt] at hn
  rw [max_eq_left hn] at hpos
  have hnb : o097893 w a ≠ 0 := by
    rw [o097893]; apply div_ne_zero
    · rw [Valuation.ne_zero_iff, loc_100]; exact sub_ne_zero.mpr hme_100.off.1
    · exact pow_ne_zero _ (valuation_factor_ne_zero w a hme_100.ne)
  rw [pow_two (o097893 w a), ← mul_assoc, mul_div_cancel_right₀ _ hnb] at hpos
  have h1 : (w 2 * f670928 D w a ^ 2) ^ 2 ≤ X ^ 2 := by
    rw [mul_pow, ← valuation_four_eq_two_sq, ← pow_mul, mul_comm]
    exact (mul_le_mul' le_rfl hn).trans hpos
  exact absurd h1 (not_le.mpr (pow_lt_pow_left₀ hX zero_le two_ne_zero))

theorem base_derivation_order_zero (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) : sum_109 (f670928 D S.wei_121 a) = 0 := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2))
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.wei_121 (a i))
  rw [f670928, hq, n746359, hi, ← map_pow, ← map_div₀]
  exact S.sum_compl_eq_zero_1 _

theorem directional_height_log_zero (S : DirectionalValuationData 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : SquareCornerBounds S.wei_121 a) (aev_102 : scaled_from_cols_weight_le S.wei_121 a = 1) :
    eta_100 (scaled_from_cols_weight_le (S.w d) a) = 0 ∧ scaled_from_cols_weight_le (S.w d) a ≠ 0 := by
  obtain ⟨hei_103, h23⟩ := eventually_eq_of_pow_eq S.wei_121 a ha heq hn
  obtain ⟨h_loc_17818, h_mem_1088⟩ := eventually_eq_of_pow_eq (S.w d) a ha heq (square_corner_bounds_transfer S d a ha heq hn)
  have hN := valuation_factor_ne_zero S.wei_121 a ha
  have h13 : S.wei_121 (a 1) = S.wei_121 (a 3) := by
    rw [scaled_from_cols_weight_le, div_eq_one_iff_eq hN, valuation_max_four_eq, hei_103, h23, max_self, max_self] at aev_102
    exact le_antisymm ((le_max_left _ _).trans (aev_102 ▸ min_le_right _ _))
      ((le_max_right _ _).trans (aev_102 ▸ min_le_left _ _))
  have n1 : S.w d (a 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 1)
  have polynomial_bound_by_sixth_power : S.w d (a 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 3)
  have h_loc_22444 : eta_100 (S.w d (a 1)) = eta_100 (S.w d (a 3)) := by rw [S.size, S.size, h13]
  have h_ne_zero_706 : scaled_from_cols_weight_le (S.w d) a = min (S.w d (a 1)) (S.w d (a 3)) / max (S.w d (a 1)) (S.w d (a 3)) := by
    rw [scaled_from_cols_weight_le, valuation_max_four_eq, h_loc_17818, h_mem_1088, max_self, max_self]
  have stable_subspace_of_commuting_span : eta_100 (min (S.w d (a 1)) (S.w d (a 3))) = eta_100 (S.w d (a 1)) := by
    rcases min_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h]; exact h_loc_22444.symm
  have hmax : eta_100 (max (S.w d (a 1)) (S.w d (a 3))) = eta_100 (S.w d (a 1)) := by
    rcases max_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h]; exact h_loc_22444.symm
  have exi_136 : min (S.w d (a 1)) (S.w d (a 3)) ≠ 0 := by
    rcases min_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h] <;> assumption
  have homogeneous_relation_matrix : max (S.w d (a 1)) (S.w d (a 3)) ≠ 0 := by
    rcases max_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h] <;> assumption
  rw [h_ne_zero_706]
  exact ⟨by rw [log_coord_div exi_136 homogeneous_relation_matrix, stable_subspace_of_commuting_span, hmax, sub_self], div_ne_zero exi_136 homogeneous_relation_matrix⟩

theorem directional_square_corner_comparison (S : DirectionalValuationData 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (X L : Γ) (h_loc_24386 : X ≠ 0) (finite_criterion_of_specialization : sum_109 X = 0)
    (hn : SquareCornerBounds S.wei_121 a) (aev_102 : scaled_from_cols_weight_le S.wei_121 a = 1) (h_lt_325 : derivation_embedding_entry D S.wei_121 a = L)
    (h_loc_13903 : derivation_embedding_entry D (S.w d) a = L) (h_le_3843 : X < S.wei_121 2 * L ^ 2) (h2 : (2 : F) ≠ 0) :
    X ≤ S.w d 2 * (scaled_from_cols_weight_le (S.w d) a * f670928 D (S.w d) a) ^ 2 := by
  obtain ⟨hl, hs0⟩ := directional_height_log_zero S d a ha heq hn aev_102
  have hep : f670928 D (S.w d) a = L * scaled_from_cols_weight_le (S.w d) a := by
    rw [← h_loc_13903, derivation_embedding_entry, div_mul_cancel₀ _ hs0]
  have hL : L ≠ 0 := by
    rintro rfl; rw [zero_pow two_ne_zero, mul_zero] at h_le_3843; exact absurd h_le_3843 (not_lt.mpr zero_le)
  have h_loc_20154 : sum_109 L = 0 := by rw [← h_lt_325, derivation_embedding_entry, aev_102, div_one, base_derivation_order_zero]
  have h_ne_zero_198 : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have h_ne_zero_13 : S.wei_121 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero _ hL
  apply le_of_lt
  rw [hep]
  have hA : scaled_from_cols_weight_le (S.w d) a * (L * scaled_from_cols_weight_le (S.w d) a) ≠ 0 := mul_ne_zero hs0 (mul_ne_zero hL hs0)
  apply lto_106 h_loc_24386 (mul_ne_zero h_ne_zero_198 (pow_ne_zero _ hA))
  have h1 := fir_103 h_loc_24386 (mul_ne_zero h_ne_zero_13 hL2) h_le_3843
    (by rw [finite_criterion_of_specialization, mul_103 h_ne_zero_13 hL2, sum_compl_coordinates_pow hL, h_loc_20154, S.sum_compl_eq_zero_1]; simp)
  rw [val_131 h_ne_zero_13 hL2, matrix_bounds_of_pow hL] at h1
  rw [val_131 h_ne_zero_198 (pow_ne_zero _ hA), matrix_bounds_of_pow hA, val_131 hs0 (mul_ne_zero hL hs0), val_131 hL hs0, hl,
    S.size]
  linarith

theorem valuation_mul_sub_mul_lt_one (w : Valuation F Γ) {x y c e : F} (hx : w x = 1) (he : w e ≤ 1)
    (h1 : w (x - c) < 1) (h2 : w (y - e) < 1) : w (x * y - c * e) < 1 := by
  have : x * y - c * e = x * (y - e) + e * (x - c) := by ring
  rw [this]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, hx, one_mul]; exact h2
  · rw [map_mul]
    calc w e * w (x - c) ≤ 1 * w (x - c) := mul_le_mul' he le_rfl
      _ < 1 := by rw [one_mul]; exact h1

theorem valuation_div_sub_div_lt_one_1 (w : Valuation F Γ) {x y c e : F} (hx : w x = 1) (hy : w y = 1)
    (h1 : w (x - c) < 1) (h2 : w (y - e) < 1) : w (x / y - c / e) < 1 := by
  have he : w e = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := y) (y := e)
      (by rw [Valuation.map_sub_swap, hy]; exact h2), hy]
  have hc : w c = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := x) (y := c)
      (by rw [Valuation.map_sub_swap, hx]; exact h1), hx]
  have hy0 : y ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
  have he0 : e ≠ 0 := by intro h; rw [h, map_zero] at he; exact zero_ne_one he
  have : x / y - c / e = (e * (x - c) - c * (y - e)) / (y * e) := by field_simp; ring
  rw [this, map_div₀, map_mul, hy, he, mul_one, div_one]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
    (max_lt (by rw [map_mul, he, one_mul]; exact h1) (by rw [map_mul, hc, one_mul]; exact h2))

theorem exists_opposite_directions (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (hme_100 : Com_101 D a) (hn : SquareCornerBounds S.wei_121 a)
    (aev_102 : scaled_from_cols_weight_le S.wei_121 a = 1) (h_loc_6271 : TranslatedFrame S a) :
    (∃ d, S.w d (a 1) < S.w d (a 3)) ∧ ∃ d, S.w d (a 3) < S.w d (a 1) := by
  have ha := hme_100.ne
  have heq := hme_100.eq
  obtain ⟨hei_103, h23⟩ := eventually_eq_of_pow_eq S.wei_121 a ha heq hn
  have hN := valuation_factor_ne_zero S.wei_121 a ha
  have h13 : S.wei_121 (a 1) = S.wei_121 (a 3) := by
    rw [scaled_from_cols_weight_le, div_eq_one_iff_eq hN, valuation_max_four_eq, hei_103, h23, max_self, max_self] at aev_102
    exact le_antisymm ((le_max_left _ _).trans (aev_102 ▸ min_le_right _ _))
      ((le_max_right _ _).trans (aev_102 ▸ min_le_left _ _))
  have szp_100 : ∀ k, S.wei_121 (a k) = S.wei_121 (a 1) := by
    intro k; fin_cases k
    · exact hei_103
    · rfl
    · exact h23.trans h13.symm
    · exact h13.symm
  have n1 : S.wei_121 (a 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 1)
  have one : ∀ i j, S.wei_121 (a i / a j) = 1 := by
    intro i j; rw [map_div₀, szp_100 i, szp_100 j, div_self n1]
  have pos : ∀ (d : S.Dir) k, 0 < S.w d (a k) :=
    fun d k => zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (ha k))
  have reg : ∀ i j, (∀ d, S.w d (a i) = S.w d (a j)) →
      ∃ c : K, S.wei_121 (a i / a j - algebraMap K F c) < 1 := by
    intro i j h
    exact S.regular _ fun d => by rw [map_div₀, h d, div_self (pos d j).ne']
  obtain ⟨c0, tendsto_inv_pow_at_top_zero⟩ := reg 0 1 fun d => (eventually_eq_of_pow_eq _ a ha heq (square_corner_bounds_transfer S d a ha heq hn)).1
  obtain ⟨c2, r2⟩ := reg 2 3 fun d => (eventually_eq_of_pow_eq _ a ha heq (square_corner_bounds_transfer S d a ha heq hn)).2
  have key : (∃ c : K, S.wei_121 (a 3 / a 1 - algebraMap K F c) < 1) → False := by
    rintro ⟨curve_point_vanishing_of_fiber_hypotheses, add_le_mul_add_div⟩
    have analytic_tensor_entry : S.wei_121 (algebraMap K F curve_point_vanishing_of_fiber_hypotheses) ≤ 1 := by
      rw [Valuation.map_eq_of_sub_lt S.wei_121 (x := a 3 / a 1) (y := algebraMap K F curve_point_vanishing_of_fiber_hypotheses)
        (by rw [Valuation.map_sub_swap, one]; exact add_le_mul_add_div), one]
    have happ : ∀ k, ∃ c : K, S.wei_121 (a k / a 1 - algebraMap K F c) < 1 := by
      intro k; fin_cases k
      · exact ⟨c0, tendsto_inv_pow_at_top_zero⟩
      · refine ⟨1, ?_⟩
        simp only [Fin.mk_one, Fin.isValue, map_one]
        rw [div_self (ha 1), sub_self, map_zero]; exact zero_lt_one
      · refine ⟨c2 * curve_point_vanishing_of_fiber_hypotheses, ?_⟩
        have : a 2 / a 1 = a 2 / a 3 * (a 3 / a 1) := by field_simp [ha 1, ha 3]
        simp only [Fin.reduceFinMk, Fin.isValue]
        rw [this, map_mul]
        exact valuation_mul_sub_mul_lt_one S.wei_121 (one 2 3) analytic_tensor_entry r2 add_le_mul_add_div
      · exact ⟨curve_point_vanishing_of_fiber_hypotheses, add_le_mul_add_div⟩
    obtain ⟨i, j, -, hj⟩ := h_loc_6271
    obtain ⟨ci, hci⟩ := happ i
    obtain ⟨exists_alg_equiv_of_fixed_values, hcj⟩ := happ j
    apply hj (exists_alg_equiv_of_fixed_values / ci)
    have : a j / a i = a j / a 1 / (a i / a 1) := by field_simp [ha 1, ha i]
    rw [this, map_div₀]
    exact valuation_div_sub_div_lt_one_1 S.wei_121 (one j 1) (one i 1) hcj hci
  constructor
  · by_contra hno
    simp only [not_exists, not_lt] at hno
    apply key
    exact S.regular _ fun d => by rw [map_div₀]; exact (div_le_one₀ (pos d 1)).mpr (hno d)
  · by_contra hno
    simp only [not_exists, not_lt] at hno
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3) fun d => by
      rw [map_div₀]; exact (div_le_one₀ (pos d 3)).mpr (hno d)
    apply key
    refine ⟨1 / c, ?_⟩
    rw [show a 3 / a 1 = 1 / (a 1 / a 3) by field_simp [ha 1, ha 3], map_div₀, map_one]
    exact valuation_div_sub_div_lt_one_1 S.wei_121 (map_one _) (one 1 3) (by rw [sub_self, map_zero]; exact zero_lt_one) hc
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem ratio_lt_one_of_left_lt (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : SquareCornerBounds w a) (h : w (a 1) < w (a 3)) :
    e721402 w a < 1 := by
  obtain ⟨hei_103, h23⟩ := eventually_eq_of_pow_eq w a ha heq hn
  have h3 : 0 < w (a 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 3))
  rw [e721402, valuation_max_four_eq, hei_103, h23, max_self, max_self, max_eq_right h.le, div_lt_one₀ h3]
  exact h

theorem ratio_lt_one_of_right_lt (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : SquareCornerBounds w a) (h : w (a 3) < w (a 1)) :
    e721402 w (exi_116 a) < 1 := by
  obtain ⟨hei_103, h23⟩ := eventually_eq_of_pow_eq w a ha heq hn
  have h1 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 1))
  rw [pair_ratio_swap_blocks, valuation_max_four_eq, hei_103, h23, max_self, max_self, max_eq_left h.le, div_lt_one₀ h1]
  exact h
end
end primitive_derivation_of_smooth_presentation

theorem primitive_derivation_of_smooth_presentation : FermionicVacuumRelations sub_100 := by
  unfold FermionicVacuumRelations sub_100 box_parametrization_principle
  intro _ _ _ K F _ _ _ _ _ D S a z X _ hme_100 L exists_chain_preimage hst
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have h_loc_9582 : (8 : F) ≠ 0 := by norm_num
  obtain ⟨h_loc_24386, finite_criterion_of_specialization, hF0, h_diff_80⟩ := exists_chain_preimage
  obtain ⟨h_lt_325, h_loc_13903, -⟩ := hst
  have ha := hme_100.ne
  have heq := hme_100.eq
  refine ⟨fun hn => ?_, fun h_le_3843 aev_102 => ?_⟩
  · have hnd := fun d => primitive_derivation_of_smooth_presentation.square_corner_bounds_transfer S d a ha heq hn
    have analytic_polynomial_condition_of_special_linear := primitive_derivation_of_smooth_presentation.corner_differential_bound S.wei_121 S.δ0 a X hme_100 hF0.1 hn h2
    by_cases hlt : S.wei_121 (generic_fiber_trdeg_formula D a) < X
    · exact Or.inl hlt
    · exact Or.inr (primitive_derivation_of_smooth_presentation.directional_eq_of_base_eq S _ X h_loc_24386 finite_criterion_of_specialization (le_antisymm analytic_polynomial_condition_of_special_linear (not_lt.mp hlt))
        fun d => primitive_derivation_of_smooth_presentation.corner_differential_bound (S.w d) (S.δ d) a X hme_100 (h_diff_80 d).1 (hnd d) h2)
  · have h_lt_475 : derivation_embedding_entry D S.wei_121 a = f670928 D S.wei_121 a := by rw [derivation_embedding_entry, aev_102, div_one]
    have hn : SquareCornerBounds S.wei_121 a := primitive_derivation_of_smooth_presentation.square_corner_bounds_of_height_one                    S.wei_121 S.δ0 a X hme_100 hF0.1 aev_102
      (by rw [← h_lt_475, h_lt_325]; exact h_le_3843)
    refine ⟨hn, fun h_loc_6271 => ?_⟩
    obtain ⟨⟨d1, exists_normalized_moment_derivative⟩, ⟨d2, has_deriv_at_linear_mul_difference⟩⟩ := primitive_derivation_of_smooth_presentation.exists_opposite_directions            S a hme_100 hn aev_102 h_loc_6271
    have hnd := fun d => primitive_derivation_of_smooth_presentation.square_corner_bounds_transfer S d a                          ha heq hn
    have exi_122 := primitive_derivation_of_smooth_presentation.corner_height_product_bound S.wei_121 S.δ0 a X                  h_loc_24386 hme_100 h2 h_loc_9582 hF0.1 hn
      (primitive_derivation_of_smooth_presentation.height_product_le_twice S.wei_121 S.δ0 a X hme_100 hF0.1
        (by rw [aev_102, one_mul, ← h_lt_475, h_lt_325]; exact h_le_3843.le))
    have norm_sq_mul_pow_le_sum_of_squares := fun d => primitive_derivation_of_smooth_presentation.corner_height_product_bound (S.w                       d) (S.δ d) a X h_loc_24386 hme_100 h2 h_loc_9582 (h_diff_80 d).1
      (hnd d) (primitive_derivation_of_smooth_presentation.height_product_le_twice (S.w d) (S.δ d) a                        X hme_100 (h_diff_80 d).1
        (primitive_derivation_of_smooth_presentation.directional_square_corner_comparison S d a ha heq X L h_loc_24386                       finite_criterion_of_specialization hn aev_102 h_lt_325 (h_loc_13903 d) h_le_3843 h2))
    have hA := primitive_derivation_of_smooth_presentation.base_lt_of_directional_lt S (primitive_derivation_of_smooth_presentation.is_term_binary_apply                       D a) X h_loc_24386 finite_criterion_of_specialization exi_122.1 (fun d => (norm_sq_mul_pow_le_sum_of_squares d).1) d1
      ((norm_sq_mul_pow_le_sum_of_squares d1).2.2.1 exists_normalized_moment_derivative)
    have hB := primitive_derivation_of_smooth_presentation.base_lt_of_directional_lt S (primitive_derivation_of_smooth_presentation.span_pow_le_derivation_filtration                       D a) X h_loc_24386 finite_criterion_of_specialization exi_122.2.1 (fun d => (norm_sq_mul_pow_le_sum_of_squares d).2.1) d2
      ((norm_sq_mul_pow_le_sum_of_squares d2).2.2.2 has_deriv_at_linear_mul_difference)
    refine ⟨?_, ⟨d1, primitive_derivation_of_smooth_presentation.ratio_lt_one_of_left_lt _ a ha heq (hnd                    d1) exists_normalized_moment_derivative⟩,
      ⟨d2, primitive_derivation_of_smooth_presentation.ratio_lt_one_of_right_lt _ a ha heq (hnd                              d2) has_deriv_at_linear_mul_difference⟩⟩
    rw [primitive_derivation_of_smooth_presentation.derivation_difference_eq a hme_100 h_loc_9582]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt              hB hA)

end w_arith.ExtValProp
