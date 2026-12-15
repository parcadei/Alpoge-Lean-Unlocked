import P.ModelLiftingPrinciples_M89658

open NumberField

namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

private theorem log_discriminant_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ log_discriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem period_series_relation {n Q V a b : ℕ} (hn : 0 < n) (h_le_2579 : n ≤ Q) (hQ : 100 ≤ Q) (hV : 1 ≤ V)
    (ha : 1 ≤ a) : 100 * n ^ 2 * (6 * n * a + 1) * b ≤ Q ^ 100 * V * (a * b) := by
  have h1 : n ^ 2 ≤ n ^ 3 * a := by
    calc n ^ 2 = n ^ 2 * 1 * 1 := by ring
      _ ≤ n ^ 2 * n * a := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) ha
      _ = n ^ 3 * a := by ring
  have h2 : 700 * n ^ 3 ≤ Q ^ 100 * V := by
    calc 700 * n ^ 3 ≤ Q ^ 2 * Q ^ 3 := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left h_le_2579 3)
      _ = Q ^ 5 := by ring
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  calc 100 * n ^ 2 * (6 * n * a + 1) * b ≤ 700 * n ^ 3 * a * b := by
        apply Nat.mul_le_mul_right
        nlinarith
    _ ≤ Q ^ 100 * V * a * b := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_right _ h2
    _ = Q ^ 100 * V * (a * b) := by ring

theorem number_field_finite_bound : base_condition_31 := by
  intro polynomial_product_bound_holds h_arg_7048 h_exists_155 hInt A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨-, -, -, ⟨h_arg_3286, h_loc_5218, -⟩, -⟩ := polynomial_product_bound_holds h
  obtain ⟨⟨hQ, hn, h_le_2579, hV, htU⟩, ⟨-, hpU, -⟩, h_loc_18314, -, ⟨hH, hds, h_le_4646, hJX⟩, ⟨-, htJ, -⟩⟩ := h.par
  have hc := h_loc_18314 G.r G.r_le
  have h_loc_20465 : 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n ≤ U :=
    (period_series_relation hn h_le_2579 hQ (by omega) (Nat.one_le_pow _ _ (Nat.succ_pos p))).trans hc
  have hc₀ : 6 * n * (p + 1) ^ n ≤ U := by
    refine le_trans ?_ h_loc_20465
    calc 6 * n * (p + 1) ^ n ≤ 6 * n * (p + 1) ^ n + 1 := Nat.le_succ _
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n :=
        Nat.le_mul_of_pos_right _ (by positivity)
  have dedekind_valuation : (1 : ℝ) ≤ U := by
    have : 1 ≤ Q ^ 100 * V := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this.trans h_arg_3286
  have h_loc_270 : (100 : ℝ) ≤ U := by
    have : 100 ≤ Q ^ 100 * V :=
      calc 100 ≤ Q := hQ
        _ ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) _
        _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
    exact_mod_cast this.trans h_arg_3286
  have h_loc_15528 : (U : ℝ) ^ 4 ≤ t := (pow_le_pow_right₀ dedekind_valuation (by norm_num)).trans htU
  have hUt : (U : ℝ) ≤ t := (le_self_pow₀ dedekind_valuation (by norm_num)).trans h_loc_15528
  have ht : (100 : ℝ) ≤ t := h_loc_270.trans hUt
  have hK : 4 ≤ E.PrimeResidueEstimates.residue_index n * 530 := by
    unfold E.PrimeResidueEstimates.residue_index
    omega
  have h_le_2660 : t ^ 4 ≤ J := (pow_le_pow_right₀ (by linarith) hK).trans htJ
  have h_ne_zero_823 : 0 ≤ number_field_prime_constant A.F := (log_discriminant_nonneg A.F).trans h_le_4646
  have adj_101 : 0 ≤ number_field_constant_1 A.F n := by unfold number_field_constant_1; positivity
  have h_loc_3705 : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have h_le_1175 : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have h_loc_16021 : 0 ≤ J := (by positivity : (0 : ℝ) ≤ t ^ 4).trans h_le_2660
  have h_le_6352 : 0 ≤ (V : ℝ) * J := by positivity
  refine ⟨⟨hH, adj_101, ?_, hds⟩, ⟨?_, h_loc_20465⟩, h_exists_155 h _ ?_, fun i hi => ?_⟩
  ·
    have h_loc_18914 : (n : ℝ) ^ 5 ≤ (Q : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h_le_2579) 5
    have h_loc_13823 : 2 * (Q : ℝ) ^ 5 ≤ (Q : ℝ) ^ 100 := by
      have h1 : (Q : ℝ) ^ 5 * 2 ≤ (Q : ℝ) ^ 5 * (Q : ℝ) ^ 95 := by
        gcongr
        calc (2 : ℝ) ≤ 100 := by norm_num
          _ ≤ (Q : ℝ) := by exact_mod_cast hQ
          _ ≤ (Q : ℝ) ^ 95 := le_self_pow₀ h_loc_3705 (by norm_num)
      calc 2 * (Q : ℝ) ^ 5 = (Q : ℝ) ^ 5 * 2 := by ring
        _ ≤ (Q : ℝ) ^ 5 * (Q : ℝ) ^ 95 := h1
        _ = (Q : ℝ) ^ 100 := by ring
    have h_loc_6810 : (1 : ℝ) ≤ (Q : ℝ) ^ 5 := one_le_pow₀ h_loc_3705
    have hX : 0 ≤ matrix_height_constant A.F + number_field_prime_constant A.F + number_field_constant_1 A.F n := by positivity
    have h1 : (n : ℝ) ^ 5 * matrix_height_constant A.F + number_field_prime_constant A.F + 2 * number_field_constant_1 A.F n ≤
        2 * (Q : ℝ) ^ 5 * (matrix_height_constant A.F + number_field_prime_constant A.F + number_field_constant_1 A.F n) := by
      nlinarith [mul_le_mul_of_nonneg_right h_loc_18914 hds]
    have h2 : 2 * (Q : ℝ) ^ 5 * (matrix_height_constant A.F + number_field_prime_constant A.F + number_field_constant_1 A.F n) ≤ J :=
      (mul_le_mul_of_nonneg_right h_loc_13823 hX).trans hJX
    change 4 * ((n : ℝ) ^ 5 * matrix_height_constant A.F + number_field_prime_constant A.F + 2 * number_field_constant_1 A.F n) ≤ (V : ℝ) * J
    nlinarith
  ·
    change 2 * 2 ^ G.r + 2 ≤ 2 ^ (U + 2)
    have h1 : 2 ^ (G.r + 1) ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) h_loc_5218
    have h2 : 1 ≤ 2 ^ U := Nat.one_le_two_pow
    rw [pow_succ] at h1
    rw [pow_add]
    omega
  ·
    unfold prime_scale_grid
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  ·
    have hℓ := G.weight
    have hir : (i : ℝ) ≤ G.r := by exact_mod_cast hi
    have h_le_4630 : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast h_loc_5218
    have hp : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hpU
    have mul_vec_mem_kernel : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have h_loc_1200 : G.ℓ * i ≤ G.ℓ * G.r := mul_le_mul_of_nonneg_left hir hℓ.1
    have height_pair_one : 0 ≤ t ^ 2 := by positivity
    have hti : t ^ 2 * i ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left (by linarith) height_pair_one
    have exists_ad_nilpotent_eigenvector_of_row_pairings : (2 : ℝ) ^ p * (10 * t ^ 2) ≤ 80 * t ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right (hp.trans (by linarith : 8 * (U : ℝ) ^ 4 ≤ 8 * t)) height_pair_one]
    have height_affine_pair_le : 100 * t ^ 3 ≤ t ^ 4 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 3]
    have h_mem_788 : 8 * J ≤ (V : ℝ) * J := mul_le_mul_of_nonneg_right h_le_1175 h_loc_16021
    have height_bound_prod : 0 ≤ (G.ℓ + 4 * t ^ 2) * i :=
      mul_nonneg (by linarith [hℓ.1]) mul_vec_mem_kernel
    refine hInt (arithmetic_scale S V U J t) (h_arg_7048 h) p _ ?_ hc₀ ?_ ?_ fun z' hz' => h_exists_155 h z' ?_
    · change 2 ≤ 2 ^ (U + 2)
      have : 1 ≤ 2 ^ U := Nat.one_le_two_pow
      rw [pow_add]
      omega
    · change (2 : ℝ) ^ p * (10 * t ^ 2) ≤ (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i
      nlinarith
    · change (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i ≤ 2 * ((V : ℝ) * J)
      linarith
    · unfold prime_scale_grid
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), hz'⟩))

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
