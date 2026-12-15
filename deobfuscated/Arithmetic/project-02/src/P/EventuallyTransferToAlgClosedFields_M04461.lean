import P.CoefficientBoundOfAlgebraicIndependenc_M22060

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.FiniteScaleParameters

open Module

namespace eventually_transfer_to_alg_closed_fields

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]
  (Z : RankLevelSizeBounds K W N)

lemma bilinear_rat_smul_left (r : ℚ) (D D' : N) : Z.B (r • D) D' = (r : ℝ) * Z.B D D' := by
  simp [Rat.smul_def]

lemma bilinear_smul_right (r : ℚ) (D D' : N) : Z.B D (r • D') = (r : ℝ) * Z.B D D' := by
  simp [Rat.smul_def]

lemma centered_pairing_identity (int_109 : Z.EquivariantRadialContraction) (Q l : Submodule K W) (hQ : finrank K Q = 2) (hl : l ≤ Q)
    (level_ne_one : finrank K l = 1) :
    2 * Z.B (Z.c l - (1 / 2 : ℚ) • Z.c Q) (Z.c l - (1 / 2 : ℚ) • Z.c Q) =
      Z.ch Q - Z.B (Z.c Q) (Z.c Q) / 2 := by
  have h1 := int_109.step ⊥ l bot_le (by simp [exi_111, level_ne_one])
  have h2 := int_109.step l Q hl (by simp [exi_111, level_ne_one, hQ]; norm_num)
  rw [int_109.bot.1, int_109.bot.2, sub_zero, sub_zero] at h1
  have hs := int_109.symm (Z.c l) (Z.c Q)
  simp only [map_sub, LinearMap.sub_apply, bilinear_rat_smul_left, bilinear_smul_right] at h2 ⊢
  push_cast
  linarith

lemma trace_dual_embedding_orthogonality (Q : Submodule K W) (m : ℕ) (hm : 0 < m) (l : Fin m → Submodule K W) :
    (m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q =
      ∑ i, (m : ℚ)⁻¹ • (Z.c (l i) - (1 / 2 : ℚ) • Z.c Q) := by
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast hm.ne')]
  simp

end eventually_transfer_to_alg_closed_fields

theorem eventually_transfer_to_alg_closed_fields : subobject_modular_independence_condition := by
  intro hI K W N _ _ _ _ _ Z int_109 Q a hQ
  obtain ⟨_, _, _, hsum⟩ := hI K W N Z int_109
  have hh : 0 < Z.B Z.H Z.H := int_109.cont_diff_and_polynomial_of_linear_generators.1
  set h := Z.B Z.H Z.H with h_arg_10915
  set T := Z.B Z.H (Z.c ⊤) - Z.B Z.H (Z.c Q) / 2 with hT
  set y := (Z.ch Q - Z.B (Z.c Q) (Z.c Q) / 2) / 2 with hy
  set s := Real.sqrt |h * y| with hs
  set R := 2 * |a| + 2 * max T 0 + s with hR
  clear_value R s y T h
  refine ⟨R ^ 2 / h + |T| + |a| + 1, by positivity, ?_⟩
  intro X hX h_cont_93 m hm l hl E hE h_loc_11811
  set Y : Fin m → N := fun i => Z.c (l i) - (1 / 2 : ℚ) • Z.c Q with h_loc_21456
  clear_value Y
  have h_loc_7458 : ∀ i, Z.B (Y i) (Y i) = y := fun i => by
    have := eventually_transfer_to_alg_closed_fields.centered_pairing_identity Z int_109 Q (l i) hQ (hl i).1 (hl i).2
    simp only [h_loc_21456, hy]; linarith
  have h_loc_2757 : ∀ i, Z.B Z.H (Y i) ≤ T := fun i => by
    have := int_109.pos (l i)
    simp only [h_loc_21456, hT, map_sub, eventually_transfer_to_alg_closed_fields.bilinear_smul_right]; push_cast; linarith
  set D : Fin (m + 1) → N := Fin.cons X (fun i => (m : ℚ)⁻¹ • Y i) with hD
  clear_value D
  have h_le_1681 : E = ∑ j, D j := by
    rw [Fin.sum_univ_succ, hE, add_comm _ X, eventually_transfer_to_alg_closed_fields.trace_dual_embedding_orthogonality Z Q m hm l]
    simp [hD, h_loc_21456]
  obtain ⟨t, h_arg_10601⟩ : ∃ t : ℝ, t = (((m : ℚ)⁻¹ : ℚ) : ℝ) := ⟨_, rfl⟩
  have exc_101 : 0 ≤ t := by rw [h_arg_10601]; positivity
  have htm : t * m = 1 := by
    rw [h_arg_10601]; push_cast; exact inv_mul_cancel₀ (by exact_mod_cast hm.ne')
  set S := ∑ i, Z.B Z.H (Y i) with h_loc_17124
  clear_value S
  have h_loc_20581 : Z.B Z.H E = Z.B Z.H X + t * S := by
    rw [h_le_1681, map_sum, Fin.sum_univ_succ]
    simp only [hD, Fin.cons_zero, Fin.cons_succ, eventually_transfer_to_alg_closed_fields.bilinear_smul_right, h_loc_17124, Finset.mul_sum, h_arg_10601]
  have h_le_1035 : 0 ≤ Z.B Z.H E := (int_109.valued_matrix_criterion_1 E h_loc_11811).2
  have h_loc_2332 : |Z.B Z.H X| ≤ |a| := h_cont_93.trans (le_abs_self a)
  have hST : S ≤ m * T := by
    calc S ≤ ∑ _i : Fin m, T := h_loc_17124 ▸ Finset.sum_le_sum fun i _ => h_loc_2757 i
      _ = m * T := by simp
  set b : Fin (m + 1) → ℝ := Fin.cons |a| (fun i => t * (|Z.B Z.H (Y i)| + s)) with hb
  clear_value b
  have det_eq_weight_two_minor : s ^ 2 = |h * y| := hs ▸ Real.sq_sqrt (abs_nonneg _)
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have h_loc_15673 : ∀ j, 0 ≤ b j ∧ q Z (D j) ≤ b j ^ 2 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [hb, hD, Fin.cons_zero, q]
      refine ⟨abs_nonneg _, ?_⟩
      have : Z.B Z.H X ^ 2 ≤ |a| ^ 2 := by
        rw [← sq_abs (Z.B Z.H X)]; exact pow_le_pow_left₀ (abs_nonneg _) h_loc_2332 2
      nlinarith
    · simp only [hb, hD, Fin.cons_succ, q, eventually_transfer_to_alg_closed_fields.bilinear_rat_smul_left, eventually_transfer_to_alg_closed_fields.bilinear_smul_right, h_loc_7458]
      rw [← h_arg_10601]
      refine ⟨by positivity, ?_⟩
      have h1 := neg_abs_le (h * y)
      have h2 : Z.B Z.H (Y i) ^ 2 = |Z.B Z.H (Y i)| ^ 2 := (sq_abs _).symm
      have h3 : 0 ≤ |Z.B Z.H (Y i)| * s := mul_nonneg (abs_nonneg _) hs0
      have h4 : t ^ 2 * (Z.B Z.H (Y i) ^ 2 - h * y) ≤ t ^ 2 * (|Z.B Z.H (Y i)| + s) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg t)
      nlinarith
  have hq := hsum (m + 1) D b h_loc_15673
  rw [← h_le_1681] at hq
  have h_loc_3525 : ∑ j, b j = |a| + t * (∑ i, |Z.B Z.H (Y i)|) + t * m * s := by
    rw [Fin.sum_univ_succ]
    simp [hb, ← Finset.mul_sum, Finset.sum_add_distrib]
    ring
  have habs : ∑ i, |Z.B Z.H (Y i)| ≤ 2 * max T 0 * m - S := by
    calc ∑ i, |Z.B Z.H (Y i)| ≤ ∑ i, (2 * max T 0 - Z.B Z.H (Y i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := h_loc_2757 i
          rcases abs_cases (Z.B Z.H (Y i)) with ⟨h5, abv_100⟩ | ⟨h5, abv_100⟩
          · rw [h5]; have := le_max_left T 0; linarith
          · rw [h5]; have := le_max_right T 0; linarith
      _ = 2 * max T 0 * m - S := by
          rw [Finset.sum_sub_distrib, h_loc_17124]; simp; ring
  have htS : -|a| ≤ t * S := by
    have := neg_abs_le (Z.B Z.H X)
    have := le_abs_self (Z.B Z.H X)
    linarith
  have analytic_polynomial_condition_of_special_linear : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ => (h_loc_15673 j).1
  have h_mem_1178 : ∑ j, b j ≤ R := by
    rw [h_loc_3525, htm, one_mul, hR]
    have := mul_le_mul_of_nonneg_left habs exc_101
    have h7 : t * (2 * max T 0 * m - S) = 2 * max T 0 * (t * m) - t * S := by ring
    rw [htm] at h7
    linarith
  have h_loc_22238 : q Z E ≤ R ^ 2 := hq.trans (pow_le_pow_left₀ analytic_polynomial_condition_of_special_linear h_mem_1178 2)
  have h_loc_108 : -(R ^ 2 / h) ≤ Z.B E E := by
    have key : -R ^ 2 ≤ h * Z.B E E := by
      simp only [q] at h_loc_22238
      nlinarith [sq_nonneg (Z.B Z.H E)]
    rw [← neg_div, div_le_iff₀ hh]
    linarith
  have h_le_389 : 0 ≤ R ^ 2 / h := div_nonneg (sq_nonneg R) hh.le
  have h_le_4924 : 0 ≤ |T| + |a| + 1 := by positivity
  refine ⟨by linarith only [h_loc_108, h_le_4924], ?_⟩
  have h_le_5934 : t * S ≤ T := by
    have := mul_le_mul_of_nonneg_left hST exc_101
    have h_loc_9582 : t * (m * T) = (t * m) * T := by ring
    rw [h_loc_9582, htm, one_mul] at this; exact this
  rw [h_loc_20581]
  linarith only [le_abs_self T, h_loc_2332, le_abs_self (Z.B Z.H X), h_le_5934, h_le_389]

end w_arith.ValuedFieldExtensions_5.FiniteScaleParameters
