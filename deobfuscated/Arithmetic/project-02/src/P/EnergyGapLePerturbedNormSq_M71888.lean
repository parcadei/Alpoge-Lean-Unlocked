import P.CoefficientBoundOfAlgebraicIndependenc_M22060

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.FiniteScaleParameters

open Module

namespace energy_gap_le_perturbed_norm_sq

variable {N : Type} [AddCommGroup N] [Module ℚ N]

theorem bilinear_rat_smul_left (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (q : ℚ) (u v : N) : B (q • u) v = (q : ℝ) * B u v := by
  rw [map_smul, LinearMap.smul_apply, Rat.smul_def]

theorem bilinear_smul_right (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (q : ℚ) (u v : N) : B u (q • v) = (q : ℝ) * B u v := by
  rw [map_smul, Rat.smul_def]

theorem determinant_complexity_bound (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (hs : ∀ u v, B u v = B v u) (P c D : N) :
    B ((1 / 2 : ℚ) • P + c - (1 / 2 : ℚ) • D) ((1 / 2 : ℚ) • P + c - (1 / 2 : ℚ) • D) =
      B P P / 4 + B P c - B P D / 2 + B c c - B c D + B D D / 4 := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, bilinear_rat_smul_left, bilinear_smul_right]
  rw [hs c P, hs D P, hs D c]
  push_cast
  ring

end energy_gap_le_perturbed_norm_sq

theorem energy_gap_le_perturbed_norm_sq : galois_plane_data_of_integral_zero_bounds := by
  intro hI hS K W N _ _ _ _ _ Z int_109 Q hQ hD h_loc_9541
  obtain ⟨he, hidx, hcone, -⟩ := hI K W N Z int_109
  obtain ⟨C, hC, hSp⟩ := hS K W N Z int_109 Q (Z.B Z.H (Z.c Q)) hQ
  have hh : 0 < Z.B Z.H Z.H := int_109.cont_diff_and_polynomial_of_linear_generators.1
  by_contra h_arg_6380
  have hcon := not_le.mp h_arg_6380
  have hix : ∀ P, Z.B Z.H Z.H * Z.B P P ≤ Z.B Z.H P ^ 2 := fun P => by
    simpa using hidx 0 le_rfl P
  have h_lt_882 : 0 < Z.B Z.H (Z.c Q) := by
    rcases h_loc_9541.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have := hix (Z.c Q)
      rw [← h1] at this
      linarith only [this, mul_pos hh hD]
  have hadm : ∀ P, Z.EffectiveForm_1 (Z.c Q - P) →
      Z.B Z.H P ≤ Z.B Z.H (Z.c Q) := fun P hP => by
    have := (int_109.valued_matrix_criterion_1 _ hP).2
    simp only [map_sub] at this
    linarith
  obtain ⟨S, hSd⟩ : ∃ S : Set ℝ,
      S = {r | ∃ P, Z.EffectiveForm_1 (Z.c Q - P) ∧ 0 ≤ Z.B Z.H P ∧ r = Z.B P P} := ⟨_, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨Z.B Z.H (Z.c Q) ^ 2 / Z.B Z.H Z.H, ?_⟩
    rintro r hr
    rw [hSd] at hr
    obtain ⟨P, hP, h_le_6846, rfl⟩ := hr
    have h1 := hadm P hP
    have h2 := hix P
    rw [le_div_iff₀ hh]
    linarith only [h2, mul_le_mul h1 h1 h_le_6846 h_lt_882.le]
  have h_loc_8071 : Z.EffectiveForm_1 (Z.c Q - Z.c Q) := by simpa using int_109.zero
  have h_mem_2477 : Z.B (Z.c Q) (Z.c Q) ∈ S := by rw [hSd]; exact ⟨Z.c Q, h_loc_8071, h_loc_9541, rfl⟩
  have eva_108 : S.Nonempty := ⟨_, h_mem_2477⟩
  have h_loc_11313 : 0 < Z.B Z.H Z.H * Z.B (Z.c Q) (Z.c Q) / Z.B Z.H (Z.c Q) :=
    div_pos (mul_pos hh hD) h_lt_882
  have hg : 0 < 3 * Z.ch Q - Z.B (Z.c Q) (Z.c Q) := by linarith
  have integral_finset : 0 < 3 * (C + 1) := by linarith
  obtain ⟨x, hx0, hxr⟩ := exists_rat_btwn (lt_min (lt_min (div_pos hg integral_finset)
    (div_pos (by linarith : 0 < 2 * Z.B (Z.c Q) (Z.c Q)) integral_finset)) (div_pos h_loc_11313 hC))
  have hx1 : (x : ℝ) * (3 * (C + 1)) ≤ 3 * Z.ch Q - Z.B (Z.c Q) (Z.c Q) :=
    (le_div_iff₀ integral_finset).mp (hxr.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hx2 : (x : ℝ) * (3 * (C + 1)) ≤ 2 * Z.B (Z.c Q) (Z.c Q) :=
    (le_div_iff₀ integral_finset).mp (hxr.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hx3 : (x : ℝ) * C ≤ Z.B Z.H Z.H * Z.B (Z.c Q) (Z.c Q) / Z.B Z.H (Z.c Q) :=
    (le_div_iff₀ hC).mp (hxr.le.trans (min_le_right _ _))
  have h_loc_24277 : (0 : ℚ) < x := by exact_mod_cast hx0
  obtain ⟨P, hP, h_le_6846, h_loc_22298, h_arg_2884⟩ : ∃ P, Z.EffectiveForm_1 (Z.c Q - P) ∧ 0 ≤ Z.B Z.H P ∧
      Z.B (Z.c Q) (Z.c Q) ≤ Z.B P P ∧ sSup S - (x : ℝ) ^ 2 < Z.B P P := by
    have h_lt_1069 : 0 < (x : ℝ) ^ 2 := pow_pos hx0 2
    obtain ⟨r, hr, hlt⟩ :=
      exists_lt_of_lt_csSup eva_108 (show sSup S - (x : ℝ) ^ 2 < sSup S by linarith)
    rw [hSd] at hr
    obtain ⟨P0, h0, h1, rfl⟩ := hr
    by_cases hc : Z.B (Z.c Q) (Z.c Q) ≤ Z.B P0 P0
    · exact ⟨P0, h0, h1, hc, hlt⟩
    · exact ⟨Z.c Q, h_loc_8071, h_loc_9541, le_rfl, by linarith⟩
  have h_lt_500 : 0 < Z.B P P := lt_of_lt_of_le hD h_loc_22298
  have h_loc_16540 := hadm P hP
  have h_mem_8 := hix P
  have hLP : Z.B Z.H Z.H * Z.B (Z.c Q) (Z.c Q) / Z.B Z.H (Z.c Q) ≤ Z.B Z.H P := by
    rw [div_le_iff₀ h_lt_882]
    linarith only [h_mem_8, mul_le_mul_of_nonneg_left h_loc_16540 h_le_6846, mul_le_mul_of_nonneg_left h_loc_22298 hh.le]
  have hfP : 0 < Z.B Z.f P := hcone Z.H P hh he h_lt_500 h_le_6846
  obtain ⟨X, h_mem_1673⟩ : ∃ X : N, X = (1 / 6 : ℚ) • P := ⟨_, rfl⟩
  have hfX : 0 < Z.B Z.f X := by
    rw [h_mem_1673]; simp only [map_smul, Rat.smul_def]; push_cast; linarith
  have h_loc_12064 : Z.B X X = Z.B P P / 36 := by
    rw [h_mem_1673]; simp only [map_smul, LinearMap.smul_apply, Rat.smul_def]; push_cast; ring
  have h_cont_93 : Z.B Z.H X = Z.B Z.H P / 6 := by
    rw [h_mem_1673]; simp only [map_smul, Rat.smul_def]; push_cast; ring
  have h_loc_19477 : Z.B P X = Z.B P P / 6 := by
    rw [h_mem_1673]; simp only [map_smul, Rat.smul_def]; push_cast; ring
  have h_exists_91 : Z.B (Z.c Q) (Z.c Q) - 2 * Z.ch Q < 12 * Z.B X X := by rw [h_loc_12064]; linarith
  obtain ⟨m, hm, l, hl, hE⟩ := int_109.two Q X hQ hfX h_exists_91
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨X', h_le_7374, h_arg_11173, h_arg_8594, h_arg_4962⟩ : ∃ X' : N, Z.B X' X' = Z.B P P / 36 ∧
      |Z.B Z.H X'| ≤ Z.B Z.H (Z.c Q) ∧ Z.B P X' ≤ Z.B P P / 6 ∧
      Z.EffectiveForm_1 ((m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q + X') := by
    rcases hE with hE | hE
    · refine ⟨X, h_loc_12064, ?_, h_loc_19477.le, ?_⟩
      · rw [h_cont_93, abs_le]; constructor <;> linarith
      · have := int_109.smul (m : ℚ)⁻¹ _ (by positivity) hE
        convert this using 1
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hm0, one_smul]
        abel
    · refine ⟨-X, ?_, ?_, ?_, ?_⟩
      · simp only [map_neg, LinearMap.neg_apply, neg_neg]; exact h_loc_12064
      · rw [map_neg, h_cont_93, abs_neg, abs_le]; constructor <;> linarith
      · rw [map_neg, h_loc_19477]; linarith
      · have := int_109.smul (m : ℚ)⁻¹ _ (by positivity) hE
        convert this using 1
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hm0, one_smul]
        abel
  obtain ⟨E, h_le_3797⟩ : ∃ E : N, E = (m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q + X' :=
    ⟨_, rfl⟩
  rw [← h_le_3797] at h_arg_4962
  obtain ⟨h_loc_108, h_loc_20581⟩ := hSp X' (by rw [h_le_7374]; positivity) h_arg_11173 m hm l hl E h_le_3797 h_arg_4962
  have h_ne_zero_828 : Z.B P E = ((m : ℝ))⁻¹ * ∑ i, Z.B P (Z.c (l i)) - Z.B P (Z.c Q) / 2 + Z.B P X' := by
    rw [h_le_3797]; simp only [map_add, map_sub, map_smul, map_sum, Rat.smul_def]; push_cast; ring
  have h_loc_13090 : Z.B (P - (x : ℚ) • E) (P - (x : ℚ) • E) ≤ sSup S := by
    apply le_csSup hbdd
    rw [hSd]
    refine ⟨P - x • E, ?_, ?_, rfl⟩
    · have : Z.c Q - (P - x • E) = (Z.c Q - P) + x • E := by abel
      rw [this]; exact int_109.add _ _ hP (int_109.smul _ _ h_loc_24277.le h_arg_4962)
    · simp only [map_sub, map_smul, Rat.smul_def]
      linarith only [mul_le_mul_of_nonneg_left h_loc_20581 hx0.le, hx3, hLP]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Z.B (P - (x : ℚ) • E) (P - (x : ℚ) • E) =
      Z.B P P - 2 * x * Z.B P E + x ^ 2 * Z.B E E := by
    have := int_109.symm E P
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def]
    rw [this]; ring
  have key : 0 < (x : ℝ) * (2 * Z.B P E + x * (C + 1)) := by
    linarith only [parabolic_lie_automorphism_exp_of_nilpotent_ad, h_loc_13090, h_arg_2884, mul_le_mul_of_nonneg_left h_loc_108 (sq_nonneg (x : ℝ))]
  have h_lt_494 : 0 < 2 * Z.B P E + x * (C + 1) := pos_of_mul_pos_right key hx0.le
  have h_loc_16964 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsum : ∑ _i : Fin m, (Z.B P (Z.c Q) / 2 - Z.B P P / 6 - x * (C + 1) / 2) <
      ∑ i, Z.B P (Z.c (l i)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ∑ i, Z.B P (Z.c (l i)) = m * ((m : ℝ)⁻¹ * ∑ i, Z.B P (Z.c (l i))) := by
      field_simp
    rw [this]
    have hlt : Z.B P (Z.c Q) / 2 - Z.B P P / 6 - x * (C + 1) / 2 <
        (m : ℝ)⁻¹ * ∑ i, Z.B P (Z.c (l i)) := by
      linarith only [h_ne_zero_828, h_lt_494, h_arg_8594]
    exact mul_lt_mul_of_pos_left hlt h_loc_16964
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hsum
  obtain ⟨T, h_loc_10579⟩ : ∃ T : N, T = (1 / 2 : ℚ) • P + Z.c (l i) - (1 / 2 : ℚ) • Z.c Q := ⟨_, rfl⟩
  have h_loc_18641 : Z.EffectiveForm_1 (Z.c (l i) - T) := by
    have : Z.c (l i) - T = (1 / 2 : ℚ) • (Z.c Q - P) := by rw [h_loc_10579, smul_sub]; abel
    rw [this]; exact int_109.smul _ _ (by norm_num) hP
  have h1 := int_109.step ⊥ (l i) bot_le (by rw [exi_111, (hl i).2, finrank_bot]; norm_num)
  have h2 := int_109.step (l i) Q (hl i).1 (by rw [exi_111, (hl i).2, hQ]; norm_num)
  rw [int_109.bot.1, int_109.bot.2, sub_zero, sub_zero] at h1
  simp only [map_sub, LinearMap.sub_apply] at h2
  have mul_vec_eq_zero_of_det_ne_zero := int_109.symm (Z.c Q) (Z.c (l i))
  have h_loc_10516 : Z.B T T = Z.B P P / 4 + Z.B P (Z.c (l i)) - Z.B P (Z.c Q) / 2 +
      Z.B (Z.c (l i)) (Z.c (l i)) - Z.B (Z.c (l i)) (Z.c Q) + Z.B (Z.c Q) (Z.c Q) / 4 := by
    rw [h_loc_10579, energy_gap_le_perturbed_norm_sq.determinant_complexity_bound Z.B int_109.symm]
  have h_le_7061 : Z.B P T = Z.B P P / 2 + Z.B P (Z.c (l i)) - Z.B P (Z.c Q) / 2 := by
    rw [h_loc_10579]; simp only [map_add, map_sub, map_smul, Rat.smul_def]; push_cast; ring
  have polynomial_relation_iff : 0 < Z.B T T := by rw [h_loc_10516]; linarith only [h1, h2, mul_vec_eq_zero_of_det_ne_zero, hi, h_loc_22298, hx1]
  have h_loc_10735 : 0 ≤ Z.B P T := by rw [h_le_7061]; linarith only [hi, h_loc_22298, hx2]
  have h_loc_21738 : 0 < Z.B Z.f T := hcone P T h_lt_500 hfP polynomial_relation_iff h_loc_10735
  have := int_109.line (l i) T (hl i).2 h_loc_18641 h_loc_21738
  linarith only [this, polynomial_relation_iff]

end w_arith.ValuedFieldExtensions_5.FiniteScaleParameters
