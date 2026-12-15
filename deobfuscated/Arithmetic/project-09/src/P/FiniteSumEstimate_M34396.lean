import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

noncomputable section
namespace w_arith.E.RationalUltrascale

theorem quadratic_le_of_large_power_le {b : ℕ} {J t : ℝ} (hb : 20 ≤ b) (ht : 8 ≤ t)
    (blo_104 : t ^ (10 * (b + 30)) ≤ J) : 8 * t ^ 2 ≤ J := by
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := by linarith
  have h3 : t ^ 3 ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by omega)
  have h_loc_9582 : 8 * t ^ 2 ≤ t * t ^ 2 := mul_le_mul_of_nonneg_right ht (sq_nonneg t)
  have e : t ^ 3 = t * t ^ 2 := by ring
  linarith

theorem power_le_cube_of_large_power_le {Q : ℕ} {t : ℝ} (hQ : 100 ≤ Q) (ht : (Q : ℝ) ^ 200 ≤ t) :
    400 * (Q : ℝ) ^ 14 ≤ t ^ 3 := by
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h_loc_3705 : (1 : ℝ) ≤ Q := by linarith
  have hsq : (100 : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hQ' 2
  have h_le_3817 : 400 * (Q : ℝ) ^ 14 ≤ (Q : ℝ) ^ 2 * (Q : ℝ) ^ 14 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h_loc_7607 : (Q : ℝ) ^ 2 * (Q : ℝ) ^ 14 = (Q : ℝ) ^ 16 := by ring
  have h_loc_17159 : (Q : ℝ) ^ 16 ≤ (Q : ℝ) ^ 600 := pow_le_pow_right₀ h_loc_3705 (by norm_num)
  have h_loc_2796 : (Q : ℝ) ^ 600 = ((Q : ℝ) ^ 200) ^ 3 := by rw [← pow_mul]
  have h_loc_14487 : ((Q : ℝ) ^ 200) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by positivity) ht 3
  linarith

theorem finite_sum_estimate : index_block_core_compatibility_condition := by
  intro _ n b C Q c₀ J t hB hQ hn ht
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h_loc_3705 : (1 : ℝ) ≤ Q := by linarith
  have h_loc_18107 : (Q : ℝ) ≤ t := by
    calc (Q : ℝ) = (Q : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ h_loc_3705 (by norm_num)
      _ ≤ t := ht
  have h_loc_19350 : (8 : ℝ) ≤ t := by linarith
  have blo_104 : 8 * t ^ 2 ≤ J := quadratic_le_of_large_power_le hB.twenty_le_exponent h_loc_19350 hB.parameter_pow_le
  have h_loc_16021 : (0 : ℝ) ≤ J := by linarith [hB.scale_power_mul_succ_le]
  have h12 : (100 : ℝ) ≤ (Q : ℝ) ^ 12 :=
    hQ'.trans (by simpa using pow_le_pow_right₀ h_loc_3705 (show 1 ≤ 12 by norm_num))
  have h13 : (100 : ℝ) ≤ (Q : ℝ) ^ 13 :=
    hQ'.trans (by simpa using pow_le_pow_right₀ h_loc_3705 (show 1 ≤ 13 by norm_num))
  have h_loc_21442 : J / (Q : ℝ) ^ 12 ≤ J / 100 := div_le_div_of_nonneg_left h_loc_16021 (by norm_num) h12
  have h_loc_18155 : J / (Q : ℝ) ^ 13 ≤ J / 100 := div_le_div_of_nonneg_left h_loc_16021 (by norm_num) h13
  have h_le_8446 : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
  have h_le_637 : 0 ≤ J / (Q : ℝ) ^ 13 := by positivity
  have hmul : (Q : ℝ) ^ 13 * (J / (Q : ℝ) ^ 13) = J := mul_div_cancel₀ _ (by positivity)
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [sample_points, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with rfl | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · have hi' : (i : ℝ) ≤ (Q : ℝ) ^ 13 + 1 := by exact_mod_cast (show i ≤ Q ^ 13 + 1 by omega)
      have mul_vec_mem_kernel : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have height_linear_forms_le : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hi' h_le_637
      have hei_109 : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := mul_nonneg mul_vec_mem_kernel h_le_637
      have e : ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) = J + J / (Q : ℝ) ^ 13 := by
        rw [add_mul, hmul, one_mul]
      have height_pair_one : 0 ≤ t ^ 2 := sq_nonneg t
      unfold sample_bound
      constructor <;> linarith
  · have hc : (sample_points J t Q).card ≤ Q ^ 13 + 3 := by
      unfold sample_points
      calc _ ≤ ((Finset.range (Q ^ 13 + 2)).image fun i : ℕ => sample_bound J t Q + i * (J / (Q : ℝ) ^ 13)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (Finset.range (Q ^ 13 + 2)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = Q ^ 13 + 3 := by rw [Finset.card_range]
    have hc' : ((sample_points J t Q).card : ℝ) ≤ (Q : ℝ) ^ 13 + 3 := by exact_mod_cast hc
    have hn' : (n : ℝ) ≤ Q := by exact_mod_cast hn
    have hp1 : (1 : ℝ) ≤ (Q : ℝ) ^ 13 := le_trans (by norm_num) h13
    have h4 : (Q : ℝ) ^ 13 + 3 ≤ 4 * (Q : ℝ) ^ 13 := by linarith
    have exists_square_parameter_configuration : 100 * (n : ℝ) * (sample_points J t Q).card ≤ 100 * (Q : ℝ) * (4 * (Q : ℝ) ^ 13) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hn' (by norm_num)) (hc'.trans h4) (Nat.cast_nonneg _)
        (by positivity)
    have e : 100 * (Q : ℝ) * (4 * (Q : ℝ) ^ 13) = 400 * (Q : ℝ) ^ 14 := by ring
    linarith [power_le_cube_of_large_power_le hQ ht]

end w_arith.E.RationalUltrascale
