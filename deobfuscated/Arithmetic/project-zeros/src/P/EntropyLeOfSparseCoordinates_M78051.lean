module

public import P.RationalBoxApproximation_M51188
public import P.SiegelUniformizationRowAdd_M09271

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.LocalFiltrationCounts

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis

theorem entropy_le_of_sparse_coordinates {Pl : Type} [Fintype Pl] {c : ℕ} (hc : c ≤ 2) (Y : characteristic_locus → Pl → Fin (c + 1)) (hY : Loc Y)
    {J : ℝ} (blo_104 : 4 ≤ J) (hs : ∀ π, thi_100 (fun o => Y o π ≠ 0) ≤ 2 / J) :
    H Y ≤ Fintype.card Pl * (10 * Real.log J / J) := by
  classical
  have hloc : ∀ π, Loc fun ω => Y ω π := fun π => Loc.comp hY (fun f => f π)
  have h_loc_16021 : 0 < J := by linarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp 1 ≤ J := by linarith [Real.exp_one_lt_d9]
  have h_le_65 : 1 ≤ Real.log J := (Real.le_log_iff_exp_le h_loc_16021).2 parabolic_lie_automorphism_exp_of_nilpotent_ad
  have h_loc_18213 : ∀ π, H (fun ω => Y ω π) ≤ 10 * Real.log J / J := by
    intro π
    have hF := entropy_le_bin_entropy_add_mul_log (hloc π) (0 : Fin (c + 1))
    have hp0 : 0 ≤ thi_100 (fun ω => Y ω π ≠ 0) := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.frame_weight_nonneg _
    have hp : thi_100 (fun ω => Y ω π ≠ 0) ≤ 2 / J := hs π
    have ht : 2 / J ≤ 2⁻¹ := by rw [← one_div, div_le_div_iff₀ h_loc_16021 (by norm_num)]; linarith
    have exc_101 : 0 < 2 / J := by positivity
    have hmono : Real.binEntropy (thi_100 fun ω => Y ω π ≠ 0) ≤ Real.binEntropy (2 / J) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨exc_101.le, ht⟩ hp
    have hcard0 : 0 ≤ Real.log (Fintype.card (Fin (c + 1)) : ℝ) := by
      rw [Fintype.card_fin]; exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos c)
    have hcard : Real.log (Fintype.card (Fin (c + 1)) : ℝ) ≤ Real.log J := by
      rw [Fintype.card_fin]
      have hc' : (c : ℝ) ≤ 2 := by exact_mod_cast hc
      exact Real.log_le_log (by positivity) (by push_cast; linarith)
    have height_bound_prod : thi_100 (fun ω => Y ω π ≠ 0) * Real.log (Fintype.card (Fin (c + 1)) : ℝ) ≤
        2 / J * Real.log J :=
      mul_le_mul hp hcard hcard0 exc_101.le
    have h1t : 0 < 1 - 2 / J := by linarith
    have level_ne_one : 1 - (1 - 2 / J)⁻¹ ≤ Real.log (1 - 2 / J) := Real.one_sub_inv_le_log_of_pos h1t
    have exc_100 : -(2 / J) ≤ (1 - 2 / J) * Real.log (1 - 2 / J) := by
      have := mul_le_mul_of_nonneg_left level_ne_one h1t.le
      rw [mul_sub, mul_one, mul_inv_cancel₀ h1t.ne'] at this
      linarith
    have hlt : Real.log (2 / J) = Real.log 2 - Real.log J := Real.log_div (by norm_num) h_loc_16021.ne'
    have h_loc_5194 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h_loc_10850 : Real.binEntropy (2 / J) ≤ 2 / J * Real.log J + 2 / J := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
      simp only [hlt]
      nlinarith [mul_nonneg exc_101.le h_loc_5194]
    have hfin : 2 / J * Real.log J + 2 / J + 2 / J * Real.log J ≤ 10 * Real.log J / J := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h_loc_16021]
      field_simp
      nlinarith
    linarith
  calc H Y ≤ ∑ π, H (fun ω => Y ω π) := com_125.entropy_le_of_sparse_coordinates Y hloc
    _ ≤ ∑ h_arg_6281 : Pl, 10 * Real.log J / J := Finset.sum_le_sum fun π _ => h_loc_18213 π
    _ = Fintype.card Pl * (10 * Real.log J / J) := by simp [Finset.sum_const, nsmul_eq_mul]

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.LocalFiltrationCounts
