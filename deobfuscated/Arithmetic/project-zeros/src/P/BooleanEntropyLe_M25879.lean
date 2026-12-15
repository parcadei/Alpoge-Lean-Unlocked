module
public import P.BoxPlaceTest_M92537
public import P.ExistsUniformTraceBound_M17797
public import P.EntropyLeOfObservable_M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1.FiniteResidueMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem boolean_entropy_le {X : characteristic_locus → Bool} (hX : Loc X) {p : ℝ} (hp : thi_100 (fun o => X o = true) ≤ p) (hp2 : p ≤ 1 / 2) :
    H X ≤ p * Real.log (1 / p) + 2 * p := by
  have tan_101 : 0 ≤ thi_100 (fun o => X o = true) := FiniteMeasureModels.frame_weight_nonneg _
  have hp0 : 0 ≤ p := tan_101.trans hp
  have hf := entropy_le_bin_entropy_add_mul_log hX false
  have hcg : (thi_100 fun ω => X ω ≠ false) = thi_100 (fun o => X o = true) := FiniteMeasureModels.frame_matrix_congr fun ω => by simp
  rw [hcg] at hf
  simp only [Fintype.card_bool, Nat.cast_ofNat] at hf
  have hmono : Real.binEntropy (thi_100 fun o => X o = true) ≤ Real.binEntropy p :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨tan_101, by linarith⟩ ⟨hp0, by linarith⟩ hp
  have exc_100 := Real.log_two_lt_d9
  have h_lt_262 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_ne_197 : 0 < 1 - p := by linarith
  have h_loc_10850 : Real.binEntropy p ≤ p * Real.log (1 / p) + p := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have h1 := Real.negMulLog_le_one_sub_self h_ne_197.le
    have h2 : Real.negMulLog p = p * Real.log (1 / p) := by
      simp only [Real.negMulLog_def, one_div, Real.log_inv]; ring
    linarith
  have rat_norm_inv_two_le_one : (thi_100 fun o => X o = true) * Real.log 2 ≤ p := by
    nlinarith [mul_le_mul_of_nonneg_right hp h_lt_262.le, mul_le_mul_of_nonneg_left exc_100.le hp0]
  linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1.FiniteResidueMeasure_1
