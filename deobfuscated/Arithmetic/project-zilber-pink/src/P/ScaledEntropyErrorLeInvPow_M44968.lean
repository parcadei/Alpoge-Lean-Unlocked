module
public import P.LocalComponentLifting_M51577
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import P.ModularEstimateOfDomination_M58996

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem bin_entropy_le_three_mul_rpow {τ : ℝ} (h₀ : 0 ≤ τ) (h₁ : τ ≤ 1) : Real.binEntropy τ ≤ 3 * τ ^ ((3 : ℝ) / 4) := by
  rcases h₀.eq_or_lt with rfl | hτ
  · simp
  have neg_three_quarters_lt_im : τ ^ ((3 : ℝ) / 4) = τ * τ ^ (-(1 : ℝ) / 4) := by
    rw [show (3 : ℝ) / 4 = 1 + (-(1 : ℝ) / 4) by norm_num, Real.rpow_add hτ, Real.rpow_one]
  have hneg : 0 < τ ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos hτ _
  have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have exh_100 : -Real.log τ ≤ 2 * τ ^ (-(1 : ℝ) / 4) := by
    have h := Real.log_le_sub_one_of_pos (x := τ ^ (-(1 : ℝ) / 4) / Real.exp 1) (by positivity)
    rw [Real.log_div hneg.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_rpow hτ] at h
    have hd : τ ^ (-(1 : ℝ) / 4) / Real.exp 1 ≤ τ ^ (-(1 : ℝ) / 4) / 2 :=
      div_le_div_of_nonneg_left hneg.le (by norm_num) he
    nlinarith
  have hA : -(τ * Real.log τ) ≤ 2 * τ ^ ((3 : ℝ) / 4) := by
    rw [neg_three_quarters_lt_im]; nlinarith
  have hB : -((1 - τ) * Real.log (1 - τ)) ≤ τ := by
    rcases h₁.eq_or_lt with rfl | hlt
    · simp
    have h1 : 0 < 1 - τ := by linarith
    have h2 := Real.one_sub_inv_le_log_of_pos h1
    have h3 : (1 - τ) * (1 - (1 - τ)⁻¹) = -τ := by field_simp; ring
    nlinarith
  have hC : τ ≤ τ ^ ((3 : ℝ) / 4) := by
    have := Real.rpow_le_rpow_of_exponent_ge hτ h₁ (show (3 : ℝ) / 4 ≤ 1 by norm_num)
    simpa using this
  have h_loc_20176 : Real.binEntropy τ = -(τ * Real.log τ) + -((1 - τ) * Real.log (1 - τ)) := by
    simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog]; ring
  rw [h_loc_20176]; linarith

theorem scaled_entropy_error_le_inv_pow {S τ' h : ℝ} (hS : 100 ≤ S) (h_loc_6163 : 0 ≤ τ') (hτ : τ' ≤ 5 * local_component_lifting S) (hh₀ : 0 ≤ h)
    (hh : h ≤ S) : 4 * S * S * int_to_lex_product τ' h ≤ S⁻¹ ^ 4 := by
  have hSp : 0 < S := by linarith
  set u := S⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hSp
  have hu1 : u ≤ 1 / 100 := by rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hS)
  have h_ne_zero_275 : S = u⁻¹ := by rw [hu, inv_inv]
  have h_loc_5363 : τ' ≤ 5 * u ^ 20 := by simpa [local_component_lifting, hu] using hτ
  have hr : τ' ^ ((3 : ℝ) / 4) ≤ 5 * u ^ 15 := by
    calc τ' ^ ((3 : ℝ) / 4) ≤ (5 * u ^ 20) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h_loc_6163 h_loc_5363 (by norm_num)
      _ = 5 ^ ((3 : ℝ) / 4) * u ^ 15 := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast u 20, ← Real.rpow_mul hu0.le]
        norm_num
      _ ≤ 5 * u ^ 15 := by
        gcongr
        calc (5 : ℝ) ^ ((3 : ℝ) / 4) ≤ 5 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 5 := Real.rpow_one 5
  have h_loc_3150 : τ' * h ≤ 5 * u ^ 19 := by
    calc τ' * h ≤ 5 * u ^ 20 * S := mul_le_mul h_loc_5363 hh hh₀ (by positivity)
      _ = 5 * u ^ 19 := by rw [h_ne_zero_275]; field_simp
  have h_lt_332 : u ^ 19 ≤ u ^ 15 / 5 := by
    have : u ^ 4 ≤ 1 / 5 := by
      calc u ^ 4 ≤ (1 / 100) ^ 4 := by gcongr
        _ ≤ 1 / 5 := by norm_num
    have h_lt_190 : 0 < u ^ 15 := by positivity
    calc u ^ 19 = u ^ 15 * u ^ 4 := by ring
      _ ≤ u ^ 15 * (1 / 5) := by gcongr
      _ = u ^ 15 / 5 := by ring
  have hx : 3 * τ' ^ ((3 : ℝ) / 4) + τ' * h ≤ 16 * u ^ 15 := by nlinarith
  have hx0 : 0 ≤ 3 * τ' ^ ((3 : ℝ) / 4) + τ' * h := by positivity
  have hk : int_to_lex_product τ' h ≤ u ^ 6 / 4 := by
    rw [int_to_lex_product, Real.sqrt_le_left]
    · have h3 : u ^ 3 ≤ 1 / 256 := by
        calc u ^ 3 ≤ (1 / 100) ^ 3 := by gcongr
          _ ≤ 1 / 256 := by norm_num
      calc 3 * τ' ^ ((3 : ℝ) / 4) + τ' * h ≤ 16 * u ^ 15 := hx
        _ = 16 * u ^ 3 * u ^ 12 := by ring
        _ ≤ 16 * (1 / 256) * u ^ 12 := by gcongr
        _ = (u ^ 6 / 4) ^ 2 := by ring
    · positivity
  calc 4 * S * S * int_to_lex_product τ' h ≤ 4 * S * S * (u ^ 6 / 4) := by gcongr
    _ = u ^ 4 := by rw [h_ne_zero_275]; field_simp

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem FlatUltrafilterModel.weighted_residue_comparison (w : FlatUltrafilterModel) (P : Nat.Primes) {n : ℕ} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, nonnegative_function_family_bound n (a α))
    {ϱ : ℝ} (h_loc_1054 : ∀ α m μ, (a α m μ : ℝ) ≤ ϱ) {E E' : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun o α => E α o)
    (hle_121 : siegel_uniformization_1 fun o α => E' α o) {τ' : ℝ} (h_loc_6163 : 0 ≤ τ') (hτ₁ : τ' ≤ 1) (hτ : ∀ α, thi_100 (fun o => E α o ≠ E' α o) ≤ τ') :
    dist (w.homogeneous_mem_span_of_degree_gt P n a E) (w.homogeneous_mem_span_of_degree_gt P n a E') ≤ 4 * ϱ * Fintype.card σ * int_to_lex_product τ' (n * Real.log P) := by
  have hu := (joint_iff_marginals_and_independence.1 hE).1
  have hu' := (joint_iff_marginals_and_independence.1 hle_121).1
  have h_loc_5629 : ∀ α, dist (w.con_100 P n (a α) (E α)) (w.con_100 P n (a α) (E' α)) ≤
      4 * ϱ * int_to_lex_product τ' (n * Real.log P) := by
    intro α
    have h_loc_18401 : 0 ≤ ϱ := le_trans (a α 0 0).2 (h_loc_1054 α 0 0)
    have matrix_comparison_of_local_data : 0 ≤ int_to_lex_product τ' (n * Real.log P) := Real.sqrt_nonneg _
    unfold FlatUltrafilterModel.con_100
    split_ifs with h7
    · rw [(Core.coordinate_map_isometry _).dist_eq]
      have hm := com_125.Cone.filtration_increment_dist_le (S := w.sys P h7) (ha α) (ϱ := ϱ.toNNReal)
        (fun μ _ => (Real.le_toNNReal_iff_coe_le h_loc_18401).2 (h_loc_1054 α 0 μ)) (hu α) (hu' α)
      rw [Real.coe_toNNReal _ h_loc_18401] at hm
      refine hm.trans ?_
      gcongr
      have hloc : Loc fun o => E α o - E' α o :=
        ((hu α).1.exi_114 (hu' α).1).comp fun x : ZMod ((P : ℕ) ^ n) × ZMod ((P : ℕ) ^ n) => x.1 - x.2
      have hF := entropy_le_bin_entropy_add_mul_log hloc 0
      have hpr : (thi_100 fun o => E α o - E' α o ≠ 0) = thi_100 fun o => E α o ≠ E' α o :=
        FiniteMeasureModels.frame_matrix_congr fun o => sub_ne_zero
      rw [hpr, ZMod.card, Nat.cast_pow, Real.log_pow] at hF
      have h0 := FiniteMeasureModels.frame_weight_nonneg (fun o => E α o ≠ E' α o)
      have h1 := FiniteMeasureModels.event_weight_le_one (fun o => E α o ≠ E' α o)
      have hb := bin_entropy_le_three_mul_rpow h0 h1
      have hr : (thi_100 fun o => E α o ≠ E' α o) ^ ((3 : ℝ) / 4) ≤ τ' ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow h0 (hτ α) (by norm_num)
      have hl : 0 ≤ (n : ℝ) * Real.log P := mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg _)
      rw [int_to_lex_product]
      apply Real.sqrt_le_sqrt
      nlinarith [mul_le_mul_of_nonneg_right (hτ α) hl]
    · rw [dist_self]; positivity
  calc dist (w.homogeneous_mem_span_of_degree_gt P n a E) (w.homogeneous_mem_span_of_degree_gt P n a E')
      ≤ ∑ α ∈ Finset.univ, dist (w.con_100 P n (a α) (E α)) (w.con_100 P n (a α) (E' α)) := dist_finset_sum_le_sum_dist_1 _ _ _
    _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), 4 * ϱ * int_to_lex_product τ' (n * Real.log P) := Finset.sum_le_sum fun α _ => h_loc_5629 α
    _ = 4 * ϱ * Fintype.card σ * int_to_lex_product τ' (n * Real.log P) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Family

theorem normalized_action_comparison {K : Type} [Field K] (W : NormalizedMeasureAction K) {Γ : Type} {Z Z' : characteristic_locus → Γ} (int_109 : Loc Z)
    (hZ' : Loc Z') {N : ℕ} (hN : (Set.range Z).ncard ≤ N) (hN' : (Set.range Z').ncard ≤ N) {τ' : ℝ} (h_loc_6163 : 0 ≤ τ')
    (hτ₁ : τ' ≤ 1) (hτ : thi_100 (fun o => Z o ≠ Z' o) ≤ τ') :
    dist (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W Z') ≤ 2 * int_to_lex_product τ' (Real.log N) := by
  have hq : ∀ {A B : characteristic_locus → Γ}, Loc A → Loc B → (Set.range A).ncard ≤ N → thi_100 (fun o => A o ≠ B o) ≤ τ' →
      H (exi_114 A B) - H B ≤ 3 * τ' ^ ((3 : ℝ) / 4) + τ' * Real.log N := by
    intro A B hA hB h_mem_1609 hAB
    have hf := disagreement_log_bound hA hB h_mem_1609
    have h0 := FiniteMeasureModels.frame_weight_nonneg (fun o => A o ≠ B o)
    have h1 := FiniteMeasureModels.event_weight_le_one (fun o => A o ≠ B o)
    have hb := bin_entropy_le_three_mul_rpow h0 h1
    have hr : (thi_100 fun o => A o ≠ B o) ^ ((3 : ℝ) / 4) ≤ τ' ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hAB (by norm_num)
    have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    nlinarith [mul_le_mul_of_nonneg_right hAB hl]
  have hswap : H (exi_114 Z' Z) = H (exi_114 Z Z') := by
    apply le_antisymm
    · exact entropy_le_of_observable (int_109.exi_114 hZ') fun ω ω' h => by
        simp only [exi_114, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
    · exact entropy_le_of_observable (hZ'.exi_114 int_109) fun ω ω' h => by
        simp only [exi_114, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  have h1 := hq int_109 hZ' hN hτ
  have hτ' : thi_100 (fun o => Z' o ≠ Z o) ≤ τ' := by
    rw [FiniteMeasureModels.frame_matrix_congr fun o => ne_comm]; exact hτ
  have h2 := hq hZ' int_109 hN' hτ'
  rw [hswap] at h2
  calc dist (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W Z') ≤ √(H (exi_114 Z Z') - H Z') + √(H (exi_114 Z Z') - H Z) := prime_power_shift_estimate int_109 hZ'
    _ ≤ √(3 * τ' ^ ((3 : ℝ) / 4) + τ' * Real.log N) + √(3 * τ' ^ ((3 : ℝ) / 4) + τ' * Real.log N) :=
        add_le_add (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
    _ = 2 * int_to_lex_product τ' (Real.log N) := by rw [int_to_lex_product]; ring

end com_125
