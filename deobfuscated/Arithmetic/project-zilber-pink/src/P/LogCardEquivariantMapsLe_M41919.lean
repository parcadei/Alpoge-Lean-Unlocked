module
public import P.ArithmeticFunctionFamily_M65123
public import P.LocalComponentLifting_M51577
public import P.AdjointResidualLtPrimePow_M14505

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.ArithmeticMeasure_3
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

theorem int_to_lex_product_mono {τ τ' h h' : ℝ} (hτ : 0 ≤ τ) (h_mem_1613 : τ ≤ τ') (hh : 0 ≤ h) (h_loc_12741 : h ≤ h') :
    int_to_lex_product τ h ≤ int_to_lex_product τ' h' := by
  unfold int_to_lex_product
  apply Real.sqrt_le_sqrt
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ τ' ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow hτ h_mem_1613 (by norm_num)
  have h2 : τ * h ≤ τ' * h' := mul_le_mul h_mem_1613 h_loc_12741 hh (le_trans hτ h_mem_1613)
  linarith

theorem volume_index_eq_size_sq {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L) {Y N' : ℕ} (hY : 2 ≤ Y)
    (hN : 2 ≤ N') :
    Fintype.card ((m : w.prime_index_window_1 Y N') → Fin (SizedAtLeastTwo.size (m : prime_measure_index))) = Y * (w.integral_size_bound Y N' * w.integral_size_bound Y N') := by
  have hd : Fintype.card w.D ≠ 0 := by
    haveI := w.ω.index_nonempty
    exact Fintype.card_ne_zero
  have hM : 2 ≤ w.integral_size_bound Y N' := by
    unfold FlatUltrafilterModel.integral_size_bound
    have h1 : Y * N' ≤ (Y * N') ^ Fintype.card w.D := Nat.le_self_pow hd _
    have h2 : Y * N' / Y = N' := Nat.mul_div_cancel_left _ (by omega)
    calc 2 ≤ N' := hN
      _ = Y * N' / Y := h2.symm
      _ ≤ (Y * N') ^ Fintype.card w.D / Y := Nat.div_le_div_right h1
  unfold FlatUltrafilterModel.prime_index_window_1
  exact com_125.card_prime_window_functions hY hM

theorem prime_power_radius_sq_le {Y N' P n c₁ d r : ℕ} (hd : 1 ≤ d) (hY : 1 ≤ Y) (h_loc_12612 : Y < P)
    (hr : r * P ^ (n + 1) = (c₁ * P ^ (n + 1)) ^ d) (hc : c₁ * P ^ (n + 1) ≤ Y * N') :
    P ^ (n + 1) * (P ^ n * (r * r)) ≤ Y * ((Y * N') ^ d / Y * ((Y * N') ^ d / Y)) := by
  obtain ⟨A', hA'⟩ : Y ∣ (Y * N') ^ d := Dvd.dvd.pow (dvd_mul_right Y N') (by omega)
  have height_ratio_le : (Y * N') ^ d / Y = A' := by rw [hA', Nat.mul_div_cancel_left _ (by omega)]
  rw [height_ratio_le]
  have hP : 0 < P := by omega
  have key : (r * P ^ (n + 1)) ^ 2 ≤ ((Y * N') ^ d) ^ 2 := by
    rw [hr]; exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hc d) 2
  rw [hA'] at key
  apply Nat.le_of_mul_le_mul_left _ hP
  calc P * (P ^ (n + 1) * (P ^ n * (r * r))) = (r * P ^ (n + 1)) ^ 2 := by ring
    _ ≤ (Y * A') ^ 2 := key
    _ = Y * (Y * (A' * A')) := by ring
    _ ≤ P * (Y * (A' * A')) := Nat.mul_le_mul_right _ h_loc_12612.le

theorem log_card_equivariant_maps_le {Y M : ℕ} (hY : 1 ≤ Y) (hM : 1 ≤ M) :
    Real.log ((Y * (M * M) : ℕ) : ℝ) ≤ 2 * Real.log ((Y : ℝ) * M) := by
  have hY' : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have e : (2 : ℝ) * Real.log ((Y : ℝ) * M) = Real.log (((Y : ℝ) * M) ^ 2) := by
    rw [Real.log_pow]; push_cast; ring
  rw [e]
  push_cast
  apply Real.log_le_log (by positivity)
  have h : (Y : ℝ) * (M * M) * 1 ≤ (Y : ℝ) * (M * M) * Y :=
    mul_le_mul_of_nonneg_left hY' (by positivity)
  nlinarith [h]

end com_125.Field.Quantitative_1.ArithmeticMeasure_3
