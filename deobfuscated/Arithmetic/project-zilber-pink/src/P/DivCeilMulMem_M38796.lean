module
public import P.EvalSumElimEqAlgebraMapMul_M19241

@[expose] public section

noncomputable section
namespace com_125.prime_power_residue_family_condition

theorem div_ceil_mul_mem {lo lam : ℝ} (hlo : 0 < lo) (homogeneous_pred : 0 < lam) {k m : ℕ} (hm : 1 ≤ m)
    (hk : k = ⌈lam / lo⌉₊ * m) : 0 < lam / k ∧ lam / k ≤ lo := by
  have hq : 0 < lam / lo := div_pos homogeneous_pred hlo
  have hc : 0 < ⌈lam / lo⌉₊ := Nat.ceil_pos.mpr hq
  have hcR : (0 : ℝ) < (⌈lam / lo⌉₊ : ℝ) := Nat.cast_pos.mpr hc
  have h_loc_23855 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h_loc_23798 : (k : ℝ) = (⌈lam / lo⌉₊ : ℝ) * m := by rw [hk]; push_cast; ring
  have h_lt_380 : (0 : ℝ) < k := by rw [h_loc_23798]; nlinarith
  have hle : lam / lo ≤ k := by
    rw [h_loc_23798]
    have := Nat.le_ceil (lam / lo)
    nlinarith
  refine ⟨div_pos homogeneous_pred h_lt_380, ?_⟩
  rw [div_le_iff₀ h_lt_380]
  rw [div_le_iff₀ hlo] at hle
  linarith

theorem reciprocal_scale_bounds {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo < hi) {k : ℕ} (hk : 8 * hi / lo + 1 ≤ k) :
    0 < 2 * lo * (1 - 1 / (k : ℝ)) ∧ 2 * lo * (1 - 1 / (k : ℝ)) < k * (2 * lo * (1 - 1 / (k : ℝ))) ∧
      2 * lo * (1 / (2 * lo * (1 - 1 / (k : ℝ))) - 1 / (k * (2 * lo * (1 - 1 / (k : ℝ))))) = 1 ∧
      8 * hi ≤ k * (2 * lo * (1 - 1 / (k : ℝ))) := by
  have h_loc_9582 : 8 < 8 * hi / lo := by rw [lt_div_iff₀ hlo]; nlinarith
  have val_151 : (1 : ℝ) < k := by linarith
  have h_lt_380 : (0 : ℝ) < k := by linarith
  have h_ne_210 : (k : ℝ) ≠ 0 := h_lt_380.ne'
  have hinv : 1 / (k : ℝ) < 1 := by rw [div_lt_one h_lt_380]; exact val_151
  have ht : 0 < 2 * lo * (1 - 1 / (k : ℝ)) := by
    have : 0 < 1 - 1 / (k : ℝ) := by linarith
    positivity
  have prime_condition_of_integral_matrix : (k : ℝ) * (2 * lo * (1 - 1 / (k : ℝ))) = 2 * lo * (k - 1) := by
    field_simp
  have hsub : 8 * hi ≤ lo * (k - 1) := by
    have : 8 * hi / lo ≤ k - 1 := by linarith
    rw [div_le_iff₀ hlo] at this
    linarith
  refine ⟨ht, lt_mul_of_one_lt_left ht val_151, ?_, ?_⟩
  · have h_loc_13574 : (k : ℝ) - 1 ≠ 0 := by linarith
    rw [prime_condition_of_integral_matrix]
    have ht' : 2 * lo * (1 - 1 / (k : ℝ)) = 2 * lo * (k - 1) / k := by field_simp
    rw [ht']
    field_simp
  · rw [prime_condition_of_integral_matrix]
    nlinarith

theorem weighted_lower_bound_div {lam : ℝ} (homogeneous_pred : 0 < lam) {k : ℕ} (hk : 0 < k) (μ : ℝ) :
    local_exponent_sum_sub_correction (lam / k) lam μ = 2 * min 1 (μ * k / lam) - 1 - 2 * μ / lam := by
  have h_ne_210 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold local_exponent_sum_sub_correction
  have : μ / (lam / k) = μ * k / lam := by field_simp
  rw [this]
  ring

end com_125.prime_power_residue_family_condition
