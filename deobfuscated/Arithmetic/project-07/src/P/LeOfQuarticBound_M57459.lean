module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1

namespace PolynomialGrowth_1

theorem le_of_quartic_bound {x D N : ℝ} (hD : 0 ≤ D) (hN : 1 ≤ N)
    (h : x ^ 4 ≤ D * N ^ 3) : x ≤ (1 + D) * N ^ (3 / 4 : ℝ) := by
  have lie_103 : 0 ≤ N := by linarith
  have hq : (N ^ (3 / 4 : ℝ)) ^ 4 = N ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul lie_103]
    norm_num
  refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) ?_
  rw [mul_pow, hq]
  calc x ^ 4 ≤ D * N ^ 3 := h
    _ ≤ (1 + D) ^ 4 * N ^ 3 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc D ≤ 1 + D := by linarith
        _ ≤ (1 + D) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)

theorem rpow_reciprocal_le_add_one {w : ℝ} {e : ℕ} (hw : 0 ≤ w) (he : 1 ≤ e) (intertwine_transformed_operator : e ≤ 2) :
    w ^ (1 / e : ℝ) ≤ w + Real.sqrt w := by
  interval_cases e
  · norm_num [Real.sqrt_nonneg]
  · rw [Nat.cast_ofNat, ← Real.sqrt_eq_rpow]
    linarith

theorem sqrt_le_one_add {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ 1 + x :=
  Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

theorem small_scale_three_quarter_bound (κ : ℝ) (hκ : 0 ≤ κ) : ∃ C : ℝ, ∀ (B N : ℝ) (e : ℕ), 1 ≤ B → 1 ≤ N →
    B ^ 3 ≤ N → 1 ≤ e → e ≤ 2 →
    1 + B * (2 * κ * B + (2 * κ * B) ^ (1 / e : ℝ)) ≤ C * N ^ (3 / 4 : ℝ) := by
  refine ⟨(2 + 6 * κ) * 2, fun B N e hB hN hBN he intertwine_transformed_operator => ?_⟩
  have hB0 : 0 ≤ B := by linarith
  have hw : 0 ≤ 2 * κ * B := by positivity
  have h1 := rpow_reciprocal_le_add_one hw he intertwine_transformed_operator
  have h2 := sqrt_le_one_add hw
  have submodule_independence : B ^ 2 ≤ (1 + 1) * N ^ (3 / 4 : ℝ) := le_of_quartic_bound zero_le_one hN
    (calc (B ^ 2) ^ 4 = B ^ 8 := by ring
      _ ≤ B ^ 9 := pow_le_pow_right₀ hB (by norm_num)
      _ = (B ^ 3) ^ 3 := by ring
      _ ≤ N ^ 3 := pow_le_pow_left₀ (by positivity) hBN 3
      _ = 1 * N ^ 3 := by ring)
  have h_loc_20404 : B ≤ B ^ 2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right h2 _)) hB0
  calc 1 + B * (2 * κ * B + (2 * κ * B) ^ (1 / e : ℝ)) ≤ (2 + 6 * κ) * B ^ 2 := by nlinarith
    _ ≤ (2 + 6 * κ) * ((1 + 1) * N ^ (3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left submodule_independence (by linarith)
    _ = _ := by ring

theorem large_scale_three_quarter_bound (K1 D K2 prime_level_subgroup_1 : ℝ) (hD : 0 ≤ D) (hK2 : 0 ≤ K2) (h_loc_1336 : 0 ≤ prime_level_subgroup_1) :
    ∃ C : ℝ, ∀ (B N R : ℝ) (e : ℕ), 1 ≤ B → 1 ≤ N → N ≤ B ^ 3 → B ^ 3 ≤ K1 * N ^ 4 → 0 ≤ R →
      R ^ 4 = D * B → 1 ≤ e → e ≤ 2 →
      1 + B * ((K2 * R * N / B ^ 2 + prime_level_subgroup_1 / B) + (K2 * R * N / B ^ 2 + prime_level_subgroup_1 / B) ^ (1 / e : ℝ)) ≤
        C * N ^ (3 / 4 : ℝ) := by
  set M := max 1 K1 with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hKM : K1 ≤ M := le_max_right _ _
  refine ⟨1 + 2 * K2 * (1 + D) + 2 * prime_level_subgroup_1 + (1 + (2 * K2 ^ 2 * (1 + D * M) + 2 * prime_level_subgroup_1 ^ 2 * M ^ 2)),
    fun B N R e hB hN hNB hBK hR h_le_7490 he intertwine_transformed_operator => ?_⟩
  have hB0 : 0 < B := by linarith
  have lie_103 : 0 < N := by linarith
  have tangent_size_one_of_height_axioms : 1 ≤ N ^ (3 / 4 : ℝ) := Real.one_le_rpow hN (by norm_num)
  set w := K2 * R * N / B ^ 2 + prime_level_subgroup_1 / B with hw
  have hw0 : 0 ≤ w := by positivity
  have h_mem_1474 : B * w = K2 * (R * N / B) + prime_level_subgroup_1 := by
    rw [hw]
    field_simp
  have hy : R * N / B ≤ (1 + D) * N ^ (3 / 4 : ℝ) := by
    refine le_of_quartic_bound hD hN ?_
    rw [div_pow, div_le_iff₀ (by positivity), mul_pow, h_le_7490]
    calc D * B * N ^ 4 = D * N ^ 3 * (B * N) := by ring
      _ ≤ D * N ^ 3 * (B * B ^ 3) := by gcongr
      _ = D * N ^ 3 * B ^ 4 := by ring
  have h_le_2943 : B ≤ M * N ^ 2 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) ?_
    calc B ^ 3 ≤ K1 * N ^ 4 := hBK
      _ ≤ M * N ^ 4 := mul_le_mul_of_nonneg_right hKM (by positivity)
      _ ≤ M ^ 3 * N ^ 6 := mul_le_mul (le_self_pow₀ hM1 (by norm_num))
          (pow_le_pow_right₀ hN (by norm_num)) (by positivity) (by positivity)
      _ = (M * N ^ 2) ^ 3 := by ring
  have submodule_independence : B ^ 2 ≤ M ^ 2 * N ^ 3 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) ?_
    calc (B ^ 2) ^ 3 = (B ^ 3) ^ 2 := by ring
      _ ≤ (M * N ^ 4) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (hBK.trans (mul_le_mul_of_nonneg_right hKM (by positivity))) 2
      _ = M ^ 2 * N ^ 8 := by ring
      _ ≤ M ^ 6 * N ^ 9 := mul_le_mul (pow_le_pow_right₀ hM1 (by norm_num))
          (pow_le_pow_right₀ hN (by norm_num)) (by positivity) (by positivity)
      _ = (M ^ 2 * N ^ 3) ^ 3 := by ring
  have h_loc_17611 : 0 ≤ D * M := mul_nonneg hD (zero_le_one.trans hM1)
  have h_le_389 : R ^ 2 ≤ (1 + D * M) * N := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) ?_
    calc (R ^ 2) ^ 2 = D * B := by rw [← h_le_7490]; ring
      _ ≤ D * (M * N ^ 2) := mul_le_mul_of_nonneg_left h_le_2943 hD
      _ = D * M * N ^ 2 := by ring
      _ ≤ (1 + D * M) ^ 2 * N ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (D * M)]) (by positivity)
      _ = ((1 + D * M) * N) ^ 2 := by ring
  have hX : B * Real.sqrt w ≤
      (1 + (2 * K2 ^ 2 * (1 + D * M) + 2 * prime_level_subgroup_1 ^ 2 * M ^ 2)) * N ^ (3 / 4 : ℝ) := by
    refine le_of_quartic_bound (by positivity) hN ?_
    have hs : (B * Real.sqrt w) ^ 2 = K2 * R * N + prime_level_subgroup_1 * B := by
      rw [mul_pow, Real.sq_sqrt hw0, hw]
      field_simp
    calc (B * Real.sqrt w) ^ 4 = (K2 * R * N + prime_level_subgroup_1 * B) ^ 2 := by rw [← hs]; ring
      _ ≤ 2 * (K2 ^ 2 * R ^ 2 * N ^ 2) + 2 * (prime_level_subgroup_1 ^ 2 * B ^ 2) := by
          nlinarith [sq_nonneg (K2 * R * N - prime_level_subgroup_1 * B)]
      _ ≤ 2 * (K2 ^ 2 * ((1 + D * M) * N) * N ^ 2) + 2 * (prime_level_subgroup_1 ^ 2 * (M ^ 2 * N ^ 3)) := by gcongr
      _ = (2 * K2 ^ 2 * (1 + D * M) + 2 * prime_level_subgroup_1 ^ 2 * M ^ 2) * N ^ 3 := by ring
  have hsq := mul_le_mul_of_nonneg_left (rpow_reciprocal_le_add_one hw0 he intertwine_transformed_operator) hB0.le
  have hy' := mul_le_mul_of_nonneg_left hy hK2
  have h_loc_18798 := mul_le_mul_of_nonneg_left tangent_size_one_of_height_axioms h_loc_1336
  calc 1 + B * (w + w ^ (1 / e : ℝ)) ≤ 1 + 2 * (B * w) + B * Real.sqrt w := by linarith
    _ = 1 + 2 * (K2 * (R * N / B) + prime_level_subgroup_1) + B * Real.sqrt w := by rw [h_mem_1474]
    _ ≤ _ := by linarith

end PolynomialGrowth_1
end w_arith.Deduction_1.BinaryValues_1
