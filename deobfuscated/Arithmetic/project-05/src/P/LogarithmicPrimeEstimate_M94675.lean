module
public import P.PrimeTorsionCondition_M61903

namespace Corollaries_1

private lemma weierstrass_height_nonneg (A B : ℤ) : 0 ≤ weierstrass_height_1 A B :=
  Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))

private lemma scaled_index_le_inverse {J j₀ g d : ℝ} (blo_104 : 0 ≤ J) (hJ₀ : J < j₀) (hg : 0 < g)
    (hd : g * (j₀ + 1) ≤ d) : 1 / d * J ≤ 1 / g := by
  have hd₀ : 0 < d := lt_of_lt_of_le (mul_pos hg (by linarith)) hd
  rw [one_div_mul_eq_div, div_le_div_iff₀ hd₀ hg, one_mul]
  calc J * g ≤ (j₀ + 1) * g := mul_le_mul_of_nonneg_right (by linarith) hg.le
    _ = g * (j₀ + 1) := mul_comm _ _
    _ ≤ d := hd

private lemma weierstrass_prime_pos (H : ℕ) : 0 < weierstrass_prime_bound_1 H := by
  unfold weierstrass_prime_bound_1
  positivity

public theorem logarithmic_prime_estimate : weierstrass_prime_uniformity := by
  intro K h_loc_693 h_le_527
  obtain ⟨hc, h_loc_16619⟩ := h_loc_693
  have hL : (0 : ℝ) < (weierstrass_threshold : ℝ) := one_div_pos.mp hc
  have h_le_986 : weierstrass_threshold ≤ weierstrass_search_bound K := le_max_left _ _
  have h_loc_22387 : weierstrass_prime_bound_1 (weierstrass_count_bound_1 K) * (weierstrass_count_bound_1 K + 1) ≤ weierstrass_search_bound K :=
    le_max_right weierstrass_threshold (curve_search_threshold K)
  have h_loc_11270 : (weierstrass_threshold : ℝ) ≤ (weierstrass_search_bound K : ℝ) := by exact_mod_cast h_le_986
  have h_loc_15305 : (weierstrass_prime_bound_1 (weierstrass_count_bound_1 K) : ℝ) * ((weierstrass_count_bound_1 K : ℝ) + 1) ≤
      (weierstrass_search_bound K : ℝ) := by exact_mod_cast h_loc_22387
  have hD : (0 : ℝ) < (weierstrass_search_bound K : ℝ) := hL.trans_le h_loc_11270
  have hg : (0 : ℝ) < (weierstrass_prime_bound_1 (weierstrass_count_bound_1 K) : ℝ) := by
    exact_mod_cast weierstrass_prime_pos (weierstrass_count_bound_1 K)
  unfold weierstrass_scale
  refine ⟨one_div_pos.mpr hD, fun A B hΔ h_loc_10644 P hP ↦ ?_⟩
  have blo_104 := weierstrass_height_nonneg A B
  by_cases h_loc_15676 : (weierstrass_count_bound_1 K : ℝ) ≤ weierstrass_height_1 A B
  · calc 1 / (weierstrass_search_bound K : ℝ) * weierstrass_height_1 A B ≤ 1 / (weierstrass_threshold : ℝ) * weierstrass_height_1 A B :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hL h_loc_11270) blo_104
      _ ≤ binary_map_height P := h_loc_16619 A B hΔ h_loc_10644 h_loc_15676 P hP
  · rw [not_le] at h_loc_15676
    exact (scaled_index_le_inverse blo_104 h_loc_15676 hg h_loc_15305).trans
      (h_le_527 A B hΔ (weierstrass_count_bound_1 K) h_loc_15676.le P hP)

end Corollaries_1
