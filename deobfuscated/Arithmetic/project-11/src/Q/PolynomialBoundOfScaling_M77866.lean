module
public import Q.WeightedTotalDegreeOne_M28478
public import Q.WeightAddDegreeLe_M28248
public import Q.IndicatorDecompositionRank_M54146

@[expose] public section

noncomputable section
namespace MultivariatePolynomial_2
open MvPolynomial
open scoped Polynomial ENNReal

theorem polynomial_bound_of_scaling (l M : ℕ) : ∃ D : ℕ, ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, MatrixNormScaling w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → weighted_polynomial_relation_1 w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ weighted_polynomial_relation_1 w D H ∧
        ∀ τ, IndicatorDecomposition rk τ → Pai_100 T τ → le_support_weight w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    refine ⟨0, fun {σ α k} _ _ {w rk T} hT P N s hP hl hN hs hM => ⟨1, one_ne_zero, ?_, ?_⟩⟩
    · simpa using weighted_polynomial_relation_1.C (w := w) 0 (1 : k)
    · intro τ _ _ h
      exfalso
      have h0 : ({v | rk v < 0} : Set σ) = ∅ := by simp
      rw [h0, supported_empty, Algebra.mem_bot] at hl
      obtain ⟨c, rfl⟩ := hl
      rw [AlgHom.commutes] at h
      have hc : c ≠ 0 := by rintro rfl; simp at hP
      have := h 0 (by simp [mem_support_iff, hc])
      simp at this
      omega
  | succ l ih =>
    obtain ⟨D, hD⟩ := ih (8 * (2 * M + 1) ^ 2)
    refine ⟨2 * M + D, fun {σ α k} _ _ {w rk T} hT P N s hP hl hN hs hM => ?_⟩
    obtain ⟨H, U, P₁, r, hH, h_loc_4279, h_loc_16544, h_subset_144, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [h_loc_16544, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at h_loc_16544; exact hP h_loc_16544
    have hN₁ := hN.integral_condition_of_dvd hP hd
    have hl₁ := mem_supported_of_dvd hl hP hd
    obtain ⟨Q, hPQ, h_loc_7919, hQl, hQ⟩ := exists_coprime_singular_locus_bound (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hs' : 0 < s - (s - 1) / 2 := by omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) := by
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, h_loc_10868, h_mem_710, hs'', h_loc_9784, h_arg_7993⟩ :=
      elim hT.weight_pos_1 hT.index_eq_of_minor_eq hP₁ hPQ hl₁ hQl hN₁ h_loc_7919 hs' hM'
    obtain ⟨H', h_le_7456, h_loc_9231, h_arg_12584⟩ := hD hT R N' s' hR h_loc_10868 h_mem_710 hs'' h_loc_9784
    refine ⟨H * H', mul_ne_zero hH h_le_7456, h_loc_4279.mul h_loc_9231, fun τ ht hc h => ?_⟩
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := h_subset_144
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [h_loc_16544, map_mul] at h
      have h₁ := h.cancel_nonzero_differentiable_factor hU
      rw [h_arg_12584 τ ht hc (h_arg_7993 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end MultivariatePolynomial_2
