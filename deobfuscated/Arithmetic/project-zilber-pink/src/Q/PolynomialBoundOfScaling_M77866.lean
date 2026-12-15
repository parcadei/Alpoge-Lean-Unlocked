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
    refine ⟨0, ?_⟩
    intro σ α k _ _ w rk T _ P N s hP hl _ hs _
    refine ⟨1, one_ne_zero, by rw [← C_1]; exact weighted_polynomial_relation_1.C 0 1, fun τ _ _ has_independent_restrictions => ?_⟩
    simp only [Nat.not_lt_zero, Set.ofPred_false, supported_empty] at hl
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hl
    rw [AlgHom.commutes, algebraMap_eq] at has_independent_restrictions
    have := has_independent_restrictions 0 (by simpa using hP)
    simp at this
    omega
  | succ l ih =>
    obtain ⟨D₁, h_le_6526⟩ := ih (8 * (2 * M + 1) ^ 2)
    refine ⟨2 * M + D₁, ?_⟩
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    obtain ⟨H₀, U, P₁, r, h_loc_107, h_arg_12634, rfl, hU, hsq⟩ := split w hP hN hs hM
    have hP₁ : P₁ ≠ 0 := right_ne_zero_of_mul hP
    have hN₁ : weighted_polynomial_relation_1 w N P₁ := hN.integral_condition_of_dvd hP (dvd_mul_left P₁ U)
    have hl₁ := mem_supported_of_dvd hl hP (dvd_mul_left P₁ U)
    obtain ⟨Q, hPQ, h_loc_7919, hQl, hQ⟩ := exists_coprime_singular_locus_bound (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      fun F a hF ha => by have := hsq F a hF ha; omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) :=
      hM.trans (by rw [mul_assoc, mul_left_comm]; exact Nat.mul_le_mul_left M (by omega))
    obtain ⟨R, N', s', hR, h_loc_10868, h_mem_710, hs', hN', h_le_6186⟩ :=
      elim hT.weight_pos_1 hT.index_eq_of_minor_eq hP₁ hPQ hl₁ hQl hN₁ h_loc_7919 (by omega) hM'
    obtain ⟨H₁, hH₁, h_arg_13381, h_arg_2072⟩ := h_le_6526 hT R N' s' hR h_loc_10868 h_mem_710 hs' hN'
    refine ⟨H₀ * H₁, mul_ne_zero h_loc_107 hH₁, h_arg_12634.mul h_arg_13381, fun τ hτ hc has_independent_restrictions => ?_⟩
    rw [map_mul, map_mul]
    by_cases h0 : constantCoeff (τ H₀) = 0
    · rw [h0, zero_mul]
    have hd := map_dvd constantCoeff (map_dvd τ hU)
    rw [map_pow, map_pow] at hd
    have h_loc_11818 := le_support_weight.cancel_nonzero_differentiable_factor (by rwa [map_mul] at has_independent_restrictions) fun h => h0 <|
      eq_zero_of_pow_eq_zero (by rwa [h, zero_dvd_iff] at hd)
    rw [h_arg_2072 τ hτ hc (h_le_6186 τ hτ (h_loc_11818.mono (Nat.sub_le _ _)) (hQ τ hc s h_loc_11818)), mul_zero]
end MultivariatePolynomial_2
