module
public import P.GeneratedAlgebraOfIdealBounds_M44901
public import P.FiltrationScaleEstimate_M66152

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125.Field.Quantitative_1.GaloisOrbit_4

theorem galois_prime_bound {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)
    (ω : indexed_polynomial_family_parameter_condition) {period_representation_condition_1 m : ℕ} {T η : ℝ} {K prime_bound_condition_1 h_le_4317 TorsionUniformization_1 W h_arg_14510 : ℕ} (hT : 200 ≤ T) (hA1 : 1 ≤ prime_bound_condition_1)
    (hAB : 4 * (prime_bound_condition_1 + 1) ≤ h_le_4317) (h_le_1240 : prime_bound_condition_1 ≤ h_arg_14510) (hBg : 1 ≤ TorsionUniformization_1) (hm : 1 ≤ m)
    (h_loc_12752 : ω.BoundedFiltration period_representation_condition_1 (2 * period_representation_condition_1)) (h_loc_25213 : ((2 * m : ℕ) : ℝ) * Real.log (2 * (period_representation_condition_1 : ℝ)) ≤ T)
    (h_loc_12726 : Real.log (2 * (period_representation_condition_1 : ℝ)) ≤ T) (hΛ : T ^ ((TorsionUniformization_1 + prime_bound_condition_1) * 20) ≤ ω.Λ) (hlt_103 : 0 < η)
    (h_le_900 : η ≤ 1 / 50) (h_le_363 : (K : ℝ) ≤ T) (h_le_6527 : Real.exp (K * η) ≤ T) (hYW : T ^ W ≤ (period_representation_condition_1 : ℝ))
    (h_le_3920 : T ^ W ≤ ω.Λ) (h_loc_5707 : w.parameter_size_condition ω period_representation_condition_1 (T ^ h_arg_14510)⁻¹) (extension_size_le : w.extension_set_of_finset ^ 10 ≤ T) :
    ∃ (sc sc₁ : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), sc.ω = ω ∧ sc.n = 2 * m ∧ sc.T = T ∧ sc.e = (T ^ prime_bound_condition_1)⁻¹ ∧
      sc.τ = (T ^ h_le_4317)⁻¹ ∧ sc.G = T ^ TorsionUniformization_1 ∧ sc.lo = period_representation_condition_1 ∧ sc.Y = 2 * period_representation_condition_1 ∧
      sc₁.ω = ω ∧ sc₁.n = 1 ∧ sc₁.T = T ∧ sc₁.e = (T ^ prime_bound_condition_1)⁻¹ ∧ sc₁.τ = (T ^ h_le_4317)⁻¹ ∧ sc₁.G = T ^ TorsionUniformization_1 ∧
      sc₁.lo = period_representation_condition_1 ∧ sc₁.Y = 2 * period_representation_condition_1 ∧ g.β = T ^ h_le_4317 ∧ g.η = η ∧ g.K = K ∧
      (∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ h_le_4317 → (T ^ h_le_4317 * T₀) ^ j ≤ T ^ W →
        (T ^ h_arg_14510)⁻¹ ≤ (T₀ ^ j)⁻¹ → w.finite_ball_scale_bound j sc g T₀) ∧
      ∀ j : ℕ, j ≤ prime_bound_condition_1 → (T ^ h_le_4317 * T) ^ j ≤ T ^ W → w.ball_scale_condition j sc g := by
  have pol_110 : 1 ≤ T := by linarith
  have adj_101 : 0 < T := by linarith
  have h_le_3913 : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ pol_110 h
  have h_loc_18580 : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos adj_101 n
  have h_le_4291 : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by have := h_le_3913 1 n h; rwa [pow_one] at this
  have hle_120 : T ≤ T ^ TorsionUniformization_1 := h_le_4291 TorsionUniformization_1 hBg
  have h_loc_6344 : (T ^ prime_bound_condition_1)⁻¹ ≤ 1 / T := by rw [one_div]; exact inv_anti₀ adj_101 (h_le_4291 prime_bound_condition_1 hA1)
  have h_le_2088 : (T ^ h_le_4317)⁻¹ ≤ ((T ^ prime_bound_condition_1)⁻¹ / T) ^ 4 := by
    rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
    exact inv_anti₀ (h_loc_18580 _) (h_le_3913 _ _ (by omega))
  have h_le_1289 : (T ^ TorsionUniformization_1 / (T ^ prime_bound_condition_1)⁻¹) ^ 20 ≤ ω.Λ := by
    rw [div_inv_eq_mul, ← pow_add, ← pow_mul]; exact hΛ
  obtain ⟨sc, h_arg_14006, h_loc_15877, h_loc_24336, h_le_574, h_arg_8192, h_loc_9310, h_arg_5040, h_arg_8166⟩ := filtration_scale_estimate ω h_loc_12752 (by omega)
    h_loc_25213 (by linarith) hle_120 (inv_pos.2 (h_loc_18580 prime_bound_condition_1)) h_loc_6344 (inv_pos.2 (h_loc_18580 h_le_4317)) h_le_2088 h_le_1289
  obtain ⟨sc₁, h_loc_14336, h_loc_17953, h_loc_24037, h_loc_7839, h_arg_2089, h_le_5345, h_arg_6609, h_loc_18984⟩ := filtration_scale_estimate ω h_loc_12752 le_rfl
    (by rw [Nat.cast_one, one_mul]; exact h_loc_12726) (by linarith) hle_120 (inv_pos.2 (h_loc_18580 prime_bound_condition_1)) h_loc_6344
    (inv_pos.2 (h_loc_18580 h_le_4317)) h_le_2088 h_le_1289
  obtain ⟨g, h_lt_389, h_mem_1242, h_loc_8429⟩ : ∃ g : FiniteSetWithZeroAndFinset, g.β = T ^ h_le_4317 ∧ g.η = η ∧ g.K = K :=
    ⟨⟨T ^ h_le_4317, η, K, h_loc_18580 h_le_4317, hlt_103, h_le_900⟩, rfl, rfl, rfl⟩
  have h_le_1680 : ∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ h_le_4317 → (T ^ h_le_4317 * T₀) ^ j ≤ T ^ W →
      (T ^ h_arg_14510)⁻¹ ≤ (T₀ ^ j)⁻¹ → w.finite_ball_scale_bound j sc g T₀ := fun j T₀ h1 h2 h3 h4 => by
    have h_loc_3150 := FlatUltrafilterModel.parameter_size_condition.mono w h4 h_loc_5707
    refine ⟨?_, ?_, extension_size_le.trans h1⟩
    · unfold AdmissibleScale
      rw [h_loc_8429, h_mem_1242, h_lt_389, h_arg_5040, h_arg_14006, h_arg_8166, Nat.floor_natCast]
      exact ⟨h_le_363.trans h1, h_le_6527.trans h1, h2, h3.trans hYW, h3.trans h_le_3920, rfl, h_loc_3150.1, le_rfl⟩
    · rw [h_arg_14006, h_arg_5040, Nat.floor_natCast]; exact h_loc_3150
  refine ⟨sc, sc₁, g, h_arg_14006, h_loc_15877, h_loc_24336, h_le_574, h_arg_8192, h_loc_9310, h_arg_5040, h_arg_8166, h_loc_14336, h_loc_17953, h_loc_24037, h_loc_7839, h_arg_2089, h_le_5345,
    h_arg_6609, h_loc_18984, h_lt_389, h_mem_1242, h_loc_8429, h_le_1680, fun j hj h3 => ?_⟩
  have hwl : w.finite_ball_scale_bound j sc g sc.T := by
    rw [h_loc_24336]
    exact h_le_1680 j T le_rfl (h_le_3913 _ _ (by omega)) h3 (inv_anti₀ (h_loc_18580 j) (h_le_3913 _ _ (by omega)))
  refine ⟨⟨⟨?_, ?_⟩, hwl.1⟩, hwl⟩
  · rw [h_le_574, h_loc_24336]; exact inv_anti₀ (h_loc_18580 j) (h_le_3913 _ _ hj)
  · rw [h_lt_389, h_arg_8192]

end com_125.Field.Quantitative_1.GaloisOrbit_4
