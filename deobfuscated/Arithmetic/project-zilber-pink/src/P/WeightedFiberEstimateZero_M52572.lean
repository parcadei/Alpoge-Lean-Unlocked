module
public import P.UltrafilterGaloisBounds_M67883
public import P.FiniteWeightedFiberBound_M12591
public import P.LargeParameterBoundAdd_M25209
public import P.FiltrationSumProjection_M65838
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.GeneratedAlgebraOfIdealBounds_M44901

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.FiltrationBreakpoints.ArithmeticVolume_4
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem projection_sum_character_eq_zero (w : FlatUltrafilterModel L) {ι : Type} (s : Finset ι) (x : ι → w.W.M.F)
    (hx : ∀ i ∈ s, (x i).mul_volume_ball_le_lintegral_of_circle_average = 0) : (prime_power_fiber_scaling_finset_sum s x).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  have h0 : (0 : w.W.M.F).mul_volume_ball_le_lintegral_of_circle_average = 0 := (Ext.IsRat.exists_bounded_local_ideal_expansion : w.IsRat 0 0 0).mean
  have key : ∀ l : List ι, (∀ i ∈ l, (x i).mul_volume_ball_le_lintegral_of_circle_average = 0) → ((l.map x).foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro hl
      simp only [List.map_cons, List.foldr_cons]
      rw [Mri_100.filtration_sum_projection, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hx i (Finset.mem_toList.1 hi)

theorem weighted_fiber_estimate_zero_1 (w : FlatUltrafilterModel L) {R B e : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.WeightedFiberEstimate (0 : w.W.M.F) R B e :=
  ⟨0, (Ext.IsRat.exists_bounded_local_ideal_expansion : w.IsRat 0 0 0).mono hR hB, by simpa using he⟩

theorem finite_family_ultrafilter_estimate (w : FlatUltrafilterModel L) {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (ω : indexed_polynomial_family_parameter_condition) (hω : w.GeneratedFunctionAlgebra ω) {X β R₀ B₀ e₀ : ℝ} (hX : 100 ≤ X) (hβ : 1 ≤ β)
    (hR₀ : 1 ≤ R₀) (h_le_4968 : R₀ ≤ X) (hNX : (N : ℝ) ≤ X) (h_mem_828 : (Fintype.card w.D : ℝ) ≤ X)
    (h_subset_83 : w.extension_set_of_finset ≤ X) (he₀ : 0 < e₀) (h_le_2209 : e₀ ≤ 1) (h_le_3132 : e₀⁻¹ ≤ X) (hB₀ : 0 ≤ B₀)
    (h_le_7499 : B₀ ≤ β * X ^ 8) (hΛ : β * X ^ 20 ≤ ω.Λ) (hx0 : ∀ i ∈ s, (x i).mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hx : ∀ i ∈ s, w.WeightedFiberEstimate (x i) R₀ B₀ e₀) :
    w.WeightedFiberEstimate (prime_power_fiber_scaling_finset_sum s x) (X ^ 3) (β * X ^ 10) (20 * N * e₀) := by
  have h_loc_24386 : 0 ≤ X := by linarith
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hc1 : 1 ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans w.card_domain_le_bound
  have hc0 : 0 ≤ w.extension_set_of_finset := by linarith
  set S : ℝ := N * (R₀ + 2) with h_loc_17124
  have hS0 : 0 ≤ S := by positivity
  have hS : S ≤ 2 * X ^ 2 := by
    have : S ≤ X * (X + 2) := mul_le_mul hNX (by linarith) (by linarith) h_loc_24386
    nlinarith [mul_nonneg h_loc_24386 (show 0 ≤ X - 2 by linarith)]
  have tan_101 : 0 ≤ 2 * S / e₀ := by positivity
  have hq : 2 * S / e₀ ≤ X ^ 4 := by
    rw [div_eq_mul_inv]
    have : 2 * S * e₀⁻¹ ≤ (4 * X ^ 2) * X := mul_le_mul (by linarith) h_le_3132 (by positivity) (by positivity)
    have h3 : 0 ≤ X ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ X by linarith) h3]
  have h_loc_21703 : Real.log (2 * S / e₀) ≤ X ^ 4 := (Real.log_le_self tan_101).trans hq
  have height_bound_prod : w.extension_set_of_finset * N * S ≤ X * X * (2 * X ^ 2) :=
    mul_le_mul (mul_le_mul h_subset_83 hNX lie_103 h_loc_24386) hS hS0 (by positivity)
  have h_loc_5629 : w.extension_set_of_finset * N * S * Real.log (2 * S / e₀) ≤ X * X * (2 * X ^ 2) * X ^ 4 :=
    (mul_le_mul_of_nonneg_left h_loc_21703 (by positivity)).trans
      (mul_le_mul_of_nonneg_right height_bound_prod (by positivity))
  have hNB : (N : ℝ) * B₀ ≤ X * (β * X ^ 8) := mul_le_mul hNX h_le_7499 hB₀ h_loc_24386
  have h_le_2397 : X ^ 8 ≤ X ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_7290 : X ^ 9 ≤ β * X ^ 9 := le_mul_of_one_le_left (by positivity) hβ
  have h_le_3712 : N * B₀ + w.extension_set_of_finset * N * S * Real.log (2 * S / e₀) ≤ β * X ^ 10 := by
    have e1 : X * (β * X ^ 8) = β * X ^ 9 := by ring
    have e2 : X * X * (2 * X ^ 2) * X ^ 4 = 2 * X ^ 8 := by ring
    have spe_100 : β * X ^ 10 = X * (β * X ^ 9) := by ring
    rw [spe_100]
    rw [e1] at hNB
    rw [e2] at h_loc_5629
    have hp : 0 ≤ β * X ^ 9 := by positivity
    have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_right (show (99 : ℝ) ≤ X - 1 by linarith) hp
    have mul_106 : 2 * X ^ 8 ≤ 99 * (β * X ^ 9) := by linarith
    nlinarith
  have hS2 : 2 * S ≤ X ^ 3 := by
    have h2 : 0 ≤ X ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ X by linarith) h2]
  have size_le_theta_pow : (N : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ lie_103 hNX 3
  have h_lt_382 : (16 : ℝ) ≤ X ^ 4 := by
    have := le_self_pow₀ (show (1 : ℝ) ≤ X by linarith) (show 4 ≠ 0 by norm_num)
    linarith
  have h_loc_20888 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.extension_set_of_finset * N * S * Real.log (2 * S / e₀))) /
      1 ^ 3 ≤ ω.Λ := by
    rw [one_pow, div_one]
    have a1 : 8 * S * N ^ 3 * (N * B₀ + w.extension_set_of_finset * N * S * Real.log (2 * S / e₀)) ≤
        8 * S * N ^ 3 * (β * X ^ 10) := mul_le_mul_of_nonneg_left h_le_3712 (by positivity)
    have a2 : 8 * S * N ^ 3 * (β * X ^ 10) ≤ 8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10) := by
      have : 8 * S * (N : ℝ) ^ 3 ≤ 8 * (2 * X ^ 2) * X ^ 3 :=
        mul_le_mul (by linarith) size_le_theta_pow (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have a3 : (Fintype.card w.D : ℝ) * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) ≤
        X * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) := mul_le_mul_of_nonneg_right h_mem_828 (by positivity)
    have le_one_sub_inv_mul : X * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) ≤ β * X ^ 20 := by
      have finite_prime_condition_of_max_valuation_diff : X * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) = β * (16 * X ^ 16) := by ring
      have integral_polynomial_hypothesis_of_aux_conditions : β * X ^ 20 = β * (X ^ 4 * X ^ 16) := by ring
      rw [finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_lt_382 (by positivity)) (by linarith)
    calc _ ≤ (Fintype.card w.D : ℝ) * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) :=
          mul_le_mul_of_nonneg_left (a1.trans a2) (by positivity)
      _ ≤ _ := a3.trans le_one_sub_inv_mul
      _ ≤ _ := hΛ
  obtain ⟨h, -⟩ := w.finite_weighted_fiber_bound s hs hN x (fun _ => 1) ω hω hx0 hx (fun _ _ => le_rfl) hR₀ hB₀ he₀ h_le_2209
    one_pos h_loc_17124 h_loc_20888
  simp only [one_smul] at h
  exact FlatUltrafilterModel.WeightedFiberEstimate.mono w h hS2 h_le_3712 le_rfl

end com_125.Field.Quantitative_1.subspace_bound_condition.FiltrationBreakpoints.ArithmeticVolume_4

namespace com_125.Field.Quantitative_1.subspace_bound_condition.FiltrationBreakpoints
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_comparison_scale_threshold (cH c₂ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : FlatUltrafilterModel L) (sc sc₂ : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (cF : ℕ)
    {ι : Type} [Fintype ι] (x : ι → (L ≃ₐ[ℚ] L) → w.W.M.F), w.ball_scale_condition c sc g → ultrascale_ball_condition_1 w sc sc₂ g c₂ cF →
    (Fintype.card ι : ℝ) ≤ sc.T ^ 4 →
    (∀ i τ', x i τ' = 0 ∨ (mem_polar_cone_1 (x i τ') ∧
      w.WeightedFiberEstimate (x i τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) (sc₂.T ^ (c₂ + 10))⁻¹)) →
    w.WeightedFiberEstimate (prime_power_fiber_scaling_finset_sum Finset.univ fun i => prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => x i τ') (sc.T ^ c) (g.β * sc.T ^ c)
      (sc.T ^ 20)⁻¹ := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 30 * cH + 30 * c₂ + 301 := ⟨_, rfl⟩
  refine ⟨60 * M, fun c hc w sc sc₂ g cF ι _ x hR hI hcard hx => ?_⟩
  set T : ℝ := sc.T with h_arg_14208
  have hT : 100 ≤ T := sc.hundred_le_thirtieth_power
  have pol_110 : 1 ≤ T := by linarith
  have adj_101 : 0 < T := by linarith
  have hc1 : 1 ≤ c := by omega
  have polynomial_relation_iff : sc₂.T = T ^ 30 := hI.1.2.2.2.2
  have h_le_8613 : T ^ c ≤ g.β := hR.2.1.2.2.1
  have hβ : 1 ≤ g.β := (one_le_pow₀ pol_110).trans h_le_8613
  have h_le_3902 : (g.β * T) ^ c ≤ sc.ω.Λ := hR.2.1.2.2.2.2.1
  have hω : w.GeneratedFunctionAlgebra sc.ω := FlatUltrafilterModel.parameter_size_condition.generated_algebra_of_ideal_bounds w hR.2.2.1
  have h_le_7833 : w.extension_set_of_finset ^ 10 ≤ T := hR.2.2.2
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have h_loc_9540 : 1 ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans w.card_domain_le_bound
  have h_loc_6340 : w.extension_set_of_finset ≤ T := (le_self_pow₀ h_loc_9540 (by norm_num)).trans h_le_7833
  have h_loc_24193 : (Fintype.card w.D : ℝ) ≤ T := w.card_domain_le_bound.trans h_loc_6340
  have h_loc_15676 : ∀ k ≤ c, g.β * T ^ k ≤ sc.ω.Λ := by
    intro k hk
    have p1 : T ^ k ≤ T ^ c := pow_le_pow_right₀ pol_110 hk
    have p2 : g.β ≤ g.β ^ c := le_self_pow₀ hβ (by omega)
    calc g.β * T ^ k ≤ g.β ^ c * T ^ c := mul_le_mul p2 p1 (by positivity) (by positivity)
      _ = (g.β * T) ^ c := (mul_pow _ _ _).symm
      _ ≤ _ := h_le_3902
  obtain ⟨X₁, h_arg_2551⟩ : ∃ X : ℝ, X = T ^ M := ⟨_, rfl⟩
  have h_le_4612 : T ≤ X₁ := by rw [h_arg_2551]; exact le_self_pow₀ pol_110 (by omega)
  have hX₁ : 100 ≤ X₁ := hT.trans h_le_4612
  have h_le_6350 : ∀ k ≤ M, T ^ k ≤ X₁ := fun k hk => h_arg_2551 ▸ pow_le_pow_right₀ pol_110 hk
  have h_loc_22745 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [w.card_eq_finrank_1, ← IsGalois.card_aut_eq_finrank ℚ L, Nat.card_eq_fintype_card]
  obtain ⟨N₁, hN₁⟩ : ∃ N : ℕ, N = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  have h_loc_9713 : (N₁ : ℝ) ≤ T := by rw [hN₁, h_loc_22745]; exact h_loc_24193
  have h_le_5962 : 1 ≤ N₁ := by rw [hN₁]; exact Fintype.card_pos
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 30 * (c₂ + 10) := ⟨_, rfl⟩
  have h_loc_6276 : (sc₂.T ^ (c₂ + 10))⁻¹ = (T ^ K)⁻¹ := by rw [polynomial_relation_iff, ← pow_mul, hK]
  have hTK : (1 : ℝ) ≤ T ^ K := one_le_pow₀ pol_110
  have he₀ : 0 < (sc₂.T ^ (c₂ + 10))⁻¹ := by rw [h_loc_6276]; positivity
  have h_le_2209 : (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 1 := by rw [h_loc_6276]; exact inv_le_one_of_one_le₀ hTK
  have h_le_3132 : ((sc₂.T ^ (c₂ + 10))⁻¹)⁻¹ ≤ X₁ := by rw [h_loc_6276, inv_inv]; exact h_le_6350 K (by omega)
  have h_loc_22446 : sc₂.T ^ cH = T ^ (30 * cH) := by rw [polynomial_relation_iff, ← pow_mul]
  have hR₀ : 1 ≤ sc₂.T ^ cH := by rw [h_loc_22446]; exact one_le_pow₀ pol_110
  have h_le_4968 : sc₂.T ^ cH ≤ X₁ := by rw [h_loc_22446]; exact h_le_6350 _ (by omega)
  have h_le_7499 : g.β * sc₂.T ^ cH ≤ g.β * X₁ ^ 8 :=
    mul_le_mul_of_nonneg_left (h_le_4968.trans (le_self_pow₀ (by linarith) (by norm_num))) (by linarith)
  have h_cont_51 : g.β * X₁ ^ 20 ≤ sc.ω.Λ := by rw [h_arg_2551, ← pow_mul]; exact h_loc_15676 _ (by omega)
  have h_loc_13044 : 0 ≤ g.β * sc₂.T ^ cH := mul_nonneg (by linarith) (by linarith)
  have combine_arithmetic_bounds : ∀ i, w.WeightedFiberEstimate (prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => x i τ') (X₁ ^ 3) (g.β * X₁ ^ 10)
      (20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹) ∧ (prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => x i τ').mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    intro i
    have hm : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (x i τ').mul_volume_ball_le_lintegral_of_circle_average = 0 := by
      intro τ' _
      rcases hx i τ' with h0 | ⟨hN, -⟩
      · rw [h0]; exact (Ext.IsRat.exists_bounded_local_ideal_expansion : w.IsRat 0 0 0).mean
      · exact polar_projection_eq_zero hN
    have ha : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        w.WeightedFiberEstimate (x i τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) (sc₂.T ^ (c₂ + 10))⁻¹ := by
      intro τ' _
      rcases hx i τ' with h0 | ⟨-, h⟩
      · rw [h0]; exact ArithmeticVolume_4.weighted_fiber_estimate_zero_1 w (by linarith) h_loc_13044 he₀.le
      · exact h
    exact ⟨ArithmeticVolume_4.finite_family_ultrafilter_estimate w Finset.univ (N := N₁) (Finset.card_univ.trans hN₁.symm).le h_le_5962 (fun τ' => x i τ') sc.ω hω
      hX₁ hβ hR₀ h_le_4968 (h_loc_9713.trans h_le_4612) (h_loc_24193.trans h_le_4612) (h_loc_6340.trans h_le_4612) he₀ h_le_2209 h_le_3132 h_loc_13044 h_le_7499 h_cont_51 hm ha,
      ArithmeticVolume_4.projection_sum_character_eq_zero w _ _ hm⟩
  obtain ⟨X₂, h_arg_245⟩ : ∃ X : ℝ, X = X₁ ^ 3 := ⟨_, rfl⟩
  have h_le_1846 : 1 ≤ X₁ := by linarith
  have h_le_8699 : X₁ ≤ X₂ := by rw [h_arg_245]; exact le_self_pow₀ h_le_1846 (by norm_num)
  have hX₂ : 100 ≤ X₂ := hX₁.trans h_le_8699
  have h_loc_5517 : X₂ = T ^ (M * 3) := by rw [h_arg_245, h_arg_2551, ← pow_mul]
  obtain ⟨N₂, h_arg_10103⟩ : ∃ N : ℕ, N = Fintype.card ι + 1 := ⟨_, rfl⟩
  have h_loc_6128 : (N₂ : ℝ) ≤ 2 * T ^ 4 := by
    rw [h_arg_10103]; push_cast
    have : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ pol_110
    linarith
  have h_loc_13665 : (N₂ : ℝ) ≤ X₂ := by
    have p1 : 2 * T ^ 4 ≤ T * T ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have p2 : T * T ^ 4 = T ^ 5 := by ring
    have projection_eq_of_bracket_eq_zero : T ^ 5 ≤ T ^ (M * 3) := pow_le_pow_right₀ pol_110 (by omega)
    rw [h_loc_5517]; linarith
  have h_loc_13880 : 1 ≤ X₁ ^ 3 := one_le_pow₀ h_le_1846
  have h_le_6587 : (1 : ℝ) ≤ 20 * N₁ := by
    have : (1 : ℝ) ≤ N₁ := by exact_mod_cast h_le_5962
    linarith
  have h_loc_21617 : 0 < 20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹ := by positivity
  have h_le_3286 : 20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 1 := by
    rw [h_loc_6276]
    have p1 : (20 : ℝ) * N₁ ≤ T ^ 2 := by nlinarith
    have p2 : T ^ 2 ≤ T ^ K := pow_le_pow_right₀ pol_110 (by omega)
    have projection_eq_of_bracket_eq_zero : (0 : ℝ) < T ^ K := by positivity
    rw [← div_eq_mul_inv, div_le_one projection_eq_of_bracket_eq_zero]
    linarith
  have h_le_4446 : (20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹)⁻¹ ≤ X₂ := by
    have p1 : (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹ := le_mul_of_one_le_left he₀.le h_le_6587
    exact ((inv_anti₀ he₀ p1).trans h_le_3132).trans h_le_8699
  have h_le_1448 : 0 ≤ g.β * X₁ ^ 10 := mul_nonneg (by linarith) (by positivity)
  have h_le_1604 : g.β * X₁ ^ 10 ≤ g.β * X₂ ^ 8 := by
    rw [h_arg_245, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_1846 (by norm_num)) (by linarith)
  have h_le_6791 : g.β * X₂ ^ 20 ≤ sc.ω.Λ := by rw [h_loc_5517, ← pow_mul]; exact h_loc_15676 _ (by omega)
  have hout := ArithmeticVolume_4.finite_family_ultrafilter_estimate w Finset.univ (N := N₂) (by rw [Finset.card_univ]; omega) (by omega)
    (fun i => prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => x i τ') sc.ω hω hX₂ hβ h_loc_13880 h_arg_245.ge h_loc_13665
    (h_loc_24193.trans (h_le_4612.trans h_le_8699)) (h_loc_6340.trans (h_le_4612.trans h_le_8699)) h_loc_21617 h_le_3286 h_le_4446 h_le_1448 h_le_1604 h_le_6791
    (fun i _ => (combine_arithmetic_bounds i).2) (fun i _ => (combine_arithmetic_bounds i).1)
  have h_loc_19073 : X₂ ^ 3 ≤ T ^ c := by rw [h_loc_5517, ← pow_mul]; exact pow_le_pow_right₀ pol_110 (by omega)
  have h_le_7042 : g.β * X₂ ^ 10 ≤ g.β * T ^ c := by
    rw [h_loc_5517, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by omega)) (by linarith)
  have hA : 400 * (N₂ : ℝ) * N₁ * T ^ 20 ≤ T ^ K := by
    have p1 : (N₂ : ℝ) * N₁ ≤ 2 * T ^ 4 * T := mul_le_mul h_loc_6128 h_loc_9713 (by positivity) (by positivity)
    have p2 : (800 : ℝ) ≤ T ^ 2 := by nlinarith
    have projection_eq_of_bracket_eq_zero : T ^ 27 ≤ T ^ K := pow_le_pow_right₀ pol_110 (by omega)
    calc 400 * (N₂ : ℝ) * N₁ * T ^ 20 = 400 * ((N₂ : ℝ) * N₁) * T ^ 20 := by ring
      _ ≤ 400 * (2 * T ^ 4 * T) * T ^ 20 := by gcongr
      _ = 800 * T ^ 25 := by ring
      _ ≤ T ^ 2 * T ^ 25 := by gcongr
      _ = T ^ 27 := by ring
      _ ≤ T ^ K := projection_eq_of_bracket_eq_zero
  have h_le_6141 : 20 * (N₂ : ℝ) * (20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹) ≤ (T ^ 20)⁻¹ := by
    rw [h_loc_6276, show 20 * (N₂ : ℝ) * (20 * N₁ * (T ^ K)⁻¹) = 400 * N₂ * N₁ / T ^ K by ring, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact FlatUltrafilterModel.WeightedFiberEstimate.mono w hout h_loc_19073 h_le_7042 h_le_6141

end com_125.Field.Quantitative_1.subspace_bound_condition.FiltrationBreakpoints
