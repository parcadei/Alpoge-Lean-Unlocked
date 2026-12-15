module
public import P.ExistsBallMeasureThreshold_M34093
public import P.ExistsGaloisMeasureConstants_M44766
public import P.PlaceCoordinateIndexInjective_M53654
public import P.PlaceCoordinateIndexInjective_M52078
public import P.PolarConeFinsetSum_M35748
public import P.SevenLeScale_M02033

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_power_product_le {β T : ℝ} (hT : 100 ≤ T) (hβ : T ^ 39 ≤ β) :
    16 * 5 * Real.log (β * T ^ 61) ≤ 200 * Real.log (β * T) := by
  have adj_101 : 0 < T := by linarith
  have h_ne_zero_1056 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have h_loc_4601 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have h_loc_18377 : 39 * Real.log T ≤ Real.log β := by
    have := Real.log_le_log (by positivity) hβ
    rwa [Real.log_pow] at this
  rw [Real.log_mul h_ne_zero_1056.ne' (by positivity), Real.log_mul h_ne_zero_1056.ne' adj_101.ne', Real.log_pow]
  push_cast
  linarith

theorem scaled_inverse_power_le {β T k n : ℝ} (hT : 100 ≤ T) (hβ : 0 ≤ β) (matrix_comparison_of_local_data : 0 ≤ k) (hk : k ≤ T) (form_nonneg_of_mem : 0 ≤ n)
    (hn : n ≤ T) : k * (n * (β * (T ^ 50)⁻¹)) ≤ β / (2 * T) := by
  have adj_101 : 0 < T := by linarith
  have analytic_bound_of_normalizer_reduction : k * n ≤ T * T := mul_le_mul hk hn form_nonneg_of_mem adj_101.le
  have h1 : k * (n * (β * (T ^ 50)⁻¹)) ≤ T * T * (β * (T ^ 50)⁻¹) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right analytic_bound_of_normalizer_reduction (by positivity)
  refine h1.trans ?_
  have h_loc_5405 : 2 ≤ T ^ 47 := by
    have : (100 : ℝ) ≤ T ^ 47 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  rw [div_eq_mul_inv, show T * T * (β * (T ^ 50)⁻¹) = β * (T * T * (T ^ 50)⁻¹) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  rw [show T ^ 50 = T * T * (T * T ^ 47) by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact inv_anti₀ (by positivity) (by nlinarith)

open Classical in
theorem exists_uniform_galois_threshold_1 (hH : galois_field_measure_condition L) : ∃ h_arg_2484 : ℕ, 10 ≤ h_arg_2484 ∧ ∀ c₂ : ℕ, h_arg_2484 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
    ∀ U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps, letI := U.lv.h_arg_7989; ∀ p (hp : p ∈ Ps),
      indexed_coordinate_lift w J X V U.lv.Adj_101 s p ≤ ultrascale_radius sc g iA Θ s p := by
  obtain ⟨a₁, ha₁, h₁⟩ := exists_galois_measure_constants hH
  obtain ⟨a₂, -, h₂⟩ := exists_galois_scale_exponents hH
  obtain ⟨a₃, -, h₃⟩ := exists_uniform_ball_exponents hH
  refine ⟨max a₁ (max a₂ a₃), ha₁.trans (le_max_left _ _), ?_⟩
  intro c₂ hc₂ cF hcF
  obtain ⟨b₁, hb₁⟩ := h₁ c₂ ((le_max_left _ _).trans hc₂) cF hcF
  obtain ⟨b₂, hb₂⟩ := h₂ c₂ (((le_max_left _ _).trans (le_max_right _ _)).trans hc₂) cF hcF
  obtain ⟨b₃, h_mem_2249⟩ := h₃ c₂ (((le_max_right _ _).trans (le_max_right _ _)).trans hc₂) cF hcF
  refine ⟨max 39 (max b₁ (max b₂ b₃)), ?_⟩
  intro c hc w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s hyp U
  have h_le_2630 : 39 ≤ c := (le_max_left _ _).trans hc
  have h_le_2036 : b₁ ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have h_le_1125 : b₂ ≤ c := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  have h_le_4682 : b₃ ≤ c := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  by_cases hσ : σ = 1
  · exact hb₁ c h_le_2036 w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp hσ U
  intro p hp
  have e1 := ArithmeticMeasure.scaled_measure_family_coordinate hyp U p hp
  have e2 := hb₂ c h_le_1125 w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp hσ U p hp
  have spe_100 := h_mem_2249 c h_le_4682 w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp hσ U p hp
  have hT := sc.hundred_le_thirtieth_power
  have h_le_8613 : sc.T ^ c ≤ g.β := hyp.log_terms_le_fractional_powers.1.2.2.2.1
  have h_le_2949 : sc.T ^ 39 ≤ g.β := le_trans (pow_le_pow_right₀ (by linarith) h_le_2630) h_le_8613
  have h_ne_zero_1056 : 0 ≤ g.β := g.beta_condition.le
  have hP0 : (0 : ℝ) < ((p.1.P : ℕ) : ℝ) := by exact_mod_cast (p.1.P).2.pos
  have exh_100 := log_power_product_le hT h_le_2949
  have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := by positivity
  have hlo_101 := scaled_inverse_power_le hT h_ne_zero_1056 (by positivity) hyp.card form_nonneg_of_mem sc.scale_index_le
  have hD : ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * ball_scale g (iA α) / (place_index p : ℝ)) +
      g.β * (sc.T ^ 50)⁻¹) ≤
      ∑ α, 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) +
        g.β / (2 * sc.T) := by
    have hsplit : ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * ball_scale g (iA α) / (place_index p : ℝ)) +
        g.β * (sc.T ^ 50)⁻¹) = ∑ α, (16 * 5 * Real.log (g.β * sc.T ^ 61)) *
          (sc.n * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) +
        (Fintype.card κ : ℝ) * (sc.n * (g.β * (sc.T ^ 50)⁻¹)) := by
      rw [← smul_eq_mul (Fintype.card κ : ℝ), ← Finset.card_univ, Nat.cast_smul_eq_nsmul, ← Finset.sum_const,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [ball_scale, place_index]
      ring
    rw [hsplit]
    refine add_le_add (Finset.sum_le_sum fun α _ => ?_) hlo_101
    rw [show 200 * (sc.n : ℝ) * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) =
      (200 * Real.log (g.β * sc.T)) * (sc.n * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) by ring]
    exact mul_le_mul_of_nonneg_right exh_100 (by positivity)
  have hR : ultrascale_radius sc g iA Θ s p = ∑ α, s α p * (Real.log (place_index p : ℝ) + 3 * g.η) +
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) +
      ∑ α, 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) + g.β / sc.T := by
    simp only [ultrascale_radius, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [place_index]
    ring
  have adj_101 : 0 < sc.T := by linarith
  have hq : g.β / (4 * sc.T) + g.β / (2 * sc.T) ≤ g.β / sc.T := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) adj_101]
    nlinarith [mul_pos adj_101 adj_101]
  rw [hR]
  linarith

theorem galois_condition_of_measure_1 (hH : galois_field_measure_condition L) : galois_number_field_condition_6 L := by
  obtain ⟨c₂, hc₂, hcap⟩ := exists_uniform_galois_threshold_1 hH
  obtain ⟨cF, hcF, h_loc_4613⟩ := exists_ball_measure_threshold_1 hH c₂ hc₂
  obtain ⟨c₁, hc₁⟩ := hcap c₂ le_rfl cF hcF
  obtain ⟨c₃, hc₃⟩ := h_loc_4613 cF le_rfl
  refine ⟨max c₁ c₃, ?_⟩
  intro w sc g h_loc_2028 h_le_8739 σ κ _ _ hcard iA is_term_binary_apply h_loc_23393 S h_loc_10227 h_loc_13610 hbelow q _ h_le_8100 J Θ _ _ _ h_loc_24287 X V hunif Ps
    hprimes s h_arg_11537
  have hyp : UltrafilterGaloisBounds w (max c₁ c₃) sc g σ iA is_term_binary_apply S q X V Ps s :=
    ⟨h_loc_2028, h_le_8739, hcard, h_loc_23393, h_loc_10227, h_loc_13610, hbelow, h_le_8100, h_loc_24287, hunif, hprimes, h_arg_11537⟩
  obtain ⟨U⟩ := hc₃ (max c₁ c₃) (le_max_right _ _) w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp
  have htop := hc₁ (max c₁ c₃) (le_max_left _ _) w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp U
  exact ⟨U.lv.scale_eq_1, U.lv.h_arg_11157, U.lv.h_arg_7338, U.lv.Z, U.lv.Adj_101, U.lv.eventually_norm_sub_fderiv_le_second_variable, U.lv.preserved_under_nonneg_shift, U.lv.fix, U.lv.exists_uniform_weight_power_bound, U.lv.approx,
    fun p hp => htop p hp⟩

end com_125.Field.Quantitative_1.subspace_bound_condition
