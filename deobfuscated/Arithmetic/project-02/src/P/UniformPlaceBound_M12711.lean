import P.NumberFieldCoordinateConditions_M09847
import P.LocalizedIndicatorWeightSubEq_M02111

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 Polynomial Val
open scoped NNReal Classical

namespace global_height_bound_of_place_comparisons

theorem low {K : Type} [Field K] {μ : Valuation K ℝ≥0} {θ φ : K} {ρ : ℝ} {w : ℕ} (h_ne_zero_1249 : θ ≠ 0) (hρ : 0 < ρ)
    (h1 : (μ θ : ℝ) * ρ ≤ 1) (h2 : μ (φ / θ ^ w) ≤ 1) : (μ φ : ℝ) * ρ ^ w ≤ 1 := by
  have e : μ φ = μ (φ / θ ^ w) * μ θ ^ w := by
    rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero w h_ne_zero_1249)]
  rw [e, NNReal.coe_mul, NNReal.coe_pow, mul_assoc, ← mul_pow]
  exact mul_le_one₀ (by exact_mod_cast h2) (pow_nonneg (mul_nonneg (NNReal.coe_nonneg _) hρ.le) _)
    (pow_le_one₀ (mul_nonneg (NNReal.coe_nonneg _) hρ.le) h1)

end global_height_bound_of_place_comparisons

theorem uniform_place_bound_1 : global_height_bound_of_place_comparisons := by
  intro hPL local_measure_eq h_loc_3728 h_loc_12389 hW hO F K _ _ _ _ _ _ n C X s N g ν b l W hP hgen hg polynomial_compatibility_6 h_ne_zero_180 hC
  obtain ⟨G, T, h1, h2⟩ := hC
  obtain ⟨P⟩ := hPL.finite_place_sum_bound F
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels X ≤ N := by have := hP.le; omega
  refine ⟨G, fun w hw j => (h1 w (polynomial_compatibility_6 w hw)).2 j, fun v β hA wed_100 => ?_⟩
  have h_ne_zero_795 : ∀ x, v x = (β x : ℝ) := fun x => congrFun wed_100 x
  have h_le_8635 : v (N.factorial : base_field) = 1 := hA.nat_cast_eq_prime_pow_mul_unit h_ne_zero_180
  have h_le_5552 : β (N.factorial : base_field) = 1 := by
    have := h_le_8635; rw [h_ne_zero_795] at this; exact_mod_cast this
  have hvp : v (P.p l : base_field) < 1 := hA.lt_one_of_frame_bound (P.lt l)
  have h_loc_18879 : β (P.p l : base_field) < 1 := by
    have := hvp; rw [h_ne_zero_795] at this; exact_mod_cast this
  have hp0 : P.p l ≠ 0 := (P.prime l).ne_zero
  obtain ⟨hCA, hCB⟩ := h2 v (fun a => hA.finite_place_le_one_of_mem a)
  have scaled_ball_mean_le_integral : ∀ c, ∀ ρ > 0, ∀ μ, PowerSeriesFrobeniusLift β X.x c ρ μ → ∃ θ : K, θ ≠ 0 ∧ (μ θ : ℝ) * ρ ≤ 1 ∧
      (∀ w ≥ 2, ∀ j, μ (G w j / θ ^ w) ≤ 1) ∧ ({φ ∈ μ.valuationSubring | C.cartier_image_condition F φ} ∉ T →
        (∀ w ≥ 2, ∀ j, ∃ a, μ (G w j / θ ^ w - algebraMap base_field K a) < 1) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → (μ (G 2 j) : ℝ) * ρ ^ 2 < 1) := by
    intro c ρ hρ μ hD
    obtain ⟨hL, -, hS⟩ := h_loc_3728 K X s b hP.branch v β N wed_100 exists_weighted_homogeneous_monic_relation c ρ hρ μ hD
    obtain ⟨θ, h_ne_zero_1249, h_mem_679, h_le_5313, h_mem_1135⟩ := hCB _ hL
    have hE := μ.isEquiv_valuation_valuationSubring
    refine ⟨θ, h_ne_zero_1249, ?_, fun w hw j => h_le_5313 w hw j, fun hT => ?_⟩
    · have := (hS 1 θ).1 h_mem_679
      rwa [h_le_8635, one_pow, one_mul, pow_one] at this
    · obtain ⟨h3, h4⟩ := h_mem_1135 hT
      refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
      · obtain ⟨a, ha⟩ := h3 w hw j
        exact ⟨a, hE.lt_one_iff_lt_one.2 ((ValuationSubring.mem_nonunits_iff _).1 ha)⟩
      · have := (hS 2 (G 2 j)).2 (h4 j hj)
        rwa [h_le_8635, one_pow, one_mul] at this
  refine ⟨fun w hw => ?_, fun w hw j c ρ hρ μ hD => ?_, fun i => ?_⟩
  · have exists_norm_reduction := polynomial_compatibility_6 w hw
    rw [← wed_100]
    refine hO K X s b hP.branch v β N w _ (P.p l) (G w) wed_100 exists_weighted_homogeneous_monic_relation h_le_8635 hp0 hvp (by omega)
      (((local_measure_eq K X).1 g w hgen hg exists_norm_reduction).2 _ (h1 w exists_norm_reduction).1) (h1 w exists_norm_reduction).1 (fun j c ρ hρ μ hD => ?_) (hCA w exists_norm_reduction)
    obtain ⟨θ, h_ne_zero_1249, h_le_5931, h_le_5313, -⟩ := scaled_ball_mean_le_integral c ρ hρ μ hD
    exact global_height_bound_of_place_comparisons.low h_ne_zero_1249 hρ h_le_5931 (h_le_5313 w exists_norm_reduction j)
  · obtain ⟨θ, h_ne_zero_1249, h_le_5931, h_le_5313, -⟩ := scaled_ball_mean_le_integral c ρ hρ μ hD
    exact global_height_bound_of_place_comparisons.low h_ne_zero_1249 hρ h_le_5931 (h_le_5313 w (polynomial_compatibility_6 w hw) j)
  · have hR := h_loc_12389 F K n C X s N b β (P.p l) T i hP hp0 h_loc_18879
    refine ⟨hR.toFinset, fun ρ hρ h_loc_1613 μ hD => ?_⟩
    have hT : {φ ∈ μ.valuationSubring | C.cartier_image_condition F φ} ∉ T := fun h => h_loc_1613 (hR.mem_toFinset.2 ⟨hρ, μ, hD, h⟩)
    obtain ⟨θ, h_ne_zero_1249, h_le_5931, h_le_5313, h_mem_1135⟩ := scaled_ball_mean_le_integral (b i) ρ hρ μ hD
    obtain ⟨h3, h4⟩ := h_mem_1135 hT
    refine ⟨fun w hw j j' => ?_, h4⟩
    have exists_norm_reduction := polynomial_compatibility_6 w hw
    obtain ⟨a, ha⟩ := h3 w exists_norm_reduction j
    obtain ⟨a', ha'⟩ := h3 w exists_norm_reduction j'
    exact hW K X s b hP.branch β N w exists_weighted_homogeneous_monic_relation h_le_5552 (b i) ρ hρ μ hD θ (G w j) (G w j') a a' h_ne_zero_1249 h_le_5931
      (h_le_5313 w exists_norm_reduction j) (h_le_5313 w exists_norm_reduction j') ha ha'

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
