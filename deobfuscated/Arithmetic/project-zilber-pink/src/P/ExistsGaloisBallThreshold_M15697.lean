module
public import P.UltrafilterGaloisBounds_M67883
public import P.FieldMeasureOfBallScale_M89979
public import P.OneLeUltrascaleBase_M83622
public import P.InvariantSiegelFamilyEstimate_M27458
public import P.WeightedFiberEstimateZero_M52572
public import P.ExistsRankOneParameterBound_M94758
public import P.ThreeMulLeTwoPow_M40296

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

theorem exists_galois_ball_threshold_1 (hH : galois_field_measure_condition L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ h_arg_11237 : ℕ, c₂ ≤ h_arg_11237 ∧ ∀ cF : ℕ, h_arg_11237 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
    ∀ sc₂ : RationalUltrascale, ultrascale_ball_condition_1 w sc sc₂ g c₂ cF →
      Nonempty (GaloisScaleComparison w c sc sc₂ g σ iA is_term_binary_apply S q J X V Ps) := by
  obtain ⟨cH, h_mem_1800, h_loc_17748⟩ := field_measure_of_ball_scale hH c₂ hc₂
  refine ⟨cH + 10, by omega, fun cF hcF => ?_⟩
  obtain ⟨relation_idempotent_presentation, h_loc_7048⟩ := h_loc_17748 cF hcF
  obtain ⟨cS, h_mem_621⟩ := FiltrationBreakpoints.exists_rank_one_scale_bound (L := L)
  obtain ⟨extension_set_of_finset, extension_size_le⟩ := FiltrationBreakpoints.exists_rank_one_parameter_bound (L := L) cH c₂ cF
  obtain ⟨isa_101, h_loc_24499⟩ := FiltrationBreakpoints.exists_comparison_scale_threshold (L := L) cH c₂
  obtain ⟨tot_100, h_loc_19548⟩ := FiltrationBreakpoints.exists_rank_one_family_threshold (L := L)
  refine ⟨max (max relation_idempotent_presentation cS) (max extension_set_of_finset (max isa_101 tot_100)), ?_⟩
  intro c hc w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s hyp sc₂ combine_arithmetic_bounds
  classical
  obtain ⟨sc₁, h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_14253⟩ :=
    h_loc_7048 c (by omega) w sc sc₂ g hyp.log_terms_le_fractional_powers hyp.eta combine_arithmetic_bounds
  have eva_108 := h_mem_621 c (by omega) w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp
  haveI h_loc_11407 : ∀ γ : local_coordinate_family κ Ps sc.n, NeZero (ball_index_weight (Ps := Ps) g sc.T sc.n q γ) := fun γ => ⟨eva_108 γ⟩
  obtain ⟨scale_eq_1, h_mem_681, h_le_1881, Z, normalization_eq, hu, hinl, h_loc_24996, h_loc_4242⟩ :=
    FiltrationBreakpoints.local_coordinate_weight_bound w g sc.T sc.n Ps q X V hyp.eventually_norm_sub_fderiv_le_second_variable
  obtain ⟨OrthogonalTripotentDecomposition, h_arg_9484, h_loc_3117, h_arg_2598⟩ :=
    extension_size_le c (by omega) w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp sc₂ combine_arithmetic_bounds sc₁ h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 h_loc_14253 h_loc_11407
  have h_loc_10274 : siegel_uniformization_1 (fun t γ => normalization_eq γ t) := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_4242
  have hunif : ∀ γ, siegel_uniformization_1 (normalization_eq γ) := (Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence.mp h_loc_10274).1
  obtain ⟨hsplit, h_arg_6778, h_mem_2235, -⟩ := FiltrationBreakpoints.Inv_100.invariant_siegel_family_estimate_1 OrthogonalTripotentDecomposition normalization_eq h_loc_10274
  have hfix := FiltrationBreakpoints.Inv_100.invariant_sum_family_bound OrthogonalTripotentDecomposition normalization_eq h_loc_10274 Z h_loc_24996
  choose y hy hy' using fun x => h_arg_2598 x (normalization_eq (Sum.inr x)) (hunif (Sum.inr x))
  have h_mem_2392 : (prime_power_fiber_scaling_finset_sum Finset.univ fun i => OrthogonalTripotentDecomposition.part (Sum.inr i) (normalization_eq (Sum.inr i))) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun i => prime_power_fiber_scaling_finset_sum Finset.univ (y i) := by
    congr 1
    funext i
    exact hy i
  obtain ⟨hcard, h_arg_888⟩ := h_loc_19548 c (by omega) w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp
  have h_loc_466 := h_loc_24499 c (by omega) w sc sc₂ g cF y hyp.log_terms_le_fractional_powers combine_arithmetic_bounds hcard (fun i τ' => by
    rcases hy' i τ' with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, h4 ▸ h.2⟩)
  have h_loc_13855 : (prime_power_fiber_scaling_finset_sum Finset.univ fun α => OrthogonalTripotentDecomposition.part (Sum.inl α) (normalization_eq (Sum.inl α))) = w.joint_coordinate_element J X := by
    unfold FlatUltrafilterModel.joint_coordinate_element
    congr 1
    funext α
    rw [hinl α]
    exact h_arg_9484 α (X α)
  have hsq : isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun i => OrthogonalTripotentDecomposition.part (Sum.inr i) (normalization_eq (Sum.inr i))) ^ 2 ≤ (sc.T ^ 4) ^ 2 := by
    rw [h_mem_2235]
    calc ∑ i, isi_100 (OrthogonalTripotentDecomposition.part (Sum.inr i) (normalization_eq (Sum.inr i))) ^ 2
        ≤ ∑ _i : Ps × κ × Fin (2 * sc.n + 1),
            (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1) := by
          apply Finset.sum_le_sum
          intro i _
          have := OrthogonalTripotentDecomposition.norm_sq_eq_step_sum (Sum.inr i) (normalization_eq (Sum.inr i)) (hunif (Sum.inr i))
          rwa [combine_arithmetic_bounds.1.2.1, combine_arithmetic_bounds.1.2.2.2.1] at this
      _ = (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) *
            (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ 8 := h_arg_888
      _ = (sc.T ^ 4) ^ 2 := by ring
  have integral_base_eq : 0 ≤ sc.T ^ 4 := by have := sc.hundred_le_thirtieth_power; positivity
  refine ⟨{
    scale_eq_1 := scale_eq_1
    Z := Z
    eventually_norm_sub_fderiv_le_second_variable := hu
    Adj_101 := (prime_power_fiber_scaling_finset_sum Finset.univ fun i => OrthogonalTripotentDecomposition.part (Sum.inr i) (normalization_eq (Sum.inr i)))
    preserved_under_nonneg_shift := h_arg_6778
    fix := hfix
    exists_uniform_weight_power_bound := ?_
    approx := h_mem_2392 ▸ h_loc_466
    normalization_eq := normalization_eq
    left_inclusion_eq := hinl
    local_witness_eq_1 := h_loc_24996
    local_measure_condition_8 := h_loc_4242
    Λ := OrthogonalTripotentDecomposition
    integral_generator_mod_prime := ?_
    exists_uniform_threshold := h_loc_3117 }⟩
  · by_contra hlt
    push_neg at hlt
    nlinarith [hsq, hlt, integral_base_eq]
  · rw [hsplit, h_loc_13855]

end com_125.Field.Quantitative_1.subspace_bound_condition
