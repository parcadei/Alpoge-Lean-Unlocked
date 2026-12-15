module
public import P.LocalSplitCoordinates_M51206
public import P.GaloisNumberFieldCondition_M71675
public import P.RankOneMeasureComparison_M64213
public import P.BoundedParameterSetAtZero_M21725
public import P.ExistsRankOneComparison_M47894
public import P.RankOneComparisonBound_M51347
public import P.PeriodSeriesRelation_M99059
public import P.UltrascaleModulusTransfer_M45281
public import P.ZeroBoundedAndMemPolar_M79256
public import P.NonnegOfInvariantApproximation_M68529

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {add_le_pow_add_succ : κ → ℕ} [∀ α, NeZero (add_le_pow_add_succ α)] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair]

namespace RankOneComparisonData

def rank_one_element (D : RankOneComparisonData w c c₁ k κ add_le_pow_add_succ representation_mem_of_pair) (X : κ × Fin D.N → characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair) : w.W.M.F :=
  (w.invariant_approximation_element (fun i : κ × Fin D.N => D.unit_scale_pair_approx i.1) (fun i o => reduce_coordinates (add_le_pow_add_succ i.1) (X i o)) ⊞₂
      (w.invariant_approximation_element (fun i : κ × Fin D.N => D.JB i.1) X ⊞₂ witt_lift_matrix_condition w.W (fun o i => integral_coordinate_lift_1 (add_le_pow_add_succ i.1) (D.v' i.1) (X i o)))) ⊞₂
    witt_lift_matrix_condition w.W (fun o i => split_modular_coordinates w.m0 (D.M i.1) D.v₁ (add_le_pow_add_succ i.1) (X i o))

end RankOneComparisonData

open Classical in
theorem RankOneComparisonData.galois_residue_model_estimate (hH : galois_field_measure_condition L) (hR : galois_number_field_condition_4 L) (h_arg_4541 : galois_number_field_condition_6 L) :
    ∃ cG : ℕ, ∀ {w : FlatUltrafilterModel L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {add_le_pow_add_succ : κ → ℕ}
      [∀ α, NeZero (add_le_pow_add_succ α)] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair] (D : RankOneComparisonData w c c₁ k κ add_le_pow_add_succ representation_mem_of_pair), cG ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c →
    ∀ X : κ × Fin D.N → characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair, siegel_uniformization_1 (fun o i => X i o) →
    ∃ (ŷ Adj_101 : w.W.M.F) (scale_eq_1 : Type) (_ : Fintype scale_eq_1) (Z : characteristic_locus → scale_eq_1),
      siegel_uniformization_1 (fun o => ((fun i => X i o), Z o)) ∧
      mem_polar_cone_1 ŷ ∧ ŷ.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 (fun o i => X i o) ŷ ∧
      dist (D.rank_one_element X) ŷ ≤ (D.ultrascale.T ^ 5)⁻¹ * Real.sqrt (Fintype.card κ * D.N) ∧
      mem_polar_cone_1 Adj_101 ∧ Adj_101.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 Z Adj_101 ∧
      w.WeightedFiberEstimate Adj_101 (D.ultrascale.T ^ cG) (D.g.β * D.ultrascale.T ^ cG) (D.ultrascale.T ^ 20)⁻¹ ∧
      (∀ p ∈ D.Ps, (w.exists_alg_closed_valuation_extension p).b (ŷ ⊞₂ Adj_101) ((D.ν X).n p) ≤
        ∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + Real.log (Nat.card (D.FiniteSystemHypotheses i.1)) + 3 * D.g.η) +
          200 * D.sc.n * Real.log (D.g.β * D.ultrascale.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.ultrascale.T) ∧
      matrix_family_bilinear_form (ŷ ⊞₂ Adj_101) (D.section_coordinate_condition X) ≤ ∑ i : κ × Fin D.N, Real.log (Nat.card (D.FiniteSystemHypotheses i.1)) +
        Fintype.card κ * D.N / D.ultrascale.T ∧
      isi_100 (ŷ ⊞₂ Adj_101) ^ 2 ≤ D.ultrascale.T ^ 9 := by
  obtain ⟨tot_100, hC⟩ := PlaceIntegration_2.rank_one_comparison_bound_1 h_arg_4541
  obtain ⟨cF, hF⟩ := PlaceIntegration_2.exists_row_state_parameter hH hR
  obtain ⟨relation_idempotent_presentation, blo_104⟩ := PlaceIntegration_2.rank_one_measure_comparison hH (max (max tot_100 cF) 20)
  refine ⟨max (max relation_idempotent_presentation (4 * max (max tot_100 cF) 20 + 4)) (max tot_100 cF), ?_⟩
  intro w c c₁ k κ _ _ add_le_pow_add_succ _ representation_mem_of_pair _ D combine_polynomial_atlases hk hc X hX
  set a := max (max tot_100 cF) 20 with h_arg_1638
  have h_loc_7048 : relation_idempotent_presentation ≤ c₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) combine_polynomial_atlases
  have ha4 : 4 * a + 4 ≤ c₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) combine_polynomial_atlases
  have h_loc_19548 : tot_100 ≤ c₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) combine_polynomial_atlases
  have hcF : cF ≤ c₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) combine_polynomial_atlases
  have h_le_5739 : 20 ≤ a := le_max_right _ _
  have complex_structure_intertwine_map : tot_100 ≤ a := le_trans (le_max_left _ _) (le_max_left _ _)
  have haF : cF ≤ a := le_trans (le_max_right _ _) (le_max_left _ _)
  haveI := PlaceIntegration_2.rank_one_modulus_ne_zero D
  obtain ⟨s, s₁, sU, hs, h₁, hU⟩ := PlaceIntegration_2.exists_interval_comparison D a h_le_5739 ha4 hk
  have hs' := hs
  obtain ⟨-, hsn, -, hsY, h_loc_23778, -, -, lie_weight_generator, h_lt_54⟩ := hs'
  have hsn' : s.n = D.sc.n := hsn.trans D.local_valuation_condition_30.2.1
  have h_loc_9424 : s.Y = D.sc.Y := hsY.trans D.local_valuation_condition_30.2.2.2.1
  have h_mem_1269 : sU.e = s.T ^ 2 * s.e := hU.2.2.2.2.2.2.1
  obtain ⟨unit_scale_pair_approx, JB, h_arg_2516, J, hme_112, hJB⟩ := blo_104 D h_loc_7048 hk hc s s₁ hs h₁
  have h_loc_19636 := PlaceIntegration_2.equivariant_pair_ball_approximation D h_le_5739 hs h₁ hU unit_scale_pair_approx JB h_arg_2516 J
  have h_loc_9239 := FlatUltrafilterModel.ultrascale_modulus_transfer (w := w) s s₁ D.g D.σ (fun i : κ × Fin D.N => D.exists_common_period_mod_ideal i.1)
    (fun i => D.iA i.1) (fun i => D.is_term_binary_apply i.1) (m0 := w.m0) (v₁ := D.v₁) (q := representation_mem_of_pair) (M := fun i => D.M i.1)
    (v' := fun i => D.v' i.1) (add_le_pow_add_succ := fun i => add_le_pow_add_succ i.1)
    (fun i => by rw [D.factor_eq_prime_prod i.1]; simp only [RankOneComparisonData.M, RankOneComparisonData.N₀]; ring) (fun i => D.eq_mul_factor i.1)
    (fun i => unit_scale_pair_approx i.1) (fun i => JB i.1) (fun i => J i.1) (ρ := 50 * s.e + 50 * sU.e)
    (fun i Y hY => h_loc_19636 i.1 Y hY) X hX
  obtain ⟨scale_eq_1, h_ne_zero_973, Z, Adj_101, hXZ, h_loc_3178, h_loc_10636, h_loc_15685, h_loc_22687, h_mem_130, hSn, hSA, h_le_6888⟩ :=
    hC D h_loc_19548 hk hc s hsn' h_loc_9424 h_loc_23778 (FlatUltrafilterModel.ball_scale_condition.mono w complex_structure_intertwine_map h_lt_54) J X hX
  have h_loc_16239 := hF D hcF hk hc s hsn' h_loc_9424 h_loc_23778 (FlatUltrafilterModel.ball_scale_condition.mono w haF h_lt_54) J X hX
  obtain ⟨h_le_2894, h_loc_22616, definable_irreducible_chart_criterion, h_loc_7254⟩ := PlaceIntegration_2.rank_one_coordinate_bound D (by omega) hk h_loc_23778 J X hX
  have hswap := FlatUltrafilterModel.joint_coordinate_add w (fun i : κ × Fin D.N => J i.1) (PlaceIntegration_2.coordinate_restriction D X)
    (fun i o => D.coordinate_system_data X i o) Z Adj_101 h_loc_3178 h_loc_10636 ⟨h_loc_15685, h_mem_130⟩
  have h_loc_22210 : (100 : ℝ) ≤ D.ultrascale.T := D.ultrascale.hundred_le_thirtieth_power
  have hρ : 50 * s.e + 50 * sU.e ≤ (D.ultrascale.T ^ 5)⁻¹ := by
    rw [h_mem_1269, lie_weight_generator, h_loc_23778]
    have h_le_4924 : 0 < D.ultrascale.T ^ a := by positivity
    have ten_101 : D.ultrascale.T ^ 8 ≤ D.ultrascale.T ^ a := pow_le_pow_right₀ (by linarith) (by omega)
    have h3 : (50 + 50 * D.ultrascale.T ^ 2) * D.ultrascale.T ^ 5 ≤ D.ultrascale.T ^ 8 := by
      have : 50 + 50 * D.ultrascale.T ^ 2 ≤ D.ultrascale.T ^ 3 := by nlinarith
      calc (50 + 50 * D.ultrascale.T ^ 2) * D.ultrascale.T ^ 5 ≤ D.ultrascale.T ^ 3 * D.ultrascale.T ^ 5 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = D.ultrascale.T ^ 8 := by ring
    rw [show 50 * (D.ultrascale.T ^ a)⁻¹ + 50 * (D.ultrascale.T ^ 2 * (D.ultrascale.T ^ a)⁻¹) =
        (50 + 50 * D.ultrascale.T ^ 2) / D.ultrascale.T ^ a by ring, div_le_iff₀ h_le_4924, inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    linarith
  refine ⟨w.joint_coordinate_element (fun i : κ × Fin D.N => J i.1) (PlaceIntegration_2.coordinate_restriction D X) ⊞₂
      witt_lift_matrix_condition w.W (fun o i => D.coordinate_system_data X i o), Adj_101, scale_eq_1, h_ne_zero_973, Z, hXZ, h_le_2894, h_loc_22616, definable_irreducible_chart_criterion, ?_, h_loc_15685, h_loc_22687, h_mem_130,
      hSA _ (le_trans (le_max_left _ _) (le_max_right _ _)), ?_, ?_, ?_⟩
  · have e1 : D.rank_one_element X = (w.invariant_approximation_element (fun i : κ × Fin D.N => unit_scale_pair_approx i.1) (fun i o => reduce_coordinates (add_le_pow_add_succ i.1) (X i o)) ⊞₂
          (w.invariant_approximation_element (fun i : κ × Fin D.N => JB i.1) X ⊞₂ witt_lift_matrix_condition w.W (fun o i => integral_coordinate_lift_1 (add_le_pow_add_succ i.1) (D.v' i.1) (X i o)))) ⊞₂
        witt_lift_matrix_condition w.W (fun o i => split_modular_coordinates w.m0 (D.M i.1) D.v₁ (add_le_pow_add_succ i.1) (X i o)) := by
      simp only [RankOneComparisonData.rank_one_element, FlatUltrafilterModel.invariant_approximation_element, hme_112, hJB]
    rw [e1]
    refine h_loc_9239.trans ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_right hρ (Real.sqrt_nonneg _)
  · intro p hp
    rw [hswap]
    exact h_le_6888 p hp
  · rw [hswap]
    have h := FlatUltrafilterModel.coordinate_measure_comparison w (fun i : κ × Fin D.N => J i.1) (PlaceIntegration_2.coordinate_restriction D X)
      (fun i o => D.coordinate_system_data X i o) Z Adj_101 h_loc_3178 h_loc_10636 ⟨h_loc_15685, h_mem_130⟩ D.N₀ (θ := 1 / s.T) h_loc_16239
    clear hC hF blo_104 h_loc_19636 h_loc_9239
    rw [h_loc_23778] at h
    refine (le_of_eq rfl).trans (h.trans (le_of_eq ?_))
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  · rw [hswap, FlatUltrafilterModel.joint_coordinate_norm_sq w (fun i : κ × Fin D.N => J i.1) (PlaceIntegration_2.coordinate_restriction D X)
      (fun i o => D.coordinate_system_data X i o) Z Adj_101 h_loc_3178 h_loc_10636 ⟨h_loc_15685, h_mem_130⟩]
    have h0 := matrix_norm_nonneg Adj_101
    have h_loc_9582 : isi_100 Adj_101 ^ 2 ≤ D.ultrascale.T ^ 8 := by
      calc isi_100 Adj_101 ^ 2 ≤ (D.ultrascale.T ^ 4) ^ 2 := pow_le_pow_left₀ h0 hSn 2
        _ = D.ultrascale.T ^ 8 := by ring
    linarith

end com_125.Field.Quantitative_1
