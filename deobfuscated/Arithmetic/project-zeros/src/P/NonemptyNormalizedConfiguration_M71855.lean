module

public import P.ValueDirectSumGeLogCard_M81527
public import P.TendstoCenteredValueLog_M69998
public import P.NonemptyProductMatrixModel_M15269
public import P.ConfigurationMeasureOfMoveCompatibilit_M74161
public import P.ExponentialRankIntegrable_M56179
public import P.NonemptyMonotoneSubspacePair_M65924

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations

theorem nonempty_normalized_configuration (F : Flat) (hF : F.finsupp_integer_weight_compatibility) : Nonempty (NormalizedConfigurationModel F) := by
  obtain ⟨r, hr, h_loc_20222⟩ := exists_flat_preserving_scaling F
  have h0 : MatrixMoveCompatibility r := ⟨h_loc_20222, hr.move, hr.value_direct_sum_ge_log_card, hr.add⟩
  obtain ⟨ρ⟩ := r.nonempty_monotone_subspace_pair
  obtain ⟨m⟩ := h0.nonempty_configuration_quotient ρ
  refine ⟨⟨m.W.N, h0.paired_integrals_eq_diagonal m, m.F, h0.matrix_subspace_ratio_bound m, h0.exists_invertible_matrix_of_composition m, h0.add' m,
    configuration_measure_of_move_compatibility h0 m fun _ _ hd => nonempty_product_matrix_model hF hr h0 hd, ?_⟩⟩
  intro σ κ _ _ _ s I E hs U hU
  obtain ⟨w⟩ := nonempty_product_matrix_model hF hr h0 (disjoint_empty_right I)
  obtain ⟨V, hVU, hV, hmem⟩ := mem_nhds_iff.1 hU
  refine mem_of_superset (eventually_curry_iff.2 ?_) (Set.preimage_mono hVU)
  filter_upwards [log_cardinality_limit h0 m w.A s ⟨fun i => ⟨(hs.1 i).1, (hs.1 i).2.1⟩, hs.2⟩
    (hV.mem_nhds hmem), eventually_gt_atTop 0] with L hL h_lt_325
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul] at hL
    exact .of_forall fun j => by simpa [theta_tensor_bound] using hL
  have t := ((hr.tendsto_centered_value_log hF s I E hs (Nat.cast_pos.2 h_lt_325)).sub_const
    ((L : ℝ) * Real.log (Fintype.card σ))).const_mul (Fintype.card σ : ℝ)
  rw [← mul_sub] at t
  exact (t.congr fun j => by simp only [theta_tensor_bound]; ring) (hV.mem_nhds hL)

end Ari_102.FiniteConfigurations
