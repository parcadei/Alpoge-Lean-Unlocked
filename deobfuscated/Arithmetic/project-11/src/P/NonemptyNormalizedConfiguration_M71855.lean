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
  obtain ⟨r, hr, hs⟩ := exists_flat_preserving_scaling F
  have h0 : MatrixMoveCompatibility r := ⟨hs, hr.move, hr.value_direct_sum_ge_log_card, hr.add⟩
  obtain ⟨ρ⟩ := r.nonempty_monotone_subspace_pair
  obtain ⟨m⟩ := h0.nonempty_configuration_quotient ρ
  have hw : ∀ I I', Disjoint I I' → Nonempty (ProductMatrixModel r I I') := fun _ _ hd => nonempty_product_matrix_model hF hr h0 hd
  refine ⟨⟨m.W.N, h0.paired_integrals_eq_diagonal m, m.F, h0.matrix_subspace_ratio_bound m, h0.exists_invertible_matrix_of_composition m, h0.add' m, configuration_measure_of_move_compatibility h0 m hw, ?_⟩⟩
  intro σ κ _ _ _ s I E wed_100
  obtain ⟨w⟩ := hw I ∅ (disjoint_empty_right I)
  have blo_104 := log_cardinality_limit h0 m w.A s ⟨fun i => ⟨(wed_100.1 i).1, (wed_100.1 i).2.1⟩, wed_100.2⟩
  have inner : ∀ᶠ L : ℕ in atTop, Tendsto (fun j => theta_tensor_bound (canonical_tensor_functional F.toMonotoneTensorFunctional (planar_configuration E j L)) s I j L) bounded_polynomial_field_transfer
      (𝓝 ((Fintype.card σ : ℝ) * (L * (Real.log (theta_scale r s (1 / L)) - Real.log (Fintype.card σ))))) := by
    filter_upwards [eventually_gt_atTop 0] with L hL
    rcases isEmpty_or_nonempty σ with hσ | hσ
    · simp [theta_tensor_bound]
    · have := ((hr.tendsto_centered_value_log hF s I E wed_100 (L := L) (by exact_mod_cast hL)).sub_const
        (L * Real.log (Fintype.card σ))).const_mul (Fintype.card σ : ℝ)
      convert this using 2 <;> first | (unfold theta_tensor_bound; ring) | ring
  intro U hU
  obtain ⟨V, hVU, hV, hm⟩ := mem_nhds_iff.1 hU
  have : ∀ᶠ L : ℕ in atTop, ∀ᶠ j in (bounded_polynomial_field_transfer : Filter ℕ), theta_tensor_bound (canonical_tensor_functional F.toMonotoneTensorFunctional (planar_configuration E j L)) s I j L ∈ U := by
    filter_upwards [inner, blo_104 (hV.mem_nhds hm)] with L h₁ h₂
    exact Filter.mem_of_superset (h₁ (hV.mem_nhds h₂)) fun j hj => hVU hj
  exact this

end Ari_102.FiniteConfigurations
