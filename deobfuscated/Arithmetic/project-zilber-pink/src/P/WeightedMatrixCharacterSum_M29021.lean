module
public import P.UltrascaleValuationFamily_M97227
public import P.ResidueMapValuationMatrix_M34458
public import P.FilteredPairCompatible_M28274
public import P.PreservedUnderNonnegShift_M98724
public import P.ExistsBoundedIntegralRealization_M33384
public import P.DisjointAverageNormDistBounds_M28661
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.PrimePowerLiftConditionReindex_M74183

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.AdelicIntegration_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem weighted_matrix_character_sum {K : Type} [Field K] {W : NormalizedMeasureAction K} {Ξ h_arg_3910 : W.M.F} (h_loc_23822 : Mri_100.compatible_ring_filtrations Ξ h_arg_3910) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (u i)) : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (prime_power_fiber_scaling_finset_sum s u) := by
  apply Mri_100.compatible_ring_filtrations.weighted_condition_of_is_compl h_loc_23822
  have h₁ := sum_bilinear_form_le Ξ s u
  have h₂ := sum_bilinear_form_le h_arg_3910 s u
  have h₀ : ∑ i ∈ s, (matrix_family_bilinear_form Ξ (u i) + matrix_family_bilinear_form h_arg_3910 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [matrix_family_pairing_comm Ξ, matrix_family_pairing_comm h_arg_3910]; exact Mri_100.compatible_ring_filtrations.exists_bounded_integral_realization h_loc_23822 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [matrix_family_pairing_comm (prime_power_fiber_scaling_finset_sum s u) Ξ, matrix_family_pairing_comm (prime_power_fiber_scaling_finset_sum s u) h_arg_3910]
  linarith

theorem exists_ultrascale_ball_threshold_1 (hH : galois_field_measure_condition L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (uniform_polynomial_criterion_bind : ℝ) (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind)
      (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω),
      UltrascaleValuationFamily K Alg_100 a Λ X pos ω W →
    ∀ (k : residue_coordinate_space) (is_degree_bound analytic_continuity_principle_1 : FilteredNilpotentGenerators), (∀ γ, prime_power_lift_condition_reindex k (X γ) = extend_coordinate_family w X pos W γ) → (∀ α, prime_power_lift_condition_reindex k (W α) = W α) →
      is_degree_bound.Is (fun o α => X (pos α) o) → analytic_continuity_principle_1.Is (fun o α => W α o) → analytic_continuity_principle_1.filtered_generator_condition (fun o γ => X γ o) →
      is_degree_bound.filtered_generator_condition (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      Mri_100.weighted_witt_matrix_condition (analytic_continuity_principle_1.top (w.A.res p.1.P)) (analytic_continuity_principle_1.exi_106 (w.A.res p.1.P)) (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g measure_eq_2 σ p κ _ _ K ν _ _ Alg_100 _ a uniform_polynomial_criterion_bind Λ X pos ω _ W hG k is_degree_bound analytic_continuity_principle_1 _ _ _ h_mem_1894 h_arg_913 _
  haveI : w.W.IsDense := w.toMaskedCoefficientBounds.is_dense_of_hypotheses
  have h_loc_8599 : Mri_100.compatible_ring_filtrations (analytic_continuity_principle_1.top w.W) (analytic_continuity_principle_1.exi_106 w.W) := filtered_pair_compatible w.toMaskedCoefficientBounds analytic_continuity_principle_1
  have h_loc_20584 : ∀ γ, siegel_uniformization_1 (X γ) := (joint_iff_marginals_and_independence.mp hG.measure_data_identity).1
  have shear_error_le_max : ∀ γ ∈ (Finset.univ : Finset ν),
      Mri_100.weighted_witt_matrix_condition (analytic_continuity_principle_1.top w.W) (analytic_continuity_principle_1.exi_106 w.W) (Λ.part γ (X γ)) := by
    intro γ _
    have h_loc_24996 : observable_relation (X γ) (fun o γ' => X γ' o) := fun o o' h => congrFun h γ
    have hfix : bou_100 (fun o γ' => X γ' o) (Λ.part γ (X γ)) := bou_100.mono (Λ.fix γ (X γ) (h_loc_20584 γ)) h_loc_24996
    exact (weighted_and_vanishing_of_polar w.toMaskedCoefficientBounds analytic_continuity_principle_1 (Λ.preserved_under_nonneg_shift γ (X γ) (h_loc_20584 γ)) (bou_100.exists_common_exceptional_integer hfix h_arg_913)).1
  have hy : Mri_100.weighted_witt_matrix_condition (analytic_continuity_principle_1.top w.W) (analytic_continuity_principle_1.exi_106 w.W) (Λ.field_range_le_of_ratios_generate X) := weighted_matrix_character_sum h_loc_8599 Finset.univ shear_error_le_max
  have htop : analytic_continuity_principle_1.top w.W = witt_lift_matrix_condition w.W (fun o α => W α o) := by
    have hB' : Setoid.ker (fun o α => W α o) = analytic_continuity_principle_1.exists_complex_lattice_realization := h_mem_1894
    unfold witt_lift_matrix_condition FilteredNilpotentGenerators.top
    rw [hB']
  have hu : satisfies_masked_bounds w.toMaskedCoefficientBounds (analytic_continuity_principle_1.top w.W) := by
    rw [htop]
    exact valuation_condition_of_local_1 h_mem_1894.exists_column_choice_for_det_product
  have hu' : satisfies_masked_bounds w.toMaskedCoefficientBounds (analytic_continuity_principle_1.exi_106 w.W) := filtered_generators_condition analytic_continuity_principle_1
  have hr : Mri_100.compatible_ring_filtrations (w.map_105 p (analytic_continuity_principle_1.top w.W)) (w.map_105 p (analytic_continuity_principle_1.exi_106 w.W)) := by
    simpa only [one_smul] using compatible_pair_smul_generators w.toMaskedCoefficientBounds p analytic_continuity_principle_1 1
  have hk := (weighted_matrix_condition_residue_1 w.toMaskedCoefficientBounds p hu hu' h_loc_8599 h_loc_8599 hy hr).1
  rwa [map_top_to_residue_field w.toMaskedCoefficientBounds p analytic_continuity_principle_1, restriction_commutes w.toMaskedCoefficientBounds p analytic_continuity_principle_1] at hk

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.AdelicIntegration_1
