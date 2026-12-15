module
public import P.UltrascaleValuationFamily_M97227
public import P.ResidueMapValuationMatrix_M34458
public import P.FilteredPairCompatible_M28274
public import P.PreservedUnderNonnegShift_M98724
public import P.ExistsUniformTraceBound_M30734
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ExistsBoundedIntegralRealization_M33384
public import P.WeightedFiberEstimate_M51880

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

theorem weighted_matrix_sum {K : Type} [Field K] {W : NormalizedMeasureAction K} {Ξ h_arg_3910 : W.M.F} (h_loc_23822 : Mri_100.compatible_ring_filtrations Ξ h_arg_3910) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (u i)) : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (prime_power_fiber_scaling_finset_sum s u) := by
  apply Mri_100.compatible_ring_filtrations.weighted_condition_of_is_compl h_loc_23822
  have h₁ := sum_bilinear_form_le Ξ s u
  have h₂ := sum_bilinear_form_le h_arg_3910 s u
  have h₀ : ∑ i ∈ s, (matrix_family_bilinear_form Ξ (u i) + matrix_family_bilinear_form h_arg_3910 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [matrix_family_pairing_comm Ξ, matrix_family_pairing_comm h_arg_3910]; exact Mri_100.compatible_ring_filtrations.exists_bounded_integral_realization h_loc_23822 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [matrix_family_pairing_comm (prime_power_fiber_scaling_finset_sum s u) Ξ, matrix_family_pairing_comm (prime_power_fiber_scaling_finset_sum s u) h_arg_3910]
  linarith

theorem exists_ball_threshold (hH : galois_field_measure_condition L) :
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
      Mri_100.weighted_witt_matrix_condition (is_degree_bound.top (w.A.res p.1.P)) (is_degree_bound.exi_106 (w.A.res p.1.P)) (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g measure_eq_2 σ p κ _ _ K ν _ _ Alg_100 _ a uniform_polynomial_criterion_bind Λ X pos ω _ W hG k is_degree_bound analytic_continuity_principle_1 _ _ hBX _ _ h_arg_9179
  haveI : w.W.IsDense := w.is_dense_of_hypotheses
  have hU : ∀ γ, siegel_uniformization_1 (X γ) := (joint_iff_marginals_and_independence.1 hG.measure_data_identity).1
  have h_loc_8599 : Mri_100.compatible_ring_filtrations (is_degree_bound.top w.W) (is_degree_bound.exi_106 w.W) := filtered_pair_compatible w.toMaskedCoefficientBounds is_degree_bound
  have shear_error_le_max : ∀ γ, Mri_100.weighted_witt_matrix_condition (is_degree_bound.top w.W) (is_degree_bound.exi_106 w.W) (Λ.part γ (X γ)) := by
    intro γ
    by_cases hγ : γ ∈ Set.range pos
    · obtain ⟨α, rfl⟩ := hγ
      have hfix : PrimeLocalAnalysis.bou_100 (fun o α' => X (pos α') o) (Λ.part (pos α) (X (pos α))) :=
        (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun h α
      exact top_matrix_condition w.toMaskedCoefficientBounds is_degree_bound (PrimeIndexedMeasures.evaluation_of_bounded_parameters hBX hfix)
    · have hfix : PrimeLocalAnalysis.bou_100 (fun o => ((fun γ' : {γ // γ ∉ Set.range pos} => X γ'.1 o), fun α => W α o))
          (Λ.part γ (X γ)) :=
        (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun (congrArg Prod.fst h) ⟨γ, hγ⟩
      exact (weighted_and_vanishing_of_polar w.toMaskedCoefficientBounds is_degree_bound (Λ.preserved_under_nonneg_shift _ _ (hU _)) (hfix.exists_common_exceptional_integer h_arg_9179)).1
  have exists_ad_nilpotent_eigenvector_of_row_pairings : Mri_100.weighted_witt_matrix_condition (is_degree_bound.top w.W) (is_degree_bound.exi_106 w.W) (Λ.field_range_le_of_ratios_generate X) :=
    weighted_matrix_sum h_loc_8599 _ fun γ _ => shear_error_le_max γ
  have htop : witt_lift_matrix_condition w.W (fun o α => X (pos α) o) = is_degree_bound.top w.W := by
    simp only [witt_lift_matrix_condition, FilteredNilpotentGenerators.top]
    rw [show Setoid.ker (fun o α => X (pos α) o) = is_degree_bound.exists_complex_lattice_realization from hBX]
  have hpu : satisfies_masked_bounds w.toMaskedCoefficientBounds (is_degree_bound.top w.W) := htop ▸ valuation_condition_of_local_1 (h := w.toMaskedCoefficientBounds) (FilteredNilpotentGenerators.Is.exists_column_choice_for_det_product hBX)
  have hr := compatible_pair_smul_generators w.toMaskedCoefficientBounds p is_degree_bound 1
  simp only [one_smul] at hr
  have hk := (weighted_matrix_condition_residue_1 w.toMaskedCoefficientBounds p hpu (filtered_generators_condition is_degree_bound) h_loc_8599 h_loc_8599 exists_ad_nilpotent_eigenvector_of_row_pairings hr).1
  rwa [map_top_to_residue_field, restriction_commutes] at hk

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.AdelicIntegration_1
