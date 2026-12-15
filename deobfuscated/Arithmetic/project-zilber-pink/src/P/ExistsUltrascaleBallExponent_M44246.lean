module
public import P.UltrascaleValuationFamily_M97227
import P.EventuallyNormSubFderivLeSecondVariabl_M49789
import P.SiegelUniformizationCompEquiv_M60858
import P.PrimePowerLiftConditionReindex_M74183
import P.AdjointRelationOfTraceSqEq_M88747
import P.WeightedFiberEstimate_M51880
import P.ResidueMapValuationMatrix_M34458
import P.PreservedUnderNonnegShift_M98724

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

theorem exists_ultrascale_ball_exponent (hH : galois_field_measure_condition L) :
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
      matrix_family_bilinear_form (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) (analytic_continuity_principle_1.top (w.A.res p.1.P)) = 0 := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g measure_eq_2 σ p κ _ _ K ν _ _ Alg_100 _ a uniform_polynomial_criterion_bind Λ X pos ω _ W hG k is_degree_bound analytic_continuity_principle_1 _ _ _ h_mem_1894 h_arg_913 _
  haveI : w.W.IsDense := Ext.is_dense_of_hypotheses _
  have hind : Indep (fun o γ => X γ o) (fun o α => W α o) := FiniteAverages.indep_of_joint_uniformization hG.inherited_identity
  have hfix : bou_100 (fun o γ => X γ o) (Λ.field_range_le_of_ratios_generate X) := by
    intro g' hg
    unfold FlatUltrafilterModel.Inv_100.field_range_le_of_ratios_generate
    rw [smul_finset_sum_character_1]
    congr 1
    funext γ
    exact (Λ.fix γ (X γ) ((joint_iff_marginals_and_independence.1 hG.measure_data_identity).1 γ)).mono (fun o o' h => congrFun h γ) g' hg
  have h0 : matrix_family_bilinear_form (Λ.field_range_le_of_ratios_generate X) (analytic_continuity_principle_1.top w.W) = 0 := by
    rw [h_mem_1894.top]
    exact (bilinear_pair_of_indep hind hfix).2
  have hk : Mri_100.weighted_witt_matrix_condition (analytic_continuity_principle_1.top w.W) (analytic_continuity_principle_1.exi_106 w.W) (Λ.field_range_le_of_ratios_generate X) := FilteredNilpotentGenerators.local_affine_relation (bou_100.exists_common_exceptional_integer hfix h_arg_913)
  have hu : satisfies_masked_bounds w.toMaskedCoefficientBounds (analytic_continuity_principle_1.top w.W) := by
    rw [h_mem_1894.top]
    exact valuation_condition_of_local_1 h_mem_1894.exists_column_choice_for_det_product
  have hr : Mri_100.compatible_ring_filtrations (w.map_105 p (analytic_continuity_principle_1.top w.W)) (w.map_105 p (analytic_continuity_principle_1.exi_106 w.W)) := by
    simpa using compatible_pair_smul_generators w.toMaskedCoefficientBounds p analytic_continuity_principle_1 1
  have h_loc_10644 := (weighted_matrix_condition_residue_1 w.toMaskedCoefficientBounds p hu (filtered_generators_condition analytic_continuity_principle_1) (FilteredNilpotentGenerators.adj_100 analytic_continuity_principle_1) (FilteredNilpotentGenerators.adj_100 analytic_continuity_principle_1) hk hr).2.1
  rw [← map_top_to_residue_field w.toMaskedCoefficientBounds p analytic_continuity_principle_1, h_loc_10644, h0]

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.AdelicIntegration_1
