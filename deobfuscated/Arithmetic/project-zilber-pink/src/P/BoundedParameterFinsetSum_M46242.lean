module
public import P.WeightedPlaceVector_M58418
public import P.UniformIndependentPi_M27684
public import P.EntropyLeLogCardOfLoc_M03106

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_character_mem_polar (w : FlatUltrafilterModel L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, mem_polar_cone_1 (u i)) : mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum s u) := by
  unfold prime_power_fiber_scaling_finset_sum
  have key : ∀ l : List σ, (∀ i ∈ l, mem_polar_cone_1 (u i)) → mem_polar_cone_1 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      haveI := w.is_dense_of_hypotheses
      exact Ari_102.PrimeLocalAnalysis.PrimeAverages.zero_mem_polar_cone
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.polar_cone_smul_add w.toMaskedCoefficientBounds.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem bounded_parameter_finset_sum_2 (w : FlatUltrafilterModel L) {Δ : Type} {Z : characteristic_locus → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, PrimeLocalAnalysis.bou_100 Z (u i)) : PrimeLocalAnalysis.bou_100 Z (prime_power_fiber_scaling_finset_sum s u) := by
  intro g hg
  rw [smul_finset_sum_character_1]
  unfold prime_power_fiber_scaling_finset_sum
  congr 1
  exact List.map_congr_left fun i hi => hu i (Finset.mem_toList.1 hi) g hg

end com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2

namespace com_125.Field.Quantitative_1.subspace_bound_condition.AdelicMeasure_5
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem scaled_measure_family_comparison {c c₂ cF : ℕ} (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ)
    (hC : UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s) (U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps) (p : PadicComplexValuation L) :
    letI := U.lv.h_arg_7989
    indexed_coordinate_lift w J X V U.lv.Adj_101 s p ≤
      (w.exists_alg_closed_valuation_extension p).b (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (weighted_place_vector w p X fun α => (s α p).toNNReal)) +
        ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
  letI := U.lv.h_arg_7989
  have hu := uniform_pair_iff.mp U.lv.local_measure_condition_8
  have hW := joint_iff_marginals_and_independence.mp hu.1
  have h_loc_24996 : ∀ γ, observable_relation (U.lv.normalization_eq γ) (fun o γ' => U.lv.normalization_eq γ' o) := fun γ o o' h => congrFun h γ
  have hΛ : mem_polar_cone_1 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq) :=
    PlaceMeasure_2.sum_character_mem_polar w _ fun γ _ => U.lv.Λ.preserved_under_nonneg_shift γ _ (hW.1 γ)
  have h_loc_24272 : PrimeLocalAnalysis.bou_100 (fun o γ' => U.lv.normalization_eq γ' o) (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq) :=
    PlaceMeasure_2.bounded_parameter_finset_sum_2 w _ fun γ _ => (U.lv.Λ.fix γ _ (hW.1 γ)).mono (h_loc_24996 γ)
  have hE : ∀ α, observable_relation (fun o => p.1.ι (w.conjugate_integer_family 1 (X α) o)) (fun o γ' => U.lv.normalization_eq γ' o) := by
    intro α o o' h
    have h1 : X α o = X α o' := by
      have h2 : U.lv.normalization_eq (Sum.inl α) o = U.lv.normalization_eq (Sum.inl α) o' := congrFun h (Sum.inl α)
      rwa [U.lv.left_inclusion_eq] at h2
    simp only [FlatUltrafilterModel.conjugate_integer_family, h1]
  have h_loc_24041 : joint_observable_condition (fun α o => p.1.ι (w.conjugate_integer_family 1 (X α) o)) := by
    refine com_125.joint_observable_condition.joint_observable_of_related (joint_iff_marginals_and_independence.mp hC.eventually_norm_sub_fderiv_le_second_variable).2 fun α o o' h => ?_
    have h1 : X α o = X α o' := congrArg Prod.fst h
    simp only [FlatUltrafilterModel.conjugate_integer_family, h1]
  have key := FlatUltrafilterModel.uniform_independent_pi w p hu.1.1 hu.2.1 hu.2.2.symm hΛ h_loc_24272 hE h_loc_24041 (fun α => (s α p).toNNReal)
  have hs : ∀ α, ((s α p).toNNReal : ℝ) = s α p := fun α => Real.coe_toNNReal _ (hC.weights α p).1
  simp only [hs] at key
  unfold indexed_coordinate_lift weighted_place_vector
  rw [← U.lv.integral_generator_mod_prime]
  exact key

end com_125.Field.Quantitative_1.subspace_bound_condition.AdelicMeasure_5
