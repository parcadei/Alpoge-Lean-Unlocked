module
public import P.UltrascaleValuationFamily_M97227
public import P.UltrascaleWeightComparison_M43700
public import P.InvariantSiegelFamilyComparison_M07382
public import P.LargeScaleParameterEstimate_M95616
public import P.LiftChangeIndex_M31853
public import P.ExistsUniformModelThreshold_M30270
public import P.ResidueConditionAddSmul_M99695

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

theorem exists_ball_measure_threshold_2 (hH : galois_field_measure_condition L) :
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
      dist (k • (w.map_105 p (Λ.field_range_le_of_ratios_generate X) ⊞₂ analytic_continuity_principle_1.top (w.A.res p.1.P))) (w.map_105 p (Λ.field_range_le_of_ratios_generate X) ⊞₂ analytic_continuity_principle_1.top (w.A.res p.1.P)) ≤ 50 * sc.e := by
  obtain ⟨c1, h1⟩ := GlobalFieldMeasure.exists_ball_family_threshold (L := L)
  obtain ⟨c2, h2⟩ := GlobalFieldMeasure.lift_change_index (L := L)
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, h3⟩ := GlobalFieldMeasure.exists_uniform_model_threshold (L := L)
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses, ?_⟩
  intro c hc cF hcF w sc g measure_eq_2 σ p κ _ _ K ν _ _ Alg_100 _ a uniform_polynomial_criterion_bind Λ X pos ω _ W hG k is_degree_bound analytic_continuity_principle_1 h_loc_312 h_loc_1877 hBX h_mem_1894 _ _
  have hE := h1 c (by omega) cF hcF w sc g measure_eq_2 σ p κ K ν Alg_100 a uniform_polynomial_criterion_bind Λ X pos ω W hG
  obtain ⟨combine_arithmetic_bounds, h_loc_6340, hlo, h_loc_18142, h_loc_8499, hcard⟩ := h2 c (by omega) cF hcF w sc g measure_eq_2 σ p κ K ν Alg_100 a uniform_polynomial_criterion_bind Λ X pos ω W hG
  obtain ⟨hXs, h_loc_20584, hpr, hfix⟩ := h3 c (by omega) cF hcF w sc g measure_eq_2 σ p κ K ν Alg_100 a uniform_polynomial_criterion_bind Λ X pos ω W hG
  have h_loc_19227 : prime_power_lift_condition_reindex k (fun o α => W α o) = fun o α => W α o := by
    funext o α
    exact congrFun (h_loc_1877 α) o
  have hindep : Indep (fun o γ => X γ o) (fun o α => W α o) :=
    siegel_uniformization_1.alg_100 (E := fun o γ => X γ o) (E' := fun o α => W α o) hG.inherited_identity
  have hc0 : (Λ.field_range_le_of_ratios_generate X).mul_volume_ball_le_lintegral_of_circle_average = 0 := (Λ.conjugate_family_bound h_loc_20584).1
  have h_loc_10644 := GlobalFieldMeasure.residue_condition_add_smul_1 w p hfix hc0 hindep h_loc_18142
  have hF : analytic_continuity_principle_1.top (w.A.res p.1.P) = witt_lift_matrix_condition (w.A.res p.1.P) (fun o α => W α o) := h_mem_1894.top
  rw [hF, ← h_loc_10644]
  have hk : ∀ y : w.W.M.F, k • w.map_105 p y = w.map_105 p (k • y) := fun y => by
    rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.smul_eq_left_mul_matrix]
    exact (MaskedCoefficientBounds.residue_map_permute (h := w.toMaskedCoefficientBounds) p k y).symm
  rw [hk]
  refine (MaskedCoefficientBounds.dist_map_to_residue_field_le (h := w.toMaskedCoefficientBounds) p _ _).trans ?_
  rw [smul_box_add, smul_local_observable k h_loc_18142, h_loc_19227, AdelicIntegration_4.invariant_siegel_family_comparison_2 Λ X (extend_coordinate_family w X pos W) h_loc_20584 k h_loc_312]
  refine w.ultrascale_weight_comparison combine_arithmetic_bounds h_loc_6340 (fun i => (hG.paired_bounds.1 i).1) (fun i m μ => (hG.paired_bounds.1 i).2.2 m μ)
    (Λ.conjugate_family_bound h_loc_20584) (Λ.conjugate_family_bound hXs) h_loc_18142 h_loc_8499 hcard (fun γ z => GlobalFieldMeasure.integral_fiber_coordinate w pos γ z)
    (m := 1) one_pos (by exact_mod_cast hlo) (fun γ => hpr γ) hE

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.AdelicIntegration_1
