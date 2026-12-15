module
public import P.UltrascaleValuationFamily_M97227
public import P.ResidueMapValuationMatrix_M34458
import P.BoundedParameterSetOfLoc_M68071
import P.ExistsUniformTraceBound_M30734
import P.MatrixBoundsOfEntrywiseApprox_M79006
import P.EventuallyNormSubFderivLeSecondVariabl_M49789
import P.FinitePolynomialSystemEstimate_M25480
import P.PrimePowerLiftConditionReindex_M74183
import P.ExistsUniformTraceBound_M17797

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

theorem bounded_sum_character (w : FlatUltrafilterModel L) {Δ : Type} {Z : characteristic_locus → Δ} {ι : Type} (s : Finset ι) {u : ι → w.W.M.F}
    (hu : ∀ i ∈ s, PrimeLocalAnalysis.bou_100 Z (u i)) : PrimeLocalAnalysis.bou_100 Z (prime_power_fiber_scaling_finset_sum s u) := by
  unfold prime_power_fiber_scaling_finset_sum
  have key : ∀ l : List ι, (∀ i ∈ l, PrimeLocalAnalysis.bou_100 Z (u i)) →
      PrimeLocalAnalysis.bou_100 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ g _; exact pri_109 g
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact ModularMeasure_3.exists_uniform_witt_bound_1 (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem ultrascale_ball_data_of_scale (hH : galois_field_measure_condition L) :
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
      ∀ C, residue_coordinate_condition w p W C → 0 ≤ matrix_family_bilinear_form (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) C := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g measure_eq_2 σ p κ _ _ K ν _ _ Alg_100 _ a uniform_polynomial_criterion_bind Λ X pos ω _ W hG k is_degree_bound analytic_continuity_principle_1 _ _ _ h_mem_1894 _ _ C hC
  classical
  haveI : w.W.IsDense := Ext.is_dense_of_hypotheses w.toMaskedCoefficientBounds.toExt
  obtain ⟨n, Γ, f, s, rfl⟩ := hC
  set IntegralMatrixLift : characteristic_locus → ∀ γ, mem_of_coordinate_extension w.D (Alg_100 γ) := fun o γ => X γ o with h_loc_4551
  set DifferentialHeightData : characteristic_locus → κ → mem_of_coordinate_extension w.D ω := fun o α => W α o with h_loc_11380
  have h_loc_10636 : Indep IntegralMatrixLift DifferentialHeightData := siegel_uniformization_1.alg_100 (E := IntegralMatrixLift) (E' := DifferentialHeightData) hG.inherited_identity
  have hU : ∀ γ, siegel_uniformization_1 (X γ) := fun γ => ((joint_iff_marginals_and_independence (E := X)).mp hG.measure_data_identity).1 γ
  set y := Λ.field_range_le_of_ratios_generate X with hy
  have definable_irreducible_chart_criterion : PrimeLocalAnalysis.bou_100 IntegralMatrixLift y := by
    rw [hy]; unfold com_125.Field.Quantitative_1.FlatUltrafilterModel.Inv_100.field_range_le_of_ratios_generate
    exact bounded_sum_character w _ fun γ _ => (Λ.fix γ (X γ) (hU γ)).mono (fun o o' h => congrFun h γ)
  have h_loc_20003 : Loc DifferentialHeightData := FilteredNilpotentGenerators.Is.exists_column_choice_for_det_product h_mem_1894
  have h_loc_5629 : ∀ i, 0 ≤ matrix_family_bilinear_form (w.map_105 p y) (witt_lift_matrix_condition (w.A.res p.1.P) fun o => f i (DifferentialHeightData o)) := by
    intro i
    have hI : Indep IntegralMatrixLift (fun o => f i (DifferentialHeightData o)) :=
      h_loc_10636.mono (fun _ _ h => h) (fun o o' h => congrArg (f i) h)
    have h0 : matrix_family_bilinear_form y (witt_lift_matrix_condition w.W fun o => f i (DifferentialHeightData o)) = 0 := (bilinear_pair_of_indep (W := w.W) hI definable_irreducible_chart_criterion).2
    have hle : matrix_family_bilinear_form y (witt_lift_matrix_condition w.W fun o => f i (DifferentialHeightData o)) ≤
        matrix_family_bilinear_form (w.toMaskedCoefficientBounds.map_105 p y) (w.toMaskedCoefficientBounds.map_105 p (witt_lift_matrix_condition w.W fun o => f i (DifferentialHeightData o))) :=
      (Mri_100.pairing_le_and_norm_eq _ (fun S => (w.toMaskedCoefficientBounds.res p).eventually_exists_bounded_ratio_multiplier_1 S) (w.toMaskedCoefficientBounds.res p).red_top _ _).1
    have hloc : Loc fun o => f i (DifferentialHeightData o) := h_loc_20003.comp (f i)
    rw [com_125.Field.Quantitative_1.subspace_bound_condition.residue_map_valuation_matrix w.toMaskedCoefficientBounds p hloc, h0] at hle
    exact hle
  refine le_trans ?_ (PrimeLocalAnalysis.sum_bilinear_form_le (w.map_105 p y) Finset.univ _)
  refine Finset.sum_nonneg fun i _ => ?_
  rw [MetricCone.matrix_family_bilinear_form_smul_right]
  exact mul_nonneg (s i).2 (h_loc_5629 i)

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.AdelicIntegration_1
