module
public import P.WeightedPlaceVector_M58418
public import P.ExtendCoordinateFamily_M91243
public import P.ResidueCoordinates_M97464
public import P.PrimeProjectionErrorBound_M17862
public import P.WeightedFiberEstimateOfEntropy_M11483
public import P.FinsetSumMemCone_M52545
public import P.CharacteristicFamilyPostcomp_M47067
public import P.ProjectionActionEqZeroOfLoc_M30268
public import P.PrimePowerLiftConditionReindex_M74183
public import P.DistNormalizeLeOfZero_M88122

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125

theorem constant_iterate_projection_zero {K : Type} [Field K] (W : NormalizedMeasureAction K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {Z : ∀ j, characteristic_locus → Γ j} (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : (exists_iterate_close_to_constant W Z t).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have key : ∀ l : List W.M.F, (∀ x ∈ l, x.mul_volume_ball_le_lintegral_of_circle_average = 0) → (l.foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using Mri_100.projection_eq_zero_of_galois
    | cons x l ih =>
      intro h
      rw [List.foldr_cons, Mri_100.filtration_sum_projection, h x List.mem_cons_self,
        ih fun z hz => h z (List.mem_cons_of_mem _ hz), add_zero]
  unfold exists_iterate_close_to_constant prime_power_fiber_scaling_finset_sum
  apply key
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  rw [Mri_100.residue_weight_eq_succ, com_125.projection_action_eq_zero_of_loc W (hL j), mul_zero]

end com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_1

namespace com_125.Field.Quantitative_1.subspace_bound_condition.AdelicMeasure_5
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem uniform_family_weight_comparison (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) {κ : Type} [Fintype κ] [DecidableEq κ] {q : κ → ℕ} [∀ α, NeZero (q α)]
    (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (hX : siegel_uniformization_1 fun o α => X α o) (y : w.W.M.F) (s t : κ → ℝ≥0) (valuation_weight_1 : ℝ≥0)
    (hst : s = valuation_weight_1 • t) :
    (w.exists_alg_closed_valuation_extension p).b y ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (weighted_place_vector w p X s)) ≤
      valuation_weight_1 * matrix_family_bilinear_form (w.map_105 p y) (exists_iterate_close_to_constant (w.A.res p.1.P) (fun α => residue_coordinates p (X α)) t) + 2 * isi_100 y.exists_maximal_ideal_of_valuation := by
  have hU := joint_iff_marginals_and_independence.mp hX
  have hL : ∀ α, Loc (residue_coordinates p (X α)) := fun α => (hU.1 α).1.comp fun x => p.1.ι (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) x)
  have hC : joint_observable_condition fun α => residue_coordinates p (X α) := characteristic_family_postcomp hU.2 fun _ x => p.1.ι (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) x)
  have hs : weighted_place_vector w p X s = valuation_weight_1 • weighted_place_vector w p X t := by
    rw [hst]
    exact close_to_constant_smul w.W valuation_weight_1 t
  have h_loc_10644 : w.map_105 p (weighted_place_vector w p X t) = exists_iterate_close_to_constant (w.A.res p.1.P) (fun α => residue_coordinates p (X α)) t :=
    restrict_iterate_eq_residue_iterate w p hC hL t
  have hm : (exists_iterate_close_to_constant (w.A.res p.1.P) (fun α => residue_coordinates p (X α)) t).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
    PlaceMeasure_1.constant_iterate_projection_zero _ hL t
  have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal ((w.A.res p.1.P).M.Sub Unit) = 1 := Fin_101.weight_integral_eq_double_sum.trans (w.A.res p.1.P).mass
  rw [hs]
  refine (com_125.Field.PrimeIdealModel.prime_projection_error_bound (w.res p) y (weighted_place_vector w p X t) valuation_weight_1).trans (le_of_eq ?_)
  change valuation_weight_1 * matrix_family_bilinear_form (w.map_105 p y).exists_maximal_ideal_of_valuation (w.map_105 p (weighted_place_vector w p X t)).exists_maximal_ideal_of_valuation + 2 * isi_100 y.exists_maximal_ideal_of_valuation = _
  rw [h_loc_10644, Mri_100.bilinear_form_centered h_loc_18941, hm, mul_zero, sub_zero]

end com_125.Field.Quantitative_1.subspace_bound_condition.AdelicMeasure_5
