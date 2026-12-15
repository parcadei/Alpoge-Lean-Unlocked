module
public import P.EntropyLeLogCardOfLoc_M03106
public import P.CharacteristicFamilyPostcomp_M47067
public import P.EqZeroOfDerivationRelation_M91936
public import P.FinsetSumMemCone_M52545
public import P.BoundedRatioMultiplierEq_M30220
public import P.DistNormalizedEqAbsShift_M03228

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

theorem maximal_ideal_map_fixed {A : DenseRationalPlaceSystem} {y : A.M.F} (h : y.mul_volume_ball_le_lintegral_of_circle_average = 0) : y.exists_maximal_ideal_of_valuation = y := by
  have h1 := com_125.dist_projection_eq_abs y
  rw [h, abs_zero] at h1
  exact dist_eq_zero.1 h1

theorem projection_action_eq_zero_of_loc {K : Type} [Field K] (W : NormalizedMeasureAction K) {Γ : Type} {Z : characteristic_locus → Γ} (h : Loc Z) :
    (witt_lift_matrix_condition W Z).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
  (W.eventual_residue_invariants (eventual_residue_model_of_local h)).1

theorem projection_component_eq_zero {A : DenseRationalPlaceSystem} {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, characteristic_locus → Γ j} (hL : ∀ j, Loc (Z j))
    (t : ι → ℝ≥0) : (exists_iterate_close_to_constant A.toNormalizedMeasureAction Z t).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  unfold exists_iterate_close_to_constant
  rw [com_125.projection_weighted_sum_eq_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Mri_100.residue_weight_eq_succ, projection_action_eq_zero_of_loc A.toNormalizedMeasureAction (hL j), mul_zero]

theorem entropy_uniform {Γ : Type} [Fintype Γ] {Z : characteristic_locus → Γ} (h : siegel_uniformization_1 Z) : H Z = Real.log (Fintype.card Γ) := by
  unfold H
  rw [finsum_eq_sum_of_fintype]
  simp only [h.2]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card Γ) with h0 | hpos
  · simp [h0]
  · have hc : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast hpos
    simp only [Real.negMulLog, one_div, Real.log_inv]
    field_simp

theorem valuation_matrix_comp_2 {K : Type} [Field K] (W : NormalizedMeasureAction K) {σ : Type} [Fintype σ] {Γ : σ → Type}
    {Z : ∀ α, characteristic_locus → Γ α} (int_109 : joint_observable_condition Z) {β α : σ} (eva_108 : β ≠ α) {Δ : Type} (f : Γ β → Δ) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W (f ∘ Z β)) (witt_lift_matrix_condition W (Z α)) = 0 := by
  obtain ⟨g, I, hd, h_linIndep_45⟩ := int_109.exists_reindex_disjoint_dependencies
  have hL : Loc (f ∘ Z β) := (int_109.1 β).comp f
  rw [← bilinear_form_smul_invariant_1 g, smul_local_observable g hL, smul_local_observable g (int_109.1 α)]
  have h1 : DependsOn (prime_power_lift_condition_reindex g (f ∘ Z β)) (I β : Set prime_measure_index) := fun _ _ hxy => congrArg f (h_linIndep_45 β hxy)
  exact (independent_sum_and_orthogonality (indep_of_disjoint_supports h1 (h_linIndep_45 α) (hd eva_108))).2

end com_125
