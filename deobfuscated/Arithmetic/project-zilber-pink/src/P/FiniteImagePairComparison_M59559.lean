module
public import P.ExistsUniformWeightPowerBound_M38826

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem finite_image_pair_comparison (w : FlatUltrafilterModel) {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J J' : w.InvariantPairApproximation sc q a)
    {X X' : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) (hX' : siegel_uniformization_1 X') {Γ : Type} [Fintype Γ]
    (f : ZMod q → Γ) (hf : Real.log (Fintype.card Γ) ≤ sc.T) :
    matrix_family_bilinear_form (J.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (f ∘ X)) ≤ matrix_family_bilinear_form (J'.Y X') (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (f ∘ X')) + 40 * sc.e * √sc.T := by
  have homogeneous_component_mem_move : matrix_family_bilinear_form (J.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (f ∘ X)) = matrix_family_bilinear_form (J.Y X') (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (f ∘ X')) :=
    Eqv.independent_sum_matrix_estimate (x := J.Y) (y := fun E : characteristic_locus → ZMod q => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (f ∘ E)) J.eqv
      (fun g E hE => smul_local_observable g (hE.1.comp f)) hX' hX
  have hpr : thi_100 (fun ω => exists_uniform_adjoint_residual_bound X' ω ≠ exists_uniform_adjoint_residual_bound X' ω) ≤ sc.τ / 2 := by
    have h0 : thi_100 (fun ω => exists_uniform_adjoint_residual_bound X' ω ≠ exists_uniform_adjoint_residual_bound X' ω) = 0 := by simp [thi_100]
    rw [h0]; linarith [sc.tau_pos]
  have hdist : dist (J.Y X') (J'.Y X') ≤ 20 * sc.e := FlatUltrafilterModel.InvariantPairApproximation.pair_approximation_comparison w J J' hX' hX' hpr
  have hH : H (f ∘ X') ≤ sc.T := by
    have h1 : H (f ∘ X') ≤ H X' := entropy_le_of_observable hX'.1 (fun ω ω' h => by simp [Function.comp, h])
    rw [hX'.H, ZMod.card] at h1
    exact h1.trans J.measure_eq_1
  have adj_101 : 0 ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_loc_6445 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (f ∘ X')) ≤ √sc.T := by
    rw [← Real.sqrt_sq (matrix_norm_nonneg _), local_value_sq_eq (hX'.1.comp f)]
    exact Real.sqrt_le_sqrt hH
  have hsub : |matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (f ∘ X')) (J.Y X') - matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (f ∘ X')) (J'.Y X')| ≤
      isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (f ∘ X')) * dist (J.Y X') (J'.Y X') := pairing_sub_profile_bound _ _ _
  rw [matrix_family_pairing_comm (witt_lift_matrix_condition _ _) (J.Y X'), matrix_family_pairing_comm (witt_lift_matrix_condition _ _) (J'.Y X')] at hsub
  have he : 0 ≤ sc.e := sc.ramification_index_pos.le
  have hs : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have height_bound_prod : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (f ∘ X')) * dist (J.Y X') (J'.Y X') ≤ √sc.T * (20 * sc.e) :=
    mul_le_mul h_loc_6445 hdist dist_nonneg hs
  have := (le_abs_self _).trans hsub
  rw [homogeneous_component_mem_move]
  nlinarith [mul_nonneg he hs]

end com_125
