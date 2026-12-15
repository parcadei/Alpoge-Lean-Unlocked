module

public import P.CombineResidueCoordinatesSpec_M58629
public import P.RationalUltrascale_M24752
public import P.FiltrationEstimateOfIndep_M23301
public import P.ExistsUniformWeightPowerBound_M38826

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.MeasuredFamilySize

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem invariant_pair_integer_shift {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {Pl h_arg_11590 σ : Type} [Fintype σ] [DecidableEq σ]
    (e : endpoint_order_condition Pl h_arg_11590 σ) {st : σ → ℕ → ℝ → ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ) (V : characteristic_locus → Box Q) (hV : siegel_uniformization_1 V) :
    |isi_100 ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y V) ^ 2 - stage_measure_bound sc.n st| ≤
      Fintype.card σ * (100 * sc.e * sc.T) := by
  set X : characteristic_locus → Box Q := fun o => e.finite_polynomial_system_estimate u (V o) with hX
  have h_loc_20584 : siegel_uniformization_1 X := FiniteIndexData.uniformization_comp_1 (e.prime_system_estimate u) V hV
  have hpi := joint_iff_marginals_and_independence.mp (show siegel_uniformization_1 fun ω α => (fun α ω => X ω α) α ω from h_loc_20584)
  have hc : ∀ α, ((J α).Y (fun o => X o α)).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 (fun o => X o α) ((J α).Y (fun o => X o α)) :=
    fun α => ⟨(J α).mean _ (hpi.1 α), (J α).fix _ (hpi.1 α)⟩
  obtain ⟨-, hn, -⟩ := filtration_estimate_of_indep hpi.2 hc hc
  have hY : (siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y V =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => (J α).Y (fun o => X o α) := rfl
  rw [hY, hn, stage_measure_bound, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ α, |isi_100 ((J α).Y (fun o => X o α)) ^ 2 - profile_comparison sc.n (st α) (st α)|
      ≤ ∑ _α : σ, 100 * sc.e * sc.T :=
        Finset.sum_le_sum fun α _ => (J α).abs_sq_sub_profile_le w (hpi.1 α)
    _ = Fintype.card σ * (100 * sc.e * sc.T) := by simp

end ExtendedRiemannHypothesis_1.BlockNormalForm.MeasuredFamilySize
