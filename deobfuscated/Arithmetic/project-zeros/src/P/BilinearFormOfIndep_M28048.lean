module
public import P.PairingResidueWeights_M05742
public import P.SimultaneousValuationWitnessEq_M41928
public import P.SubmodulePreorder_M44948
public import P.ConeOfNonnegativeFamily_M90789
public import P.EventuallyNormSubFderivLeSecondVariabl_M94378
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.LocalPrimeMeasure_3
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)

theorem bilinear_form_of_indep {σ Δ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, com_125.nonnegative_function_family_bound n (A α)) {E : characteristic_locus → σ → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) {Y : characteristic_locus → Δ} (hY : Indep E Y) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W (exi_114 E Y)) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n A E) = ∑ α, com_125.Cone.paired_integrals_eq_diagonal p n (A α) := by
  have hle_121 := (joint_iff_marginals_and_independence (E := fun α ω => E ω α)).1 hE
  have key := independent_box_cone_estimate (Z := fun α ω => E ω α) (Z' := Y) hle_121.2 hY
    (fun α => (S.cone_additive_and_bounded (hle_121.1 α)).1.box_cone_generated) (fun α x hx => (S.cone_additive_and_bounded (hle_121.1 α)).2 x hx)
    (x := fun α => witt_lift_matrix_condition W fun ω => E ω α) (x' := fun α => com_125.sum_filtration_increments S n (A α) fun ω => E ω α)
    (fun α => Cone.gen (Or.inr (Or.inr rfl))) (fun α => com_125.Cone.cone_of_nonnegative_family S (hA α))
    (bounded_parameter_set_of_loc hY.2.1) ((box_cone_and_is_closed_of_bounded_parameters Y).1.zero)
  have h_loc_17884 : witt_lift_matrix_condition W E = prime_power_fiber_scaling_finset_sum Finset.univ fun α => witt_lift_matrix_condition W fun ω => E ω α :=
    valuation_condition_joint_eq_sum (e := fun α ω => E ω α) hE Finset.univ fun ω ω' => by
      simp only [Finset.mem_univ, true_implies]
      exact funext_iff
  have hsum := key.2.2.1
  rw [box_zero_eq_top, bilinear_form_zero_right, add_zero] at hsum
  rw [(independent_sum_and_orthogonality hY).1, h_loc_17884, com_125.Cone.homogeneous_mem_span_of_degree_gt, hsum]
  exact Finset.sum_congr rfl fun α _ => com_125.Cone.filtration_pairing_eq_diagonal_1 S (hA α) (hle_121.1 α)

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.LocalPrimeMeasure_3
