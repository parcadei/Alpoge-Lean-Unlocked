module
public import P.PairedIntegralsEqDiagonal_M44762
public import P.LocalComponentLifting_M51577
import P.ModularEstimateOfDomination_M58996
import P.UniformizationRowSum_M01645
import P.ScaledEntropyErrorLeInvPow_M44968
import P.EntropyLeOfObservable_M67268
import P.PrimePowerLiftConditionReindex_M74183
import P.ExistsUniformTraceBound_M17797
import P.EventFunctionalMono_M01722
import P.UniformCriterionIffCongruent_M26108
import P.FiniteCoordinateStabilizerFinite_M94947
import P.MatrixFamilyPairingComm_M10674
import P.ExistsIterateStablePrimeSubset_M08252

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (OrthogonalMatrixSplitting : Ari_102.Pri_101.DerivationEmbeddingInvariance D) {n : ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem nonempty_closed_convex_closed_ball_1 {X : Type*} [MetricSpace X] [Had_100 X] (x : X) {r : ℝ} (hr : 0 ≤ r) :
    Had_100.NonemptyClosedConvexSet (Metric.closedBall x r) := by
  refine ⟨Metric.isClosed_closedBall, ?_, ⟨x, Metric.mem_closedBall_self hr⟩⟩
  intro y hy z hz t ht
  rw [Metric.mem_closedBall] at hy hz ⊢
  have h := Had_100.dist_sq_geodesic_le y z x ht
  have hy2 : dist x y ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hy 2
  have hz2 : dist x z ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hz 2
  have exc_101 : 0 ≤ t := ht.1
  have mem_base_of_mem_dvr_localizations : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hm : 0 ≤ t * (1 - t) * dist y z ^ 2 := mul_nonneg (mul_nonneg exc_101 mem_base_of_mem_dvr_localizations) (sq_nonneg _)
  have hsq : dist x (Had_100.exists_iterate_stable_prime_subset y z t) ^ 2 ≤ r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hy2 mem_base_of_mem_dvr_localizations, mul_le_mul_of_nonneg_left hz2 exc_101]
  rw [dist_comm]
  exact (pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero).1 hsq

private theorem uniformization_perturbation_bound {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, nonnegative_function_family_bound n (A α)) {ϱ : ℝ≥0}
    (h_loc_1054 : ∀ α i μ, A α i μ ≤ ϱ) {F F' : characteristic_locus → σ → ZMod (p ^ n)} (hF : siegel_uniformization_1 F) (hF' : siegel_uniformization_1 F') {τ'' : ℝ}
    (hτ : ∀ α, thi_100 (fun o => F o α ≠ F' o α) ≤ τ'') :
    dist (Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n A F) (Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n A F') ≤
      4 * ϱ * Fintype.card σ * int_to_lex_product τ'' (n * Real.log p) := by
  have hu := (joint_iff_marginals_and_independence (E := fun α o => F o α)).1 hF
  have hu' := (joint_iff_marginals_and_independence (E := fun α o => F' o α)).1 hF'
  have h_loc_5629 : ∀ α, dist (sum_filtration_increments OrthogonalMatrixSplitting n (A α) fun o => F o α) (sum_filtration_increments OrthogonalMatrixSplitting n (A α) fun o => F' o α) ≤
      4 * ϱ * int_to_lex_product τ'' (n * Real.log p) := by
    intro α
    have hm := Cone.filtration_increment_dist_le (S := OrthogonalMatrixSplitting) (hA α) (ϱ := ϱ) (fun μ _ => h_loc_1054 α 0 μ) (hu.1 α) (hu'.1 α)
    refine hm.trans ?_
    gcongr
    have hloc : Loc fun o => F o α - F' o α :=
      ((hu.1 α).1.exi_114 (hu'.1 α).1).comp fun x : ZMod (p ^ n) × ZMod (p ^ n) => x.1 - x.2
    have hH := entropy_le_bin_entropy_add_mul_log hloc 0
    have hpr : (thi_100 fun o => F o α - F' o α ≠ 0) = thi_100 fun o => F o α ≠ F' o α :=
      FiniteMeasureModels.frame_matrix_congr fun o => sub_ne_zero
    rw [hpr, ZMod.card, Nat.cast_pow, Real.log_pow] at hH
    have h0 := FiniteMeasureModels.frame_weight_nonneg (fun o => F o α ≠ F' o α)
    have h1 := FiniteMeasureModels.event_weight_le_one (fun o => F o α ≠ F' o α)
    have hb := bin_entropy_le_three_mul_rpow h0 h1
    have hr : (thi_100 fun o => F o α ≠ F' o α) ^ ((3 : ℝ) / 4) ≤ τ'' ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow h0 (hτ α) (by norm_num)
    have hl : 0 ≤ (n : ℝ) * Real.log p :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg _)
    rw [int_to_lex_product]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_right (hτ α) hl]
  calc dist (Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n A F) (Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n A F')
      ≤ ∑ α ∈ Finset.univ, dist (sum_filtration_increments OrthogonalMatrixSplitting n (A α) fun o => F o α) (sum_filtration_increments OrthogonalMatrixSplitting n (A α) fun o => F' o α) :=
        dist_finset_sum_le_sum_dist_1 _ _ _
    _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), 4 * ϱ * int_to_lex_product τ'' (n * Real.log p) :=
        Finset.sum_le_sum fun α _ => h_loc_5629 α
    _ = 4 * ϱ * Fintype.card σ * int_to_lex_product τ'' (n * Real.log p) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem bounded_profile_interpolation {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, nonnegative_function_family_bound n (A α)) {ϱ : ℝ≥0}
    (h_loc_1054 : ∀ α i μ, A α i μ ≤ ϱ) {F : characteristic_locus → σ → ZMod (p ^ n)} (hF : siegel_uniformization_1 F) {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z)
    {f : σ → Γ → ZMod (p ^ n)} {τ' : ℝ} (h_loc_6163 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4)
    (hf : ∀ α, thi_100 (fun o => F o α ≠ f α (Z o)) ≤ τ') :
    dist (Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n A F) (filtration_level_condition_bounded_filtration_map Z (Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n A F)) ≤
      4 * ϱ * Fintype.card σ * int_to_lex_product (2 * τ') (n * Real.log p) := by
  have hu := (joint_iff_marginals_and_independence (E := fun α o => F o α)).1 hF
  have hlt_103 : 0 ≤ 4 * (ϱ : ℝ) * Fintype.card σ * int_to_lex_product (2 * τ') (n * Real.log p) :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have homogeneous_component_mem_move : ∀ g : residue_coordinate_space, prime_power_lift_condition_reindex g Z = Z → ∀ α, thi_100 (fun o => F o α ≠ prime_power_lift_condition_reindex g F o α) ≤ 2 * τ' := by
    intro g hg α
    have hZ' : ∀ o, Z (g.1.symm o) = Z o := fun o => congrFun hg o
    have hloc : Loc (fun o => F o α ≠ f α (Z o)) :=
      ResidueSums.loc_map_two (hu.1 α).1 int_109 (fun x y => x ≠ f α y)
    have hC : thi_100 (fun o => prime_power_lift_condition_reindex g F o α ≠ f α (Z o)) = thi_100 (fun o => F o α ≠ f α (Z o)) := by
      rw [← frame_matrix_reindex_eq g hloc]
      congr 1
      funext o
      simp only [prime_power_lift_condition_reindex, Function.comp_apply, hZ']
    calc thi_100 (fun o => F o α ≠ prime_power_lift_condition_reindex g F o α)
        ≤ thi_100 (fun o => F o α ≠ f α (Z o)) + thi_100 (fun o => prime_power_lift_condition_reindex g F o α ≠ f α (Z o)) :=
          ResidueSums.measure_le_add_of_cover fun o h1 h2 h3 => h3 ((not_not.1 h1).trans (not_not.1 h2).symm)
      _ ≤ 2 * τ' := by rw [hC]; linarith [hf α]
  obtain ⟨I, hI⟩ := int_109
  obtain ⟨J, blo_104⟩ := hF.1
  have h_loc_10630 : DependsOn F ((I ∪ J : Finset prime_measure_index) : Set prime_measure_index) :=
    blo_104.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have h_loc_13288 : DependsOn Z ((I ∪ J : Finset prime_measure_index) : Set prime_measure_index) :=
    hI.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have h_loc_9472 : supported_on_variables (I ∪ J) (Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n A F) := (Cone.bounded_parameter_of_uniform OrthogonalMatrixSplitting hA hF).supported_on_of_depends_on h_loc_10630
  have hmem := FiniteWeights_9.residue_invariance_of_reindex (I₀ := ∅) (Finset.disjoint_empty_right _) h_loc_13288 h_loc_9472
    (nonempty_closed_convex_closed_ball_1 (Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n A F) hlt_103) (fun g _ hg _ _ => by
      rw [Metric.mem_closedBall, (Cone.equivariant_of_nonnegative_bounds OrthogonalMatrixSplitting hA).eqv g F hF, dist_comm]
      exact uniformization_perturbation_bound OrthogonalMatrixSplitting hA h_loc_1054 hF (hF.prime_power_lift_condition_reindex g) (homogeneous_component_mem_move g hg))
  rw [Metric.mem_closedBall] at hmem
  rw [dist_comm]
  exact hmem

end com_125
