module
public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.ExistsSimultaneousValuationWitness_M33960
import P.FgAdjoinAndIsTranscendenceBasis_M91256
import P.FinsetSumCharacterCongr_M81169
import P.FinsetSumCharacterCongr_M94857

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n r : ℕ}

private theorem weight_step_eq_sub_smul {c : Fin (r + 1) → ℕ → ℝ≥0} {U : Set ℝ} (hUI : U ⊆ ima_100 p) (i : Fin (r + 1))
    (m : ℕ) : com_125.mat_100 p (eq_zero_of_forall_lie_eq_zero c U i m - eq_zero_of_forall_lie_eq_zero c U i (m + 1)) = (c i m - c i (m + 1)) • Ari_102.Pri_101.recursive_weight_bound U := by
  funext μ
  simp only [com_125.mat_100, eq_zero_of_forall_lie_eq_zero]
  by_cases h : μ ∈ ima_100 p
  · rw [Set.indicator_of_mem h]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [tsub_mul]
  · have h0 : Ari_102.Pri_101.recursive_weight_bound U μ = 0 := Set.indicator_of_notMem (fun hu => h (hUI hu)) _
    rw [Set.indicator_of_notMem h]
    simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero]

theorem simultaneous_valuation_witness_eq {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : coefficient_level_condition n c) {U : Set ℝ} (hU : IsOpen U)
    (hUI : U ⊆ ima_100 p) {E : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    com_125.Cone.homogeneous_mem_span_of_degree_gt S n (eq_zero_of_forall_lie_eq_zero c U) E = S.exists_simultaneous_valuation_witness (Ari_102.Pri_101.recursive_weight_bound U) n (fun α ω => E ω α) (ExtendedRiemannHypothesis_1.PrimeMeasureTheory.exi_102 n c) := by
  have hpf : InseparableResidueComparison p (Ari_102.Pri_101.recursive_weight_bound U) := residue_comparison_of_measurable_subset hU.measurableSet hUI
  simp only [com_125.Cone.homogeneous_mem_span_of_degree_gt, com_125.sum_filtration_increments, Ari_102.Pri_101.DerivationEmbeddingInvariance.exists_simultaneous_valuation_witness]
  refine Ari_102.PrimeLocalAnalysis.finset_sum_character_congr_1 fun α _ => ?_
  have h_loc_10509 : siegel_uniformization_1 fun ω => E ω α := ((joint_iff_marginals_and_independence (E := fun α ω => E ω α)).1 hE).1 α
  calc prime_power_fiber_scaling_finset_sum (Finset.range n) (fun m => S.G (com_125.mat_100 p (eq_zero_of_forall_lie_eq_zero c U α m - eq_zero_of_forall_lie_eq_zero c U α (m + 1))) n (m + 1)
          fun ω => E ω α)
      = prime_power_fiber_scaling_finset_sum (Finset.range n) (fun m => (c α m - c α (m + 1)) • S.G (Ari_102.Pri_101.recursive_weight_bound U) n (m + 1)
          fun ω => E ω α) :=
        Ari_102.PrimeLocalAnalysis.finset_sum_character_congr_1 fun m hm => by
          rw [weight_step_eq_sub_smul hUI α m, S.eisenstein_series_scale hpf _ (Finset.mem_range.1 hm) h_loc_10509]
    _ = prime_power_fiber_scaling_finset_sum Finset.univ (fun j : Fin n => (c α j - c α (j + 1)) • S.G (Ari_102.Pri_101.recursive_weight_bound U) n (j + 1)
          fun ω => E ω α) :=
        Ari_102.PrimeLocalAnalysis.PrimeAverages.sum_character_range_eq_univ (S.cone_additive_and_bounded h_loc_10509).1
          fun j hj => Cone.smul _ (Cone.gen (Or.inl ⟨_, _, hpf, hj, rfl⟩))
    _ = _ := rfl

private theorem sum_sub_succ_add_last (f : ℕ → ℝ≥0) (hf : Antitone f) {k : ℕ} (m : ℕ) (hm : k ≤ m) :
    ∑ q ∈ Finset.Ico k m, (f q - f (q + 1)) + f m = f k := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m global_bound_of_local_estimates_1 ih =>
    rw [Finset.sum_Ico_succ_top global_bound_of_local_estimates_1, add_assoc, tsub_add_cancel_of_le (hf (Nat.le_succ m)), ih]

theorem coefficient_relation_eventually_eq {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : coefficient_level_condition n c) (i : Fin (r + 1)) (j : ℕ) :
    ∑ q ∈ (Finset.univ : Finset (Fin n)).filter (fun q : Fin n => j ≤ (q : ℕ)), ExtendedRiemannHypothesis_1.PrimeMeasureTheory.exi_102 n c (i, q) = c i j := by
  have hq : ∀ q : Fin n, (if j ≤ (q : ℕ) then ExtendedRiemannHypothesis_1.PrimeMeasureTheory.exi_102 n c (i, q) else 0) =
      (fun m : ℕ => if j ≤ m then c i m - c i (m + 1) else 0) q := fun _ => rfl
  rw [Finset.sum_filter, Finset.sum_congr rfl fun q _ => hq q,
    Fin.sum_univ_eq_sum_range (fun m : ℕ => if j ≤ m then c i m - c i (m + 1) else 0) n,
    ← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun m => j ≤ m) = Finset.Ico j n := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact and_comm
  rw [hs]
  by_cases hj : j ≤ n
  · have h := sum_sub_succ_add_last (c i) (hc.1 i) n hj
    rwa [hc.2 i n le_rfl, add_zero] at h
  · push_neg at hj
    rw [Finset.Ico_eq_empty_of_le hj.le, Finset.sum_empty, hc.2 i j hj.le]

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory
