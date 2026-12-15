module
public import P.PrimeProfilePairingComm_M79343

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeWeights_5
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

theorem interlaced_family_estimate (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p)
    {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, nonnegative_function_family_bound n (a v))
    (hc : ∀ v, nonnegative_function_family_bound n (c v)) (hac : ∀ v i, ∀ μ ∈ ima_100 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) (i : ℕ) :
    pri_101 p (com_125.mat_100 p (combine_point_weights N a c i)) (recursive_weight_bound U) + pri_101 p (com_125.mat_100 p (aggregate_projective_profiles N a c i)) (recursive_weight_bound U) =
      ∑ v ∈ N, (pri_101 p (com_125.mat_100 p (a v i)) (recursive_weight_bound U) + pri_101 p (com_125.mat_100 p (c v i)) (recursive_weight_bound U)) := by
  have hA := nonnegative_bound_combine hW ha hc hac (N := N)
  have hC := aggregate_profile_bound hW ha hc hac (N := N)
  have hγ := bounded_measurable_recursive_weight hU hUI
  have h_loc_24996 : com_125.mat_100 p (combine_point_weights N a c i) + com_125.mat_100 p (aggregate_projective_profiles N a c i) =
      ∑ v ∈ N, (com_125.mat_100 p (a v i) + com_125.mat_100 p (c v i)) := by
    funext μ
    rw [Finset.sum_apply, Pi.add_apply]
    by_cases hμ : μ ∈ ima_100 p
    · simp only [com_125.mat_100, Set.indicator_of_mem hμ, Pi.add_apply]
      exact_mod_cast projective_aggregates_add ha hc hac i μ hμ
    · simp [com_125.mat_100, Set.indicator_of_notMem hμ]
  rw [prime_profile_pairing_comm_1, prime_profile_pairing_comm_1 (com_125.mat_100 p (aggregate_projective_profiles N a c i)), ← prime_profile_pairing_add_right_1 (profile_measurable_bounded_on_interval (hA.1 i) ⟨hA.2.1.choose, hA.2.1.choose_spec i⟩)
    (profile_measurable_bounded_on_interval (hC.1 i) ⟨hC.2.1.choose, hC.2.1.choose_spec i⟩) hγ, h_loc_24996,
    prime_pairing_sum_right hγ _ (fun v => (profile_measurable_bounded_on_interval ((ha v).1 i) ⟨(ha v).2.1.choose, (ha v).2.1.choose_spec i⟩).add
      (profile_measurable_bounded_on_interval ((hc v).1 i) ⟨(hc v).2.1.choose, (hc v).2.1.choose_spec i⟩))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [prime_profile_pairing_add_right_1 (profile_measurable_bounded_on_interval ((ha v).1 i) ⟨(ha v).2.1.choose, (ha v).2.1.choose_spec i⟩)
    (profile_measurable_bounded_on_interval ((hc v).1 i) ⟨(hc v).2.1.choose, (hc v).2.1.choose_spec i⟩) hγ, prime_profile_pairing_comm_1, prime_profile_pairing_comm_1 (recursive_weight_bound U)]

theorem pairing_recursive_congr_left {U : Set ℝ} {f f' : ℝ → ℝ≥0} (h : ∀ μ ∈ U, 0 < μ → f μ = f' μ) :
    pri_101 p f (recursive_weight_bound U) = pri_101 p f' (recursive_weight_bound U) := by
  unfold pri_101
  congr 1
  funext μ
  by_cases hμ : μ ∈ U
  · by_cases hpos : 0 < μ
    · rw [h μ hμ hpos]
    · have h0 : recursive_weight_bound U μ = 0 := by
        simp only [recursive_weight_bound, Set.indicator_of_mem hμ]
        exact Real.toNNReal_of_nonpos (not_lt.1 hpos)
      simp [h0]
  · have h0 : recursive_weight_bound U μ = 0 := by simp [recursive_weight_bound, hμ]
    simp [h0]

theorem pairing_recursive_add_smul {U : Set ℝ} (hU : MeasurableSet U) {f : ℝ → ℝ≥0} (hf : measurable_bounded_on_fundamental_interval p f) (t : ℝ≥0) :
    pri_101 p (f + t • recursive_weight_bound U) (recursive_weight_bound U) = pri_101 p f (recursive_weight_bound U) + t * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
  have hγ : measurable_bounded_on_fundamental_interval p (recursive_weight_bound U) := measurable_bounded_on_fundamental_interval.analytic_at_matrix_of.ind_100 hU
  rw [prime_profile_pairing_comm_1, prime_profile_pairing_add_right_1 hf (hγ.smul t) hγ, prime_profile_pairing_comm_1 (recursive_weight_bound U) f]
  congr 1
  unfold pri_101
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

theorem prime_profile_pairing_sum_left {U : Set ℝ} (hU : MeasurableSet U) {ι : Type} {f : ι → ℝ → ℝ≥0}
    (hf : ∀ v, measurable_bounded_on_fundamental_interval p (f v)) (s : Finset ι) :
    measurable_bounded_on_fundamental_interval p (∑ v ∈ s, f v) ∧ pri_101 p (∑ v ∈ s, f v) (recursive_weight_bound U) = ∑ v ∈ s, pri_101 p (f v) (recursive_weight_bound U) := by
  classical
  have hγ : measurable_bounded_on_fundamental_interval p (recursive_weight_bound U) := measurable_bounded_on_fundamental_interval.analytic_at_matrix_of.ind_100 hU
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by rw [Finset.sum_empty]; exact measurable_bounded_on_fundamental_interval.const (p := p) 0, ?_⟩
    simp [pri_101]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    refine ⟨(hf j).add ih.1, ?_⟩
    rw [prime_profile_pairing_comm_1, prime_profile_pairing_add_right_1 (hf j) ih.1 hγ, prime_profile_pairing_comm_1, prime_profile_pairing_comm_1 (recursive_weight_bound U), ih.2]

theorem interlaced_family_estimate_1 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ}
    {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, nonnegative_function_family_bound n (a v))
    (hc : ∀ v, nonnegative_function_family_bound n (c v)) (hac : ∀ v i, ∀ μ ∈ ima_100 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (ω : OnePoint (ZMod p) → ℝ≥0) (hω : ∀ v ∈ N, ∀ μ ∈ U, a v m μ - c v m μ = ω v * μ.toNNReal)
    (hg : ∀ μ ∈ U, 0 < projective_family_weight N (a - c) m μ) :
    pri_101 p (com_125.mat_100 p (combine_point_weights N a c m)) (recursive_weight_bound U) + ∑ v ∈ N, pri_101 p (com_125.mat_100 p (a v m)) (recursive_weight_bound U) +
            2 * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) =
      pri_101 p (com_125.mat_100 p (aggregate_projective_profiles N a c m)) (recursive_weight_bound U) + ∑ v ∈ N, pri_101 p (com_125.mat_100 p (c v m)) (recursive_weight_bound U) +
        2 * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
  classical
  set Θ : ℝ≥0 := ∑ v ∈ N, min (ω v) 1 with hΘ
  set Ω : ℝ≥0 := ∑ v ∈ N, ω v with h_mem_2487
  have h_loc_18809 : MeasurableSet (ima_100 p) := measurable_set_prime_domain
  have hcp : ∀ v, measurable_bounded_on_fundamental_interval p (com_125.mat_100 p (c v m)) := fun v => by
    obtain ⟨hm', ⟨B, hB⟩, -, -⟩ := hc v
    exact measurable_bounded_on_fundamental_interval.ind_100 ⟨hm' m, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB m μ⟩⟩ h_loc_18809
  by_cases h0 : ∃ μ ∈ U, 0 < μ
  swap
  · push_neg at h0
    have hz : recursive_weight_bound U = 0 := funext fun μ => by
      by_cases hμ : μ ∈ U
      · simp [recursive_weight_bound, Set.indicator_of_mem hμ, Real.toNNReal_of_nonpos (h0 μ hμ)]
      · simp [recursive_weight_bound, hμ]
    simp [hz, pri_101]
  obtain ⟨μ₀, h_arg_1946, hμ₀⟩ := h0
  have eventually_det_norm_controls_sum : ∀ μ ∈ U, 0 < μ → ∀ v ∈ N, a v m μ = c v m μ + ω v * μ.toNNReal := by
    intro μ hμ _ v wed_100
    have h := tsub_add_cancel_of_le (hac v m μ (hUI hμ)).1
    rw [hω v wed_100 μ hμ] at h
    rw [← h, add_comm]
  have weight_difference_bound : ∀ μ ∈ U, 0 < μ →
      ((projective_family_weight N (a - c) m μ : ℝ≥0) : ℝ) = μ * (2 * (Θ : ℝ) - Ω - 2) ∧ 0 < 2 * (Θ : ℝ) - Ω - 2 := by
    intro μ hμ hpos
    have hX : (∑ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0))) - 2 * μ =
        μ * (2 * (Θ : ℝ) - Ω - 2) := by
      have wed_100 : ∀ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0)) =
          2 * (((min (ω v) 1 : ℝ≥0) : ℝ) * μ) - (ω v : ℝ) * μ := by
        intro v wed_100
        have e : (((a - c) v m μ : ℝ≥0) : ℝ) = (ω v : ℝ) * μ := by
          simp only [Pi.sub_apply]
          rw [hω v wed_100 μ hμ, NNReal.coe_mul, Real.coe_toNNReal _ hpos.le]
        rw [e, NNReal.coe_min, NNReal.coe_one, min_mul_of_nonneg _ _ hpos.le, one_mul]
      rw [Finset.sum_congr rfl wed_100, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
        hΘ, h_mem_2487, NNReal.coe_sum, NNReal.coe_sum]
      ring
    have hg' := hg μ hμ
    unfold projective_family_weight at hg' ⊢
    rw [hX] at hg' ⊢
    have h_lt_565 : 0 < μ * (2 * (Θ : ℝ) - Ω - 2) := Real.toNNReal_pos.1 hg'
    exact ⟨Real.coe_toNNReal _ h_lt_565.le, pos_of_mul_pos_right h_lt_565 hpos.le⟩
  have hpos := (weight_difference_bound μ₀ h_arg_1946 hμ₀).2
  have h_le_459 : Θ ≤ Ω := Finset.sum_le_sum fun v _ => min_le_left _ _
  have h_loc_13068 : (Θ : ℝ) ≤ Ω := by exact_mod_cast h_le_459
  have h_le_5806 : 1 ≤ Θ := by
    have : (1 : ℝ) ≤ Θ := by linarith [(Ω : ℝ≥0).2]
    exact_mod_cast this
  have h_le_1350 : Θ ≤ Ω + 1 := h_le_459.trans le_self_add
  have hS : ∀ μ ∈ U, 0 < μ → ((∑ v ∈ N, (a v m μ + c v m μ) : ℝ≥0) : ℝ) =
      2 * ((∑ v ∈ N, c v m μ : ℝ≥0) : ℝ) + Ω * μ := by
    intro μ hμ hp
    rw [Finset.sum_congr rfl fun v wed_100 => by rw [eventually_det_norm_controls_sum μ hμ hp v wed_100]]
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Real.coe_toNNReal _ hp.le, h_mem_2487,
      NNReal.coe_sum]
    ring
  have h_loc_4851 : ∀ μ ∈ U, 0 < μ → com_125.mat_100 p (combine_point_weights N a c m) μ =
      (∑ v ∈ N, com_125.mat_100 p (c v m)) μ + ((Θ - 1) • recursive_weight_bound U) μ := by
    intro μ hμ hp
    have h_loc_10706 := hUI hμ
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [com_125.mat_100, combine_point_weights, Set.indicator_of_mem h_loc_10706, recursive_weight_bound, Set.indicator_of_mem hμ]
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_add, hS μ hμ hp, (weight_difference_bound μ hμ hp).1, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_sub h_le_5806, Real.coe_toNNReal _ hp.le, NNReal.coe_sum]
    push_cast
    ring
  have hCe : ∀ μ ∈ U, 0 < μ → com_125.mat_100 p (aggregate_projective_profiles N a c m) μ =
      (∑ v ∈ N, com_125.mat_100 p (c v m)) μ + ((Ω + 1 - Θ) • recursive_weight_bound U) μ := by
    intro μ hμ hp
    have h_loc_10706 := hUI hμ
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [com_125.mat_100, aggregate_projective_profiles, Set.indicator_of_mem h_loc_10706, recursive_weight_bound, Set.indicator_of_mem hμ]
    have h_le_396 : projective_family_weight N (a - c) m μ ≤ ∑ v ∈ N, (a v m μ + c v m μ) := by
      rw [← NNReal.coe_le_coe, hS μ hμ hp, (weight_difference_bound μ hμ hp).1]
      have : (0 : ℝ) ≤ ((∑ v ∈ N, c v m μ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      nlinarith
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_sub h_le_396, hS μ hμ hp, (weight_difference_bound μ hμ hp).1, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_sub h_le_1350, Real.coe_toNNReal _ hp.le, NNReal.coe_sum]
    push_cast
    ring
  have hae : ∀ v ∈ N, pri_101 p (com_125.mat_100 p (a v m)) (recursive_weight_bound U) = pri_101 p (com_125.mat_100 p (c v m)) (recursive_weight_bound U) + ω v * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
    intro v wed_100
    rw [← pairing_recursive_add_smul hU (hcp v) (ω v)]
    refine pairing_recursive_congr_left fun μ hμ hp => ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [com_125.mat_100, Set.indicator_of_mem (hUI hμ), recursive_weight_bound, Set.indicator_of_mem hμ]
    exact eventually_det_norm_controls_sum μ hμ hp v wed_100
  have hsum := prime_profile_pairing_sum_left (U := U) hU hcp N
  rw [pairing_recursive_congr_left (f' := (∑ v ∈ N, com_125.mat_100 p (c v m)) + (Θ - 1) • recursive_weight_bound U) h_loc_4851,
    pairing_recursive_congr_left (f' := (∑ v ∈ N, com_125.mat_100 p (c v m)) + (Ω + 1 - Θ) • recursive_weight_bound U) hCe, pairing_recursive_add_smul hU hsum.1, pairing_recursive_add_smul hU hsum.1, hsum.2,
    Finset.sum_congr rfl hae, Finset.sum_add_distrib, ← Finset.sum_mul, NNReal.coe_sub h_le_5806,
    NNReal.coe_sub h_le_1350, NNReal.coe_add, hΘ, h_mem_2487, NNReal.coe_sum, NNReal.coe_sum]
  push_cast
  ring

end com_125.PrimeWeights_5
