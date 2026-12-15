module

public import P.ExistsSeqLiftWithAlgebraicExtension_M03765

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace Ari_102.Had_100.FiniteApproximation
variable {X : Type*} [MetricSpace X] [Had_100 X]

def real_function_condition_1 (f : X → ℝ) : Prop := ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1,
  f (exists_iterate_stable_prime_subset x y t) ≤ (1 - t) * f x + t * f y - t * (1 - t) * dist x y ^ 2

private theorem add_le_of_unit_interval_bound {a b D : ℝ} (h : ∀ t ∈ Set.Ioc (0:ℝ) 1, a + (1 - t) * D ≤ b) : a + D ≤ b := by
  have hc : Continuous fun t : ℝ => a + (1 - t) * D := by fun_prop
  have ht : Tendsto (fun t : ℝ => a + (1 - t) * D) (𝓝[>] 0) (𝓝 (a + (1 - 0) * D)) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto ht (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) h)
  simpa using this

theorem real_function_condition_1.minimizer_squared_distance_bound {K : Set X} (hK : admissible_measure_set K) {f : X → ℝ} (hf : real_function_condition_1 f) {p : X} (hp : p ∈ K)
    (stable_subspace_of_commuting_span : ∀ y ∈ K, f p ≤ f y) {y : X} (hy : y ∈ K) : f p + dist p y ^ 2 ≤ f y := by
  refine add_le_of_unit_interval_bound fun t ht => ?_
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have h := (stable_subspace_of_commuting_span _ (hK p hp y hy t ht')).trans (hf p y t ht')
  refine le_of_mul_le_mul_left ?_ ht.1
  linarith

theorem real_function_condition_1.dist_le_of_approx_minimizers {K : Set X} (hK : admissible_measure_set K) {f : X → ℝ} (hf : real_function_condition_1 f) {m ε : ℝ} (hε : 0 ≤ ε)
    (hm : ∀ y ∈ K, m ≤ f y) {y z : X} (hy : y ∈ K) (hz : z ∈ K) (hfy : f y ≤ m + ε ^ 2) (hfz : f z ≤ m + ε ^ 2) :
    dist y z ≤ 2 * ε := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := (hm _ (hK y hy z hz _ ht)).trans (hf y z _ ht)
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  linarith

theorem real_function_condition_1.lower_semicontinuous_minimum_attained {K : Set X} (hK : NonemptyClosedConvexSet K) {f : X → ℝ} (hf : real_function_condition_1 f)
    (hl : ∀ c, IsClosed {y | f y ≤ c}) (h0 : ∀ y, 0 ≤ f y) : ∃ p ∈ K, ∀ y ∈ K, f p ≤ f y := by
  have hb : BddBelow (f '' K) := ⟨0, by rintro _ ⟨y, -, rfl⟩; exact h0 y⟩
  set m := sInf (f '' K) with h_arg_5314
  have hm : ∀ y ∈ K, m ≤ f y := fun y hy => csInf_le hb ⟨y, hy, rfl⟩
  set ε : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1) with h_arg_3884
  have hε0 : ∀ n, 0 < ε n := fun n => Nat.one_div_pos_of_nat
  have hgt_100 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h_loc_15535 : ∀ {N n : ℕ}, N ≤ n → ε n ^ 2 ≤ ε N ^ 2 := fun h =>
    pow_le_pow_left₀ (hε0 _).le (Nat.one_div_le_one_div h) 2
  have hex : ∀ n, ∃ y ∈ K, f y ≤ m + ε n ^ 2 := fun n => by
    have hlt : sInf (f '' K) < m + ε n ^ 2 := lt_add_of_pos_right m (pow_pos (hε0 n) 2)
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hK.ne.image f) hlt
    exact ⟨y, hy, hlt.le⟩
  choose u h_loc_12531 hu using hex
  have h_loc_12846 : ∀ {N n : ℕ}, N ≤ n → f (u n) ≤ m + ε N ^ 2 := fun h => (hu _).trans (by linarith [h_loc_15535 h])
  have h_loc_17199 : CauchySeq u := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * ε N) (fun n k N hn hk => ?_) (by simpa using hgt_100.const_mul 2)
    exact hf.dist_le_of_approx_minimizers hK.convex (hε0 N).le hm (h_loc_12531 n) (h_loc_12531 k) (h_loc_12846 hn) (h_loc_12846 hk)
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete h_loc_17199
  refine ⟨p, hK.closed.mem_of_tendsto hp (.of_forall h_loc_12531), fun y hy => le_trans ?_ (hm y hy)⟩
  have hN : ∀ N, f p ≤ m + ε N ^ 2 := fun N =>
    (hl _).mem_of_tendsto hp (eventually_atTop.2 ⟨N, fun n hn => h_loc_12846 hn⟩)
  have ht : Tendsto (fun N => m + ε N ^ 2) atTop (𝓝 (m + 0 ^ 2)) := (hgt_100.pow 2).const_add m
  simpa using ge_of_tendsto' ht hN

theorem real_function_condition_1.exists_integral_derivation_witness {K : Set X} (hK : NonemptyClosedConvexSet K) {f : X → ℝ} (hf : real_function_condition_1 f)
    (hl : ∀ c, IsClosed {y | f y ≤ c}) (h0 : ∀ y, 0 ≤ f y) : ∃ p ∈ K, ∀ y ∈ K, f p + dist p y ^ 2 ≤ f y := by
  obtain ⟨p, hp, stable_subspace_of_commuting_span⟩ := hf.lower_semicontinuous_minimum_attained hK hl h0
  exact ⟨p, hp, fun y hy => hf.minimizer_squared_distance_bound hK.convex hp stable_subspace_of_commuting_span hy⟩

theorem bounded_lie_equations (K : Set X) (x : X) : ∃ p : X, NonemptyClosedConvexSet K →
    p ∈ K ∧ ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 := by
  by_cases hK : NonemptyClosedConvexSet K
  · have hf : real_function_condition_1 fun y => dist x y ^ 2 := fun y z t ht => dist_sq_geodesic_le y z x ht
    obtain ⟨p, hp, h⟩ := hf.exists_integral_derivation_witness hK (fun c => isClosed_le (by fun_prop) continuous_const)
      fun y => by positivity
    exact ⟨p, fun _ => ⟨hp, h⟩⟩
  · exact ⟨x, fun h => absurd h hK⟩

theorem weighted_squared_distance_convexity {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : real_function_condition_1 fun z => ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  intro y z t ht
  have hle : ∑ i ∈ s, w i * dist (exists_iterate_stable_prime_subset y z t) (x i) ^ 2 ≤ ∑ i ∈ s, ((1 - t) * (w i * dist y (x i) ^ 2) +
      t * (w i * dist z (x i) ^ 2) - t * (1 - t) * dist y z ^ 2 * w i) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h := mul_le_mul_of_nonneg_left (dist_sq_geodesic_le y z (x i) ht) (h0 i hi)
    rw [dist_comm (x i), dist_comm (x i), dist_comm (x i)] at h
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    h1, mul_one] at hle
  exact hle

theorem barycenter_variance_inequality {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : ∃ b : X,
    (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → ∀ z,
      dist z b ^ 2 + ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  by_cases h : (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1
  · obtain ⟨b, -, hb⟩ := (weighted_squared_distance_convexity s w x h.1 h.2).exists_integral_derivation_witness NonemptyClosedConvexSet.exists_etale_algebra_of_polynomials
      (fun c => isClosed_le (by fun_prop) continuous_const)
      fun y => Finset.sum_nonneg fun i hi => mul_nonneg (h.1 i hi) (sq_nonneg _)
    refine ⟨b, fun _ _ z => ?_⟩
    have := hb z trivial
    rw [dist_comm z b]
    linarith
  · exact ⟨Classical.arbitrary X, fun h0 h1 => absurd ⟨h0, h1⟩ h⟩

end Ari_102.Had_100.FiniteApproximation
