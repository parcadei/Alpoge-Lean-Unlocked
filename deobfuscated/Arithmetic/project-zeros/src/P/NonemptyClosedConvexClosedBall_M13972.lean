module

public import P.MulVolumeBallLeLintegralOfCircleAverag_M79399
public import P.DistNormalizeLeOfZero_M88122

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ExtendedRiemannHypothesis_1.Local_1.FiniteNonnegativeSum
open Ari_102 Ari_102.Had_100

variable {X : Type*} [MetricSpace X] [Had_100 X] [Nonempty X] {ι : Type*}

omit [Nonempty X] in
theorem nonempty_closed_convex_closed_ball (x : X) {r : ℝ} (hr : 0 ≤ r) : NonemptyClosedConvexSet (Metric.closedBall x r) where
  closed := Metric.isClosed_closedBall
  convex := by
    intro p hp q hq t ht
    have h := dist_sq_geodesic_le p q x ht
    rw [Metric.mem_closedBall, dist_comm] at hp hq ⊢
    have hp2 : dist x p ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hp 2
    have rat_norm_inv_two_le_one : dist x q ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hq 2
    have exc_101 : 0 ≤ t := ht.1
    have mem_base_of_mem_dvr_localizations : 0 ≤ 1 - t := by linarith [ht.2]
    have hpq : 0 ≤ t * (1 - t) * dist p q ^ 2 := by positivity
    have h2 : dist x (exists_iterate_stable_prime_subset p q t) ^ 2 ≤ r ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hp2 mem_base_of_mem_dvr_localizations, mul_le_mul_of_nonneg_left rat_norm_inv_two_le_one exc_101]
    exact (pow_le_pow_iff_left₀ dist_nonneg hr (by norm_num)).1 h2
  ne := ⟨x, Metric.mem_closedBall_self hr⟩

theorem convex_lipschitz_weight_estimate {K : Set X} (hK : NonemptyClosedConvexSet K) {s : Finset ι} (hs : s.Nonempty) {x : ι → X}
    (hx : ∀ k ∈ s, x k ∈ K) {β : ι → X → ℝ} {ρ δ ε A : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hlip : ∀ k ∈ s, ∀ p ∈ K, ∀ q ∈ K, |β k p - β k q| ≤ Real.sqrt (ρ + δ) * dist p q)
    (h_loc_21451 : ∑ k ∈ s, β k (mul_volume_ball_le_lintegral_of_circle_average s x) ≤ (s.card : ℝ) * ε) (hβ : ∀ k ∈ s, A * ρ - ε ≤ β k (x k))
    {x' : X} (hx' : x' ∈ K) (hD : ∀ k ∈ s, dist x' (x k) ≤ A * Real.sqrt (ρ + δ)) :
    dist (mul_volume_ball_le_lintegral_of_circle_average s x) x' ^ 2 ≤ 3 * A ^ 2 * δ + 4 * A * ε := by
  have hpos : 0 < ρ + δ := by linarith
  have hL : 0 < Real.sqrt (ρ + δ) := Real.sqrt_pos.2 hpos
  have h_le_3103 : Real.sqrt (ρ + δ) ^ 2 = ρ + δ := Real.sq_sqrt hpos.le
  rcases le_or_gt (2 * ε) (A * ρ) with ha | ha
  · have h := convex_normalized_weight_estimate hK hs hx hL hlip h_loc_21451 hβ ha hD
    refine h.trans ?_
    rw [mul_pow, h_le_3103, div_pow, h_le_3103]
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpos]
    nlinarith [mul_nonneg (mul_nonneg hA hA) (mul_nonneg hδ.le hρ), mul_nonneg (mul_nonneg hA hA) (mul_nonneg hδ.le hδ.le),
      mul_nonneg (mul_nonneg hA hε) hδ.le, mul_nonneg hε hε]
  · have hr : 0 ≤ A * Real.sqrt (ρ + δ) := mul_nonneg hA hL.le
    have hB := nonempty_closed_convex_closed_ball x' hr
    have h_le_6544 : NonemptyClosedConvexSet (K ∩ Metric.closedBall x' (A * Real.sqrt (ρ + δ))) :=
      hK.intertwining_of_right_inverse hB ⟨x', hx', Metric.mem_closedBall_self hr⟩
    have hm := finite_average_mem h_le_6544 hs (fun k hk => ⟨hx k hk, by rw [Metric.mem_closedBall, dist_comm]; exact hD k hk⟩)
    have hd : dist (mul_volume_ball_le_lintegral_of_circle_average s x) x' ≤ A * Real.sqrt (ρ + δ) := hm.2
    have has_deriv_at_linear_mul_difference : dist (mul_volume_ball_le_lintegral_of_circle_average s x) x' ^ 2 ≤ (A * Real.sqrt (ρ + δ)) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
    rw [mul_pow, h_le_3103] at has_deriv_at_linear_mul_difference
    have : A * (A * ρ) ≤ A * (2 * ε) := mul_le_mul_of_nonneg_left ha.le hA
    nlinarith [mul_nonneg (mul_nonneg hA hA) hδ.le]

theorem place_chart_zero_estimate {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏) [Nonempty v.T.toCommensurableSublatticeFamily.X] {s : Finset ι}
    (hs : s.Nonempty) (c : ι → Mri_100 𝔏) (cm : Mri_100 𝔏) (x : ι → v.T.toCommensurableSublatticeFamily.X)
    (hx : ∀ k ∈ s, x k ∈ v.B ∧ v.compact_chart_density_gluing (x k) = 0) {ρ δ ε A : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hA : 0 ≤ A) (hc : ∀ k ∈ s, dist (c k) cm ≤ Real.sqrt (ρ + δ))
    (h_loc_21451 : ∑ k ∈ s, (v.b (c k) (mul_volume_ball_le_lintegral_of_circle_average s x) - v.b cm (mul_volume_ball_le_lintegral_of_circle_average s x)) ≤ (s.card : ℝ) * ε)
    (hβ : ∀ k ∈ s, A * ρ - ε ≤ v.b (c k) (x k) - v.b cm (x k))
    {x' : v.T.toCommensurableSublatticeFamily.X} (hx' : x' ∈ v.B ∧ v.compact_chart_density_gluing x' = 0)
    (hD : ∀ k ∈ s, dist x' (x k) ≤ A * Real.sqrt (ρ + δ)) :
    dist (mul_volume_ball_le_lintegral_of_circle_average s x) x' ^ 2 ≤ 3 * A ^ 2 * δ + 4 * A * ε := by
  refine convex_lipschitz_weight_estimate (K := {n ∈ v.B | v.compact_chart_density_gluing n = 0}) (β := fun k n => v.b (c k) n - v.b cm n)
    v.density_fiber_closed_convex hs hx hρ hδ hε hA ?_ h_loc_21451 hβ hx' hD
  intro k hk p hp q hq
  have h := (v.filtration_projection_properties (c k) cm).2.2.2.2 p q hp.2 hq.2
  have h2 : dist (c k).exists_maximal_ideal_of_valuation cm.exists_maximal_ideal_of_valuation ≤ Real.sqrt (ρ + δ) := (Mri_100.dist_normalize_le_of_zero v.pairing_singleton_eq_integral _ _).trans (hc k hk)
  exact h.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)

end ExtendedRiemannHypothesis_1.Local_1.FiniteNonnegativeSum

end
