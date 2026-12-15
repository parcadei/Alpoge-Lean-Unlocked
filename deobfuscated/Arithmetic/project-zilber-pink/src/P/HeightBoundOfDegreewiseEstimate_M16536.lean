module

public import P.ExistsHermitianQuadraticPotential_M77540

@[expose] public section

open Filter Topology Set
namespace Ari_102.Had_100.NormLimits
variable {X : Type*} [MetricSpace X] [Had_100 X]

def ultrafilter_bounded (z x y : X) (t : ℝ) : Prop :=
  dist z (exists_iterate_stable_prime_subset x y t) ^ 2 = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

theorem ultrafilter_bounded.symm {z x y : X} {t : ℝ} (h : ultrafilter_bounded z x y t) (ht : t ∈ Icc (0:ℝ) 1) :
    ultrafilter_bounded z y x (1 - t) := by
  unfold ultrafilter_bounded at *
  rw [← interpolate_swap x y ht, h, dist_comm y x]
  ring

theorem ultrafilter_bounded.hei_100 {z x y : X} {τ t : ℝ} (h : ultrafilter_bounded z x y τ) (h0 : 0 < τ) (hle : τ ≤ t)
    (h1 : t ≤ 1) : ultrafilter_bounded z x y t := by
  have exc_101 : 0 < t := h0.trans_le hle
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨exc_101.le, h1⟩
  obtain ⟨u, hu0, hu1, rfl⟩ : ∃ u, 0 < u ∧ u ≤ 1 ∧ τ = u * t :=
    ⟨τ / t, div_pos h0 exc_101, (div_le_one exc_101).2 hle, (div_mul_cancel₀ τ exc_101.ne').symm⟩
  have hg : exists_iterate_stable_prime_subset x (exists_iterate_stable_prime_subset x y t) u = exists_iterate_stable_prime_subset x y (u * t) := by
    simpa [segment_zero] using segment_segment x y (r := 0) ⟨le_rfl, zero_le_one⟩ ht ⟨hu0.le, hu1⟩
  have h2 := dist_sq_geodesic_le x (exists_iterate_stable_prime_subset x y t) z ⟨hu0.le, hu1⟩
  unfold ultrafilter_bounded at *
  rw [hg, dist_interpolate_1 x y ht, h] at h2
  exact le_antisymm (dist_sq_geodesic_le x y z ht) (le_of_mul_le_mul_left (by linarith) hu0)

theorem ultrafilter_bounded.all {z x y : X} {τ t : ℝ} (h : ultrafilter_bounded z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : ultrafilter_bounded z x y t := by
  rcases le_total τ t with hle | hle
  · exact h.hei_100 hτ.1 hle ht.2
  · have hs := (h.symm (Ioo_subset_Icc_self hτ)).hei_100 (t := 1 - t) (by linarith [hτ.2])
      (by linarith) (by linarith [ht.1])
    simpa using hs.symm ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma le_of_forall_small_positive {N E K : ℝ} (h : ∀ t ∈ Ioc (0:ℝ) 1, N ≤ E + t * K) : N ≤ E := by
  refine ge_of_tendsto (?_ : Tendsto (fun t : ℝ => E + t * K) (𝓝[>] 0) (𝓝 E)) ?_
  · exact ((by fun_prop : Continuous fun t : ℝ => E + t * K).tendsto' 0 E (by simp)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht using h t ht

theorem one_half_mem_unit_interval : (1 / 2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem ultrafilter_bounded.ultrafilter_bounded_half_rotate {z x y : X} (h : ultrafilter_bounded z x y (1 / 2)) : ultrafilter_bounded y z x (1 / 2) := by
  unfold ultrafilter_bounded
  refine le_antisymm (dist_sq_geodesic_le z x y half_characteristic_mem_level) ?_
  apply le_of_forall_small_positive (K := dist y (exists_iterate_stable_prime_subset z x (1 / 2)) * dist x y
    + (dist z y ^ 2 + 3 * dist x y ^ 2 - dist z x ^ 2) / 4)
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self ht
  obtain ⟨p, hp⟩ : ∃ p, p = exists_iterate_stable_prime_subset x y t := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = exists_iterate_stable_prime_subset z p (1 / 2) := ⟨_, rfl⟩
  have hE : dist z p ^ 2
      = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
    hp ▸ h.all one_half_mem_unit_interval ht'
  have hxp : dist x p = t * dist x y := hp ▸ dist_interpolate_1 x y ht'
  have hX := dist_sq_geodesic_le z p x half_characteristic_mem_level
  have hL := dist_sq_geodesic_le x y r ht'
  have hrp : dist r p = (1 - 1 / 2) * dist z p := hr ▸ dist_segment_right_1 z p half_characteristic_mem_level
  have hrn : dist r (exists_iterate_stable_prime_subset z x (1 / 2)) ≤ 1 / 2 * dist p x := hr ▸ dist_interpolate_right z p x half_characteristic_mem_level
  rw [← hp, hrp] at hL
  rw [← hr, hxp, dist_comm x z, dist_comm x r] at hX
  have h_loc_19316 : (1 - 1 / 2) * dist z y ^ 2 + 1 / 2 * ((1 - t) * dist x y) ^ 2
      - 1 / 2 * (1 - 1 / 2) * dist z p ^ 2 ≤ dist y r ^ 2 := by
    refine le_of_mul_le_mul_left ?_ ht.1
    rw [dist_comm r y] at hL
    nlinarith [hL, mul_le_mul_of_nonneg_left hX (sub_nonneg.2 ht.2), hE]
  have h_loc_16003 : dist y r ≤ dist y (exists_iterate_stable_prime_subset z x (1 / 2)) + 1 / 2 * (t * dist x y) := by
    linarith [dist_triangle y (exists_iterate_stable_prime_subset z x (1 / 2)) r, dist_comm r (exists_iterate_stable_prime_subset z x (1 / 2)), dist_comm p x]
  rw [dist_comm y z, dist_comm y x]
  nlinarith [pow_le_pow_left₀ dist_nonneg h_loc_16003 2, h_loc_19316, hE]

theorem ultrafilter_bounded.mul_by_i {z x y : X} {τ t : ℝ} (h : ultrafilter_bounded z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : ultrafilter_bounded y z x t :=
  (h.all hτ half_characteristic_mem_level).ultrafilter_bounded_half_rotate.all one_half_mem_unit_interval ht

theorem geodesic_distance_estimate {x y z : X} {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (h : ultrafilter_bounded z x y τ) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : dist (exists_iterate_stable_prime_subset z x s) (exists_iterate_stable_prime_subset z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2
        - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) := by
  have det_eq_weight_two_minor : s / 2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hg : exists_iterate_stable_prime_subset z (exists_iterate_stable_prime_subset z x s) (1 / 2) = exists_iterate_stable_prime_subset z x (s / 2) := by
    simpa [segment_zero, div_eq_inv_mul] using
      segment_segment z x (r := 0) ⟨le_rfl, zero_le_one⟩ hs half_characteristic_mem_level
  have e2 : dist y (exists_iterate_stable_prime_subset z x s) ^ 2 = _ := h.mul_by_i hτ hs
  have hA : ultrafilter_bounded y z (exists_iterate_stable_prime_subset z x s) (1 / 2) := by
    have e1 : dist y (exists_iterate_stable_prime_subset z x (s / 2)) ^ 2 = _ := h.mul_by_i hτ det_eq_weight_two_minor
    unfold ultrafilter_bounded
    rw [hg, e1, e2, dist_interpolate_1 z x hs]
    ring
  have hR : dist (exists_iterate_stable_prime_subset z x s) (exists_iterate_stable_prime_subset y z (1 - t)) ^ 2 = _ :=
    hA.mul_by_i one_half_mem_unit_interval ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [interpolate_swap z y ht, hR, dist_comm (exists_iterate_stable_prime_subset z x s) y, e2, dist_comm (exists_iterate_stable_prime_subset z x s) z,
    dist_interpolate_1 z x hs, dist_comm y z, dist_comm y x]
  ring

end Ari_102.Had_100.NormLimits
