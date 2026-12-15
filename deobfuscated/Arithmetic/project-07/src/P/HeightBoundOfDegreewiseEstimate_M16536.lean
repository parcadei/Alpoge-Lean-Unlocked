module

public import P.ExistsHermitianQuadraticPotential_M77540

@[expose] public section

open Filter Topology Set
namespace Ari_102.Had_100.NormLimits
variable {X : Type*} [MetricSpace X] [Had_100 X]

def ultrafilter_bounded (z x y : X) (t : ℝ) : Prop :=
  dist z (exists_iterate_stable_prime_subset x y t) ^ 2 = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

theorem ultrafilter_bounded.symm {z x y : X} {t : ℝ} (h : ultrafilter_bounded z x y t) (ht : t ∈ Icc (0:ℝ) 1) : ultrafilter_bounded z y x (1 - t) := by
  rw [ultrafilter_bounded, ← interpolate_swap x y ht, h, dist_comm y x]
  ring

theorem ultrafilter_bounded.hei_100 {z x y : X} {τ t : ℝ} (h : ultrafilter_bounded z x y τ) (h0 : 0 < τ) (hle : τ ≤ t) (h1 : t ≤ 1) :
    ultrafilter_bounded z x y t := by
  have htp : 0 < t := h0.trans_le hle
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨htp.le, h1⟩
  obtain ⟨r, rfl⟩ : ∃ r, τ = r * t := ⟨τ / t, by field_simp⟩
  have hr0 : 0 < r := (mul_pos_iff_of_pos_right htp).1 h0
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨hr0.le, le_of_mul_le_mul_right (by linarith) htp⟩
  have e := segment_segment x y (left_mem_Icc.2 zero_le_one) ht hr
  rw [segment_zero, mul_zero, zero_add] at e
  have uniform_point_valuation_bound := dist_sq_geodesic_le x (exists_iterate_stable_prime_subset x y t) z hr
  rw [e, h, dist_interpolate_1 x y ht] at uniform_point_valuation_bound
  exact le_antisymm (dist_sq_geodesic_le x y z ht) (le_of_mul_le_mul_left (by linarith) hr0)

theorem ultrafilter_bounded.all {z x y : X} {τ t : ℝ} (h : ultrafilter_bounded z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ultrafilter_bounded z x y t := by
  rcases le_total τ t with hle | hle
  · exact h.hei_100 hτ.1 hle ht.2
  · have h' := (h.symm (Ioo_subset_Icc_self hτ)).hei_100 (t := 1 - t) (by linarith [hτ.2]) (by linarith)
      (by linarith [ht.1])
    simpa using h'.symm ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem ultrafilter_bounded.ultrafilter_bounded_half_rotate {z x y : X} (h : ultrafilter_bounded z x y (1 / 2)) : ultrafilter_bounded y z x (1 / 2) := by
  have analytic_coordinates_of_denominator_ne_zero : (1 / 3 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine le_antisymm (dist_sq_geodesic_le z x y half_characteristic_mem_level) ?_
  rw [ultrafilter_bounded] at h
  have hzu := dist_interpolate_1 z x half_characteristic_mem_level
  have hxu := dist_segment_right_1 z x half_characteristic_mem_level
  generalize exists_iterate_stable_prime_subset z x (1 / 2) = u at hzu hxu ⊢
  have hz := dist_sq_geodesic_le u y z analytic_coordinates_of_denominator_ne_zero
  have hx := dist_sq_geodesic_le u y x analytic_coordinates_of_denominator_ne_zero
  have hy := dist_segment_right_1 u y analytic_coordinates_of_denominator_ne_zero
  generalize exists_iterate_stable_prime_subset u y (1 / 3) = q at hz hx hy
  have hq := dist_sq_geodesic_le x y q half_characteristic_mem_level
  have h_loc_16003 := dist_triangle z q (exists_iterate_stable_prime_subset x y (1 / 2))
  have hP : 0 ≤ dist z (exists_iterate_stable_prime_subset x y (1 / 2)) := dist_nonneg
  generalize exists_iterate_stable_prime_subset x y (1 / 2) = p at h hq h_loc_16003 hP
  rw [hzu] at hz
  rw [dist_comm x u, hxu, dist_comm x q] at hx
  rw [hy] at hq
  rw [dist_comm y u, dist_comm y z, dist_comm y x]
  have hsq := pow_le_pow_left₀ hP h_loc_16003 2
  have h_loc_12721 : dist z q - 2 * dist q p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have h3 := pow_le_pow_left₀ hP (show dist z p ≤ 3 * dist q p by linarith) 2
  linarith

theorem one_half_mem_unit_interval : (1 / 2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem ultrafilter_bounded.mul_by_i {z x y : X} {τ t : ℝ} (h : ultrafilter_bounded z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ultrafilter_bounded y z x t := (h.all hτ half_characteristic_mem_level).ultrafilter_bounded_half_rotate.all one_half_mem_unit_interval ht

theorem geodesic_distance_estimate {x y z : X} {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (h : ultrafilter_bounded z x y τ) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : dist (exists_iterate_stable_prime_subset z x s) (exists_iterate_stable_prime_subset z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2 - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) := by
  have h₁ : ultrafilter_bounded y z x s := h.mul_by_i hτ hs
  have h₂ : ultrafilter_bounded y z x (1 / 2 * s) := h.mul_by_i hτ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have e := segment_segment z x (left_mem_Icc.2 zero_le_one) hs half_characteristic_mem_level
  rw [segment_zero, mul_zero, zero_add] at e
  have h₃ : ultrafilter_bounded y z (exists_iterate_stable_prime_subset z x s) (1 / 2) := by
    rw [ultrafilter_bounded, e, h₂, h₁, dist_interpolate_1 z x hs]
    ring
  have h₄ := (h₃.mul_by_i one_half_mem_unit_interval (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  rw [ultrafilter_bounded, ← interpolate_swap z y ht, dist_comm (exists_iterate_stable_prime_subset z x s) y, h₁, dist_comm (exists_iterate_stable_prime_subset z x s) z,
    dist_interpolate_1 z x hs] at h₄
  rw [h₄, dist_comm y z, dist_comm y x]
  ring

end Ari_102.Had_100.NormLimits
