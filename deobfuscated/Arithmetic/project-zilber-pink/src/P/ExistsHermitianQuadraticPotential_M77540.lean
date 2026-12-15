module

public import P.ExistsIterateStablePrimeSubset_M08252
public import P.GaloisFamilyEstimate_M27586

@[expose] public section

open Filter Topology Set
namespace Ari_102.Had_100.NormLimits
variable {X : Type*} [MetricSpace X] [Had_100 X]

private theorem one_sub_mem_unit_interval {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 1 - t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩

theorem interpolant_satisfies_polynomial_condition (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : polynomial_family_condition_at x y t (exists_iterate_stable_prime_subset x y t) :=
  fun z => dist_sq_geodesic_le x y z ht

theorem half_characteristic_mem_level : (1 / 2 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem dist_interpolate_1 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist x (exists_iterate_stable_prime_subset x y t) = t * dist x y := (interpolant_satisfies_polynomial_condition x y ht).left ht

theorem dist_segment_right_1 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (exists_iterate_stable_prime_subset x y t) y = (1 - t) * dist x y := (interpolant_satisfies_polynomial_condition x y ht).right ht

theorem dist_segment_points (x y : X) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (exists_iterate_stable_prime_subset x y s) (exists_iterate_stable_prime_subset x y t) = |s - t| * dist x y :=
  (interpolant_satisfies_polynomial_condition x y hs).galois_family_estimate (interpolant_satisfies_polynomial_condition x y ht) hs ht

theorem eq_segment_point_of_dist_le {x y p : X} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = exists_iterate_stable_prime_subset x y t := by
  have h := dist_sq_geodesic_le x y p ht
  rw [dist_comm p x] at h
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h₁ 2) (sub_nonneg.2 ht.2)
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h₂ 2) ht.1
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := p) (y := exists_iterate_stable_prime_subset x y t)])

theorem segment_zero (x y : X) : exists_iterate_stable_prime_subset x y 0 = x :=
  (eq_segment_point_of_dist_le ⟨le_rfl, zero_le_one⟩ (by simp) (by simp)).symm

theorem interpolate_swap (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : exists_iterate_stable_prime_subset x y t = exists_iterate_stable_prime_subset y x (1 - t) :=
  eq_segment_point_of_dist_le (one_sub_mem_unit_interval ht)
    (le_of_eq (by rw [dist_comm y, dist_segment_right_1 x y ht, dist_comm y x]))
    (le_of_eq (by rw [dist_comm _ x, dist_interpolate_1 x y ht, sub_sub_cancel, dist_comm y x]))

theorem mid_comm (x y : X) : mid x y = mid y x := by
  show exists_iterate_stable_prime_subset x y (1 / 2) = exists_iterate_stable_prime_subset y x (1 / 2)
  rw [interpolate_swap x y half_characteristic_mem_level]; norm_num

theorem dist_midpoint_sq_le (x y z : X) :
    dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  (dist_sq_geodesic_le x y z half_characteristic_mem_level).trans_eq (by ring)

theorem convex_combination_mem_unit_interval {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : (1 - t) * r + t * s ∈ Icc (0:ℝ) 1 :=
  ⟨by nlinarith [hr.1, hs.1, ht.1, ht.2], by nlinarith [hr.2, hs.2, ht.1, ht.2]⟩

theorem segment_segment (x y : X) {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : exists_iterate_stable_prime_subset (exists_iterate_stable_prime_subset x y r) (exists_iterate_stable_prime_subset x y s) t = exists_iterate_stable_prime_subset x y ((1 - t) * r + t * s) := by
  have h1 := dist_sq_geodesic_le (exists_iterate_stable_prime_subset x y r) (exists_iterate_stable_prime_subset x y s) x ht
  have h2 := dist_sq_geodesic_le (exists_iterate_stable_prime_subset x y r) (exists_iterate_stable_prime_subset x y s) y ht
  simp only [dist_segment_points x y hr hs, mul_pow, sq_abs, dist_interpolate_1 x y hr,
    dist_interpolate_1 x y hs, dist_comm y, dist_segment_right_1 x y hr, dist_segment_right_1 x y hs] at h1 h2
  have hu := convex_combination_mem_unit_interval hr hs ht
  refine eq_segment_point_of_dist_le hu (by nlinarith [mul_nonneg hu.1 (dist_nonneg (x := x) (y := y))]) ?_
  nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (dist_nonneg (x := x) (y := y))]

theorem map_interpolation {Y : Type*} [MetricSpace Y] [Had_100 Y] {f : X → Y} (hf : LipschitzWith 1 f)
    {x y : X} (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    f (exists_iterate_stable_prime_subset x y t) = exists_iterate_stable_prime_subset (f x) (f y) t :=
  eq_segment_point_of_dist_le ht ((hf.dist_le_mul _ _).trans (by simp [dist_interpolate_1 x y ht, h]))
    ((hf.dist_le_mul _ _).trans (by simp [dist_segment_right_1 x y ht, h]))

theorem dist_interpolate_right (x y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (exists_iterate_stable_prime_subset x y t) (exists_iterate_stable_prime_subset x y' t) ≤ t * dist y y' := by
  have h1 := dist_sq_geodesic_le x y (exists_iterate_stable_prime_subset x y' t) ht
  have h2 := dist_sq_geodesic_le x y' y ht
  rw [dist_comm (exists_iterate_stable_prime_subset x y' t) x, dist_interpolate_1 x y' ht, dist_comm (exists_iterate_stable_prime_subset x y' t) y] at h1
  rw [dist_comm y x] at h2
  rw [dist_comm]
  nlinarith [mul_le_mul_of_nonneg_left h2 ht.1, mul_nonneg ht.1 (dist_nonneg (x := y) (y := y')),
    dist_nonneg (x := exists_iterate_stable_prime_subset x y' t) (y := exists_iterate_stable_prime_subset x y t)]

theorem dist_geodesic_le (x y x' y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (exists_iterate_stable_prime_subset x y t) (exists_iterate_stable_prime_subset x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' := by
  have h := dist_interpolate_right y' x x' (one_sub_mem_unit_interval ht)
  rw [← interpolate_swap x y' ht, ← interpolate_swap x' y' ht] at h
  linarith [dist_triangle (exists_iterate_stable_prime_subset x y t) (exists_iterate_stable_prime_subset x y' t) (exists_iterate_stable_prime_subset x' y' t), dist_interpolate_right x y y' ht]

theorem tendsto_interval_family {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ))
    (h : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (hτ : τ ∈ Icc (0:ℝ) 1) : Tendsto (fun i => exists_iterate_stable_prime_subset (x i) (y i) (t i)) l (𝓝 (exists_iterate_stable_prime_subset a b τ)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx hy ht ⊢
  refine squeeze_zero (fun i => dist_nonneg) (fun i => ?_)
    (g := fun i => dist (x i) a + dist (y i) b + |t i - τ| * dist a b) ?_
  · nlinarith [dist_triangle (exists_iterate_stable_prime_subset (x i) (y i) (t i)) (exists_iterate_stable_prime_subset a b (t i)) (exists_iterate_stable_prime_subset a b τ), (h i).1,
      (h i).2, dist_geodesic_le (x i) (y i) a b (h i), dist_segment_points a b (h i) hτ,
      dist_nonneg (x := x i) (y := a), dist_nonneg (x := y i) (y := b)]
  · simpa [Real.dist_eq] using (hx.add hy).add (ht.mul_const (dist a b))

theorem weighted_four_point_inequality (x x' y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t * (1 - t) * (dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2)
      ≤ (1 - t) ^ 2 * dist x x' ^ 2 + t ^ 2 * dist y y' ^ 2 := by
  have hm1 := dist_sq_geodesic_le x' y x ht
  have par_101 := dist_sq_geodesic_le x' y y' ht
  rw [dist_comm y' x', dist_comm y' y] at par_101
  have hsq := pow_le_pow_left₀ dist_nonneg (dist_triangle_right x y' (exists_iterate_stable_prime_subset x' y t)) 2
  have exc_101 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  nlinarith [mul_le_mul_of_nonneg_left hsq exc_101, mul_le_mul_of_nonneg_left hm1 (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left par_101 ht.1,
    sq_nonneg ((1 - t) * dist x (exists_iterate_stable_prime_subset x' y t) - t * dist y' (exists_iterate_stable_prime_subset x' y t))]

theorem four_point_inequality (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  have h := weighted_four_point_inequality a b d c half_characteristic_mem_level
  rw [dist_comm a d, dist_comm d c] at h
  linarith

theorem exists_hermitian_quadratic_potential (x x' y y' : X) : dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' := by
  rcases eq_or_ne x x' with rfl | hA
  · simp
  rcases eq_or_ne y y' with rfl | hB
  · simp
  have hA := dist_pos.2 hA
  have hB := dist_pos.2 hB
  have hs : 0 < dist x x' + dist y y' := by positivity
  have h := weighted_four_point_inequality x x' y y' (t := dist x x' / (dist x x' + dist y y'))
    ⟨by positivity, (div_le_one hs).2 (by linarith)⟩
  rw [one_sub_div hs.ne', add_sub_cancel_left] at h
  field_simp at h
  nlinarith [mul_pos (mul_pos hA hB) (pow_pos hs 2)]

end Ari_102.Had_100.NormLimits
