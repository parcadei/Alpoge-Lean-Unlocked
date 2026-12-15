module

public import P.BaseEstimateOfNormTransform_M51174

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace FiniteAverage
variable {P : Type}

theorem distance_eq_of_distance_zero (F : MonotoneTensorFunctional P) {x y : P} (h : F.d x y = 0) (w : P) : F.d x w = F.d y w := by
  have h1 := F.dist_triangle_1 x y w
  have h2 := F.dist_triangle_1 y x w
  rw [F.dist_comm_1 y x] at h2
  linarith

theorem distance_eq_of_distance_zero_1 (F : MonotoneTensorFunctional P) {x y : P} (h : F.d x y = 0) (w : P) : F.d w x = F.d w y := by
  rw [F.dist_comm_1 w x, F.dist_comm_1 w y, distance_eq_of_distance_zero F h]

theorem dist_eq_zero_of_sq_nonpos (F : MonotoneTensorFunctional P) {x y : P} (h : F.d x y ^ 2 ≤ 0) : F.d x y = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))

theorem distance_le_of_sq_le_sq (F : MonotoneTensorFunctional P) {x y : P} {b : ℝ} (hb : 0 ≤ b) (h : F.d x y ^ 2 ≤ b ^ 2) : F.d x y ≤ b :=
  (pow_le_pow_iff_left₀ (F.degree_nonneg_of_frame x y) hb two_ne_zero).1 h

theorem distance_convex_along_segment (F : MonotoneTensorFunctional P) {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) : F.d c z ≤ (1 - r) * F.d x z + r * F.d v z := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have uniform_point_valuation_bound := F.common_zero_iff_of_span_eq hr h₁ h₂ z
  have t1 := F.dist_triangle_1 x v z
  have t2 := F.dist_triangle_1 v x z
  rw [F.dist_comm_1 v x] at t2
  have hsq : (F.d x z - F.d v z) ^ 2 ≤ F.d x v ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hr.1 h0)
  refine distance_le_of_sq_le_sq F (add_nonneg (mul_nonneg h0 (F.degree_nonneg_of_frame ..)) (mul_nonneg hr.1 (F.degree_nonneg_of_frame ..))) ?_
  nlinarith

variable (G : GeodesicTensorFunctional P)

theorem dist_interpolate (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : G.d p (G.exists_iterate_stable_prime_subset p q r) = r * G.d p q :=
  (G.dist_interpolate_2 p q r hr).1

theorem dist_interpolate_right_1 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : G.d (G.exists_iterate_stable_prime_subset p q r) q = (1 - r) * G.d p q :=
  (G.dist_interpolate_2 p q r hr).2

theorem dist_interpolate_zero (p q : P) : G.d (G.exists_iterate_stable_prime_subset p q 0) p = 0 := by
  rw [G.dist_comm_1, dist_interpolate G p q ⟨le_rfl, zero_le_one⟩, zero_mul]

theorem dist_sq_le_of_geodesic_interpolation (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : P) :
    G.d (G.exists_iterate_stable_prime_subset p q r) z ^ 2 ≤ (1 - r) * G.d p z ^ 2 + r * G.d q z ^ 2 - r * (1 - r) * G.d p q ^ 2 :=
  G.common_zero_iff_of_span_eq hr (dist_interpolate G p q hr) (dist_interpolate_right_1 G p q hr) z

theorem distance_to_interpolation_eq_zero {p q c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : G.d p c ≤ r * G.d p q)
    (h₂ : G.d c q ≤ (1 - r) * G.d p q) : G.d c (G.exists_iterate_stable_prime_subset p q r) = 0 := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have uniform_point_valuation_bound := dist_sq_le_of_geodesic_interpolation G p q hr c
  rw [G.dist_comm_1 q c] at uniform_point_valuation_bound
  have s1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.degree_nonneg_of_frame ..) h₁ 2) h0
  have s2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.degree_nonneg_of_frame ..) h₂ 2) hr.1
  rw [G.dist_comm_1]
  exact dist_eq_zero_of_sq_nonpos _ (by nlinarith)

theorem dist_geodesic (p q : P) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.exists_iterate_stable_prime_subset p q r) (G.exists_iterate_stable_prime_subset p q s) = |r - s| * G.d p q := by
  have hD := G.degree_nonneg_of_frame p q
  refine le_antisymm (distance_le_of_sq_le_sq _ (mul_nonneg (abs_nonneg _) hD) ?_) ?_
  · have uniform_point_valuation_bound := dist_sq_le_of_geodesic_interpolation G p q hr (G.exists_iterate_stable_prime_subset p q s)
    rw [dist_interpolate G p q hs, G.dist_comm_1 q, dist_interpolate_right_1 G p q hs] at uniform_point_valuation_bound
    rw [mul_pow, sq_abs]
    linarith
  · have t1 := G.dist_triangle_1 p (G.exists_iterate_stable_prime_subset p q r) (G.exists_iterate_stable_prime_subset p q s)
    have t2 := G.dist_triangle_1 p (G.exists_iterate_stable_prime_subset p q s) (G.exists_iterate_stable_prime_subset p q r)
    rw [dist_interpolate G p q hs, dist_interpolate G p q hr] at t1 t2
    rw [G.dist_comm_1 (G.exists_iterate_stable_prime_subset p q s)] at t2
    rw [← abs_of_nonneg hD, ← abs_mul, abs_le]
    constructor <;> linarith

theorem interpolation_distance_le_mul (p q q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.exists_iterate_stable_prime_subset p q r) (G.exists_iterate_stable_prime_subset p q' r) ≤ r * G.d q q' := by
  have h1 := dist_sq_le_of_geodesic_interpolation G p q hr (G.exists_iterate_stable_prime_subset p q' r)
  have h2 := mul_le_mul_of_nonneg_left (dist_sq_le_of_geodesic_interpolation G p q' hr q) hr.1
  rw [dist_interpolate G p q' hr, G.dist_comm_1 q] at h1
  rw [G.dist_comm_1 q' q] at h2
  exact distance_le_of_sq_le_sq _ (mul_nonneg hr.1 (G.degree_nonneg_of_frame ..)) (by linarith)

theorem interpolation_dist_le_left (p p' q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.exists_iterate_stable_prime_subset p q r) (G.exists_iterate_stable_prime_subset p' q r) ≤ (1 - r) * G.d p p' := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have h1 := dist_sq_le_of_geodesic_interpolation G p q hr (G.exists_iterate_stable_prime_subset p' q r)
  have h2 := mul_le_mul_of_nonneg_left (dist_sq_le_of_geodesic_interpolation G p' q hr p) h0
  rw [G.dist_comm_1 q, dist_interpolate_right_1 G p' q hr, G.dist_comm_1 p] at h1
  rw [G.dist_comm_1 p' p, G.dist_comm_1 q p] at h2
  exact distance_le_of_sq_le_sq _ (mul_nonneg h0 (G.degree_nonneg_of_frame ..)) (by linarith)

theorem interpolation_distance_convex (p q p' q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.exists_iterate_stable_prime_subset p q r) (G.exists_iterate_stable_prime_subset p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' := by
  have t := G.dist_triangle_1 (G.exists_iterate_stable_prime_subset p q r) (G.exists_iterate_stable_prime_subset p q' r) (G.exists_iterate_stable_prime_subset p' q' r)
  linarith [interpolation_distance_le_mul G p q q' hr, interpolation_dist_le_left G p p' q' hr]

theorem convex_distance_along_segment (a b q : P) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.exists_iterate_stable_prime_subset a b s) := by
  refine ⟨convex_Icc 0 1, fun s hs t ht α β hα hβ hsum => ?_⟩
  have hm : α • s + β • t ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hs ht hα hβ hsum
  obtain rfl : α = 1 - β := by linarith
  simp only [smul_eq_mul] at hm ⊢
  rw [G.dist_comm_1 q, G.dist_comm_1 q, G.dist_comm_1 q]
  refine distance_convex_along_segment _ ⟨hβ, by linarith⟩ ?_ ?_ q
  · rw [dist_geodesic G a b hs hm, dist_geodesic G a b hs ht, show s - ((1 - β) * s + β * t) = β * (s - t) by ring,
      abs_mul, abs_of_nonneg hβ, mul_assoc]
  · rw [dist_geodesic G a b hm ht, dist_geodesic G a b hs ht,
      show (1 - β) * s + β * t - t = (1 - β) * (s - t) by ring, abs_mul, abs_of_nonneg hα, mul_assoc]

theorem differentiable_distance_along_path (a b q : P) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁) (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.exists_iterate_stable_prime_subset a b s)) r := by
  have hsub : Set.Ioo r₀ r₁ ⊆ Set.Icc (0 : ℝ) 1 := fun s hs => ⟨h0.trans hs.1.le, hs.2.le.trans h1⟩
  have hlip : LipschitzOnWith ⟨G.d a b, G.degree_nonneg_of_frame a b⟩ (fun s => G.d q (G.exists_iterate_stable_prime_subset a b s)) (Set.Ioo r₀ r₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    have t1 := G.dist_triangle_1 q (G.exists_iterate_stable_prime_subset a b s) (G.exists_iterate_stable_prime_subset a b t)
    have t2 := G.dist_triangle_1 q (G.exists_iterate_stable_prime_subset a b t) (G.exists_iterate_stable_prime_subset a b s)
    rw [G.dist_comm_1 (G.exists_iterate_stable_prime_subset a b t)] at t2
    rw [dist_geodesic G a b (hsub hs) (hsub ht), mul_comm] at t1 t2
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    exact ⟨(by linarith : -(G.d a b * |s - t|) ≤ _), (by linarith : _ ≤ G.d a b * |s - t|)⟩
  have hpos : MeasureTheory.volume (Set.Ioo r₀ r₁) ≠ 0 := by simpa using h
  obtain ⟨r, hr, hd⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (MeasureTheory.ae_restrict_of_ae hlip.ae_differentiableWithinAt_of_mem_real)
  exact ⟨r, hr, (hd hr).differentiableAt (Ioo_mem_nhds hr.1 hr.2)⟩

end FiniteAverage

end Ari_102
