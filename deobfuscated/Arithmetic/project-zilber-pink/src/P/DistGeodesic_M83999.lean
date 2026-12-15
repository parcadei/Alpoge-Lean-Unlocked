module

public import P.BaseEstimateOfNormTransform_M51174

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace FiniteAverage
variable {P : Type}

theorem distance_eq_of_distance_zero (F : MonotoneTensorFunctional P) {x y : P} (h : F.d x y = 0) (w : P) : F.d x w = F.d y w := by
  linarith [F.dist_triangle_1 x y w, F.dist_triangle_1 y x w, F.dist_comm_1 x y]

theorem distance_eq_of_distance_zero_1 (F : MonotoneTensorFunctional P) {x y : P} (h : F.d x y = 0) (w : P) : F.d w x = F.d w y := by
  rw [F.dist_comm_1 w x, F.dist_comm_1 w y, distance_eq_of_distance_zero F h]

theorem distance_le_of_sq_le_sq (F : MonotoneTensorFunctional P) {x y : P} {b : ℝ} (hb : 0 ≤ b) (h : F.d x y ^ 2 ≤ b ^ 2) :
    F.d x y ≤ b :=
  (pow_le_pow_iff_left₀ (F.degree_nonneg_of_frame x y) hb two_ne_zero).1 h

theorem distance_convex_along_segment (F : MonotoneTensorFunctional P) {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) : F.d c z ≤ (1 - r) * F.d x z + r * F.d v z := by
  have h1 := F.dist_triangle_1 x v z
  have h2 := F.dist_triangle_1 v x z
  have hab : (F.d x z - F.d v z) ^ 2 ≤ F.d x v ^ 2 := by
    nlinarith [F.dist_comm_1 v x, F.degree_nonneg_of_frame x v]
  have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  refine distance_le_of_sq_le_sq F (by nlinarith [F.degree_nonneg_of_frame x z, F.degree_nonneg_of_frame v z, hr.1]) ?_
  nlinarith [F.common_zero_iff_of_span_eq hr h₁ h₂ z, mul_nonneg (mul_nonneg hr.1 hr') (sub_nonneg.2 hab)]

variable (G : GeodesicTensorFunctional P)

theorem dist_interpolate (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d p (G.exists_iterate_stable_prime_subset p q r) = r * G.d p q :=
  (G.dist_interpolate_2 p q r hr).1

theorem dist_interpolate_right_1 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.exists_iterate_stable_prime_subset p q r) q = (1 - r) * G.d p q :=
  (G.dist_interpolate_2 p q r hr).2

theorem dist_interpolate_zero (p q : P) : G.d (G.exists_iterate_stable_prime_subset p q 0) p = 0 := by
  rw [G.dist_comm_1, dist_interpolate G p q ⟨le_rfl, zero_le_one⟩, zero_mul]

theorem dist_sq_le_of_geodesic_interpolation (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : P) :
    G.d (G.exists_iterate_stable_prime_subset p q r) z ^ 2 ≤
      (1 - r) * G.d p z ^ 2 + r * G.d q z ^ 2 - r * (1 - r) * G.d p q ^ 2 :=
  G.common_zero_iff_of_span_eq hr (dist_interpolate G p q hr) (dist_interpolate_right_1 G p q hr) z

theorem distance_to_interpolation_eq_zero {p q c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : G.d p c ≤ r * G.d p q)
    (h₂ : G.d c q ≤ (1 - r) * G.d p q) : G.d c (G.exists_iterate_stable_prime_subset p q r) = 0 := by
  have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have s₁ := pow_le_pow_left₀ (G.degree_nonneg_of_frame p c) h₁ 2
  have s₂ := pow_le_pow_left₀ (G.degree_nonneg_of_frame c q) h₂ 2
  have h := dist_sq_le_of_geodesic_interpolation G p q hr c
  rw [G.dist_comm_1 q c] at h
  rw [G.dist_comm_1]
  nlinarith [mul_le_mul_of_nonneg_left s₁ hr', mul_le_mul_of_nonneg_left s₂ hr.1,
    G.degree_nonneg_of_frame (G.exists_iterate_stable_prime_subset p q r) c]

theorem dist_geodesic (p q : P) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.exists_iterate_stable_prime_subset p q r) (G.exists_iterate_stable_prime_subset p q s) = |r - s| * G.d p q := by
  have h := dist_sq_le_of_geodesic_interpolation G p q hr (G.exists_iterate_stable_prime_subset p q s)
  rw [dist_interpolate G p q hs, G.dist_comm_1 q, dist_interpolate_right_1 G p q hs] at h
  refine le_antisymm (distance_le_of_sq_le_sq _ (mul_nonneg (abs_nonneg _) (G.degree_nonneg_of_frame p q)) ?_) ?_
  · rw [mul_pow, sq_abs]
    linarith
  · rw [← abs_of_nonneg (G.degree_nonneg_of_frame p q), ← abs_mul, sub_mul,
      ← dist_interpolate G p q hr, ← dist_interpolate G p q hs]
    have := G.dist_triangle_1 p (G.exists_iterate_stable_prime_subset p q s) (G.exists_iterate_stable_prime_subset p q r)
    have := G.dist_triangle_1 p (G.exists_iterate_stable_prime_subset p q r) (G.exists_iterate_stable_prime_subset p q s)
    have := G.dist_comm_1 (G.exists_iterate_stable_prime_subset p q s) (G.exists_iterate_stable_prime_subset p q r)
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem interpolation_distance_le_mul (p q q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.exists_iterate_stable_prime_subset p q r) (G.exists_iterate_stable_prime_subset p q' r) ≤ r * G.d q q' := by
  have h₁ := dist_sq_le_of_geodesic_interpolation G p q hr (G.exists_iterate_stable_prime_subset p q' r)
  have h₂ := dist_sq_le_of_geodesic_interpolation G p q' hr q
  rw [dist_interpolate G p q' hr, G.dist_comm_1 q] at h₁
  rw [G.dist_comm_1 q' q] at h₂
  refine distance_le_of_sq_le_sq _ (mul_nonneg hr.1 (G.degree_nonneg_of_frame q q')) ?_
  nlinarith [mul_le_mul_of_nonneg_left h₂ hr.1]

theorem interpolation_dist_le_left (p p' q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.exists_iterate_stable_prime_subset p q r) (G.exists_iterate_stable_prime_subset p' q r) ≤ (1 - r) * G.d p p' := by
  have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have h₁ := dist_sq_le_of_geodesic_interpolation G p q hr (G.exists_iterate_stable_prime_subset p' q r)
  have h₂ := dist_sq_le_of_geodesic_interpolation G p' q hr p
  rw [G.dist_comm_1 q, dist_interpolate_right_1 G p' q hr, G.dist_comm_1 p] at h₁
  rw [G.dist_comm_1 p' p, G.dist_comm_1 q p] at h₂
  refine distance_le_of_sq_le_sq _ (mul_nonneg hr' (G.degree_nonneg_of_frame p p')) ?_
  nlinarith [mul_le_mul_of_nonneg_left h₂ hr']

theorem interpolation_distance_convex (p q p' q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.exists_iterate_stable_prime_subset p q r) (G.exists_iterate_stable_prime_subset p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' := by
  linarith [G.dist_triangle_1 (G.exists_iterate_stable_prime_subset p q r) (G.exists_iterate_stable_prime_subset p q' r) (G.exists_iterate_stable_prime_subset p' q' r), interpolation_distance_le_mul G p q q' hr,
    interpolation_dist_le_left G p p' q' hr]

theorem convex_distance_along_segment (a b q : P) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.exists_iterate_stable_prime_subset a b s) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy α β hα hβ hαβ => ?_⟩
  have ht := convex_Icc (0 : ℝ) 1 hx hy hα hβ hαβ
  simp only [smul_eq_mul] at ht ⊢
  obtain rfl : α = 1 - β := by linarith
  have h := distance_convex_along_segment G.toMonotoneTensorFunctional (x := G.exists_iterate_stable_prime_subset a b x) (v := G.exists_iterate_stable_prime_subset a b y)
    (c := G.exists_iterate_stable_prime_subset a b ((1 - β) * x + β * y)) ⟨hβ, by linarith⟩ ?_ ?_ q
  · rwa [G.dist_comm_1 q, G.dist_comm_1 q, G.dist_comm_1 q]
  · rw [dist_geodesic G a b hx ht, dist_geodesic G a b hx hy,
      show x - ((1 - β) * x + β * y) = β * (x - y) by ring, abs_mul, abs_of_nonneg hβ, mul_assoc]
  · rw [dist_geodesic G a b ht hy, dist_geodesic G a b hx hy,
      show (1 - β) * x + β * y - y = (1 - β) * (x - y) by ring, abs_mul, abs_of_nonneg hα,
      mul_assoc]

theorem differentiable_distance_along_path (a b q : P) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁)
    (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.exists_iterate_stable_prime_subset a b s)) r := by
  have hI : Set.Ioo r₀ r₁ ⊆ Set.Icc (0 : ℝ) 1 := fun s hs => ⟨h0.trans hs.1.le, hs.2.le.trans h1⟩
  have hL : LipschitzOnWith ⟨G.d a b, G.degree_nonneg_of_frame a b⟩ (fun s => G.d q (G.exists_iterate_stable_prime_subset a b s))
      (Set.Ioo r₀ r₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [Real.dist_eq, Real.dist_eq]
    change _ ≤ G.d a b * |s - t|
    rw [mul_comm, ← dist_geodesic G a b (hI hs) (hI ht)]
    have := G.dist_triangle_1 q (G.exists_iterate_stable_prime_subset a b t) (G.exists_iterate_stable_prime_subset a b s)
    have := G.dist_triangle_1 q (G.exists_iterate_stable_prime_subset a b s) (G.exists_iterate_stable_prime_subset a b t)
    have := G.dist_comm_1 (G.exists_iterate_stable_prime_subset a b t) (G.exists_iterate_stable_prime_subset a b s)
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, hd⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (by simp [h] : MeasureTheory.volume (Set.Ioo r₀ r₁) ≠ 0)
    ((MeasureTheory.ae_restrict_iff' measurableSet_Ioo).2 hL.ae_differentiableWithinAt_of_mem_real)
  exact ⟨r, hr, hd.differentiableAt (isOpen_Ioo.mem_nhds hr)⟩

end FiniteAverage

end Ari_102
