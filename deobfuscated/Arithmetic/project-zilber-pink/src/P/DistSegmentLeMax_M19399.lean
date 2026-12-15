module

public import P.SingularChartDiscriminantCriterion_M41036

@[expose] public section

open Finset Filter Topology

namespace Ari_102.GaloisEquivariantPlaneData

variable {P : Type} (G : GeodesicTensorFunctional P)

def finite_differential_condition : Prop :=
  ∀ (a b q : P) (r k : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 → 0 < G.d a b → 0 < G.d q (G.exists_iterate_stable_prime_subset a b r) →
    HasDerivAt (fun s => G.d q (G.exists_iterate_stable_prime_subset a b s)) (-k * G.d a b) r → 1 ≤ |k|

variable {G}

private theorem finite_differential_condition.dist_interpolate_le_max (h : finite_differential_condition G) (a b q : P) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : DifferentiableAt ℝ (fun s => G.d q (G.exists_iterate_stable_prime_subset a b s)) r) :
    G.d q (G.exists_iterate_stable_prime_subset a b r) ≤ max (G.d q a - r * G.d a b) (G.d q b - (1 - r) * G.d a b) := by
  by_cases h0 : G.d q (G.exists_iterate_stable_prime_subset a b r) = 0
  · have := (G.dist_interpolate_2 a b r (Set.Ioo_subset_Icc_self hr)).1
    have := G.dist_triangle_1 a q (G.exists_iterate_stable_prime_subset a b r)
    exact le_max_of_le_left (by linarith [G.dist_comm_1 a q])
  obtain ⟨k, hk⟩ := singular_chart_discriminant_criterion G hab hd
  have h1 := h a b q r k hr hab (lt_of_le_of_ne (G.degree_nonneg_of_frame _ _) (Ne.symm h0)) hk
  obtain ⟨ha, hb⟩ := normalized_linear_form_size_bound (G.convex_distance_along_segment a b q) hr hk
  simp only [dist_interpolate_zero, dist_interpolate_one] at ha hb
  rcases le_abs.1 h1 with h1 | h1
  · have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hr.1.le hab.le)
    exact le_max_of_le_left (by linarith)
  · have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_nonneg.2 hr.2.le) hab.le)
    exact le_max_of_le_right (by linarith)

theorem finite_differential_condition.dist_segment_le_max (h : finite_differential_condition G) (a b q : P) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.exists_iterate_stable_prime_subset a b s) ≤ max (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b) := by
  rcases (G.degree_nonneg_of_frame a b).eq_or_lt with hab | hab
  · have := (G.dist_interpolate_2 a b s hs).1
    have : s * G.d a b = 0 := by rw [← hab, mul_zero]
    exact le_max_of_le_left (by linarith [G.dist_triangle_1 q a (G.exists_iterate_stable_prime_subset a b s)])
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hlt_103, h4⟩ : ∃ η, 0 < η ∧ η * G.d a b = ε / 2 :=
    ⟨ε / (2 * G.d a b), by positivity, by field_simp⟩
  obtain ⟨r, hr, hd⟩ := G.differentiable_distance_along_path a b q (r₁ := min 1 (s + η))
    (le_max_left 0 (s - η))
    (max_lt (lt_min one_pos (by linarith [hs.1])) (lt_min (by linarith [hs.2]) (by linarith)))
    (min_le_left _ _)
  simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hr
  obtain ⟨⟨hr0, hsr⟩, hr1, hrs⟩ := hr
  have exists_bounded_automorphy_factor_1 := h.dist_interpolate_le_max a b q ⟨hr0, hr1⟩ hab hd
  have ht := G.dist_triangle_1 q (G.exists_iterate_stable_prime_subset a b r) (G.exists_iterate_stable_prime_subset a b s)
  rw [G.dist_geodesic a b ⟨hr0.le, hr1.le⟩ hs] at ht
  have h1 := mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩ : |r - s| ≤ η) hab.le
  have h2 := mul_le_mul_of_nonneg_right (by linarith : s - r ≤ η) hab.le
  have h3 := mul_le_mul_of_nonneg_right (by linarith : r - s ≤ η) hab.le
  rw [← sub_le_iff_le_add, le_max_iff]
  rcases le_max_iff.1 exists_bounded_automorphy_factor_1 with h5 | h5 <;> [left; right] <;> linarith

theorem finite_differential_condition.four_point_inequality (h : finite_differential_condition G) (a p b q : P) :
    G.d a b + G.d p q ≤ max (G.d a p + G.d b q) (G.d a q + G.d p b) := by
  have := G.dist_comm_1 p a
  have := G.dist_comm_1 q a
  have := G.dist_comm_1 q b
  have := G.dist_comm_1 b a
  rcases (G.degree_nonneg_of_frame a b).eq_or_lt with hab | hab
  · exact le_max_of_le_right (by linarith [G.dist_triangle_1 p a q, G.dist_triangle_1 p b a])
  obtain ⟨s, hs1⟩ : ∃ s, s * G.d a b = (G.d a b + G.d p a - G.d p b) / 2 :=
    ⟨(G.d a b + G.d p a - G.d p b) / (2 * G.d a b), by field_simp⟩
  have h_mem_2399 : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(mul_nonneg_iff_of_pos_right hab).1 (by linarith [G.dist_triangle_1 p a b]),
      le_of_mul_le_mul_right (by linarith [G.dist_triangle_1 p b a] : s * G.d a b ≤ 1 * G.d a b) hab⟩
  have hp := (h.dist_segment_le_max a b p h_mem_2399).trans (max_le le_rfl (by linarith))
  have hq := h.dist_segment_le_max a b q h_mem_2399
  have := G.dist_triangle_1 p (G.exists_iterate_stable_prime_subset a b s) q
  have := G.dist_comm_1 (G.exists_iterate_stable_prime_subset a b s) q
  rcases le_max_iff.1 hq with h1 | h1
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

theorem prime_integral_of_analytic_bounds (h : ¬finite_differential_condition G) {O : GrowthScale} (hG : G.dist_le_of_observable_family_close O) : exists_flat_with_analytic_matrix_bounds O := by
  unfold finite_differential_condition at h
  push_neg at h
  obtain ⟨a, b, q, r, k, hr, hab, hq, hd, hk⟩ := h
  obtain ⟨θ, hθ, rfl⟩ := linear_functional_polar_form hk
  obtain ⟨F, -, hF, -⟩ := G.first_variation_of_distance a b q r θ hr hθ hab hq hd _ _ _ !₂[0, 1] rfl rfl rfl (by simp)
  exact ⟨F, hF O hG⟩

end Ari_102.GaloisEquivariantPlaneData
