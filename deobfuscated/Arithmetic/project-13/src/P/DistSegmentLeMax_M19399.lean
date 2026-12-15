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

private theorem finite_differential_condition.dist_interpolate_le_max (h : finite_differential_condition G) (a b q : P) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hab : 0 < G.d a b) (hd : DifferentiableAt ℝ (fun s => G.d q (G.exists_iterate_stable_prime_subset a b s)) r) :
    G.d q (G.exists_iterate_stable_prime_subset a b r) ≤ max (G.d q a - r * G.d a b) (G.d q b - (1 - r) * G.d a b) := by
  rcases (G.degree_nonneg_of_frame q (G.exists_iterate_stable_prime_subset a b r)).eq_or_lt with h0 | h0
  · have h1 := G.dist_triangle_1 a q (G.exists_iterate_stable_prime_subset a b r)
    rw [(G.dist_interpolate_2 a b r (Set.Ioo_subset_Icc_self hr)).1, G.dist_comm_1 a q] at h1
    exact le_max_of_le_left (by linarith)
  obtain ⟨k, hk⟩ := singular_chart_discriminant_criterion G hab hd
  have ht := normalized_linear_form_size_bound (G.convex_distance_along_segment a b q) hr hk
  simp only [dist_interpolate_zero, dist_interpolate_one] at ht
  rcases le_abs.1 (h a b q r k hr hab h0 hk) with h1 | h1
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos hr.1 hab).le
    exact le_max_of_le_left (by linarith [ht.1])
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos (sub_pos.2 hr.2) hab).le
    exact le_max_of_le_right (by linarith [ht.2])

theorem finite_differential_condition.dist_segment_le_max (h : finite_differential_condition G) (a b q : P) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.exists_iterate_stable_prime_subset a b s) ≤ max (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b) := by
  rcases (G.degree_nonneg_of_frame a b).eq_or_lt with hab | hab
  · have h1 := G.dist_triangle_1 q a (G.exists_iterate_stable_prime_subset a b s)
    rw [(G.dist_interpolate_2 a b s hs).1] at h1
    rw [← hab] at h1 ⊢
    exact le_max_of_le_left (by linarith)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, h_le_4691⟩ : ∃ η > 0, 2 * (η * G.d a b) = ε := ⟨ε / (2 * G.d a b), by positivity, by field_simp⟩
  obtain ⟨r, hr, hd⟩ := G.differentiable_distance_along_path a b q (r₀ := max 0 (s - η)) (r₁ := min 1 (s + η))
    (le_max_left ..) (by simp only [max_lt_iff, lt_min_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hs.1, hs.2])
    (min_le_left ..)
  simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hr
  have h_mem_778 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1.1, hr.2.1⟩
  have hrs : |r - s| ≤ η := abs_le.2 ⟨by linarith [hr.1.2], by linarith [hr.2.2]⟩
  have h1 := G.dist_triangle_1 q (G.exists_iterate_stable_prime_subset a b r) (G.exists_iterate_stable_prime_subset a b s)
  rw [G.dist_geodesic a b (Set.Ioo_subset_Icc_self h_mem_778) hs] at h1
  have h2 := mul_le_mul_of_nonneg_right hrs hab.le
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self (r - s)) hab.le
  have h4 := mul_le_mul_of_nonneg_right (neg_abs_le (r - s)) hab.le
  rcases le_max_iff.1 (h.dist_interpolate_le_max a b q h_mem_778 hab hd) with h5 | h5
  · linarith [le_max_left (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b)]
  · linarith [le_max_right (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b)]

theorem finite_differential_condition.four_point_inequality (h : finite_differential_condition G) (a p b q : P) :
    G.d a b + G.d p q ≤ max (G.d a p + G.d b q) (G.d a q + G.d p b) := by
  have hap := G.dist_triangle_1 p a b
  have polynomial_estimate_of_embedding_weights := G.dist_triangle_1 p b a
  rw [G.dist_comm_1 b a] at polynomial_estimate_of_embedding_weights
  obtain ⟨s, hs, h_loc_3117⟩ : ∃ s ∈ Set.Icc (0 : ℝ) 1, G.d p a - s * G.d a b = G.d p b - (1 - s) * G.d a b := by
    rcases (G.degree_nonneg_of_frame a b).eq_or_lt with hab | hab
    · exact ⟨0, Set.left_mem_Icc.2 zero_le_one, by linarith⟩
    · refine ⟨(G.d a b + G.d p a - G.d p b) / 2 / G.d a b,
        ⟨div_nonneg (by linarith) hab.le, (div_le_one hab).2 (by linarith)⟩, ?_⟩
      rw [sub_mul, div_mul_cancel₀ _ hab.ne']
      ring
  have hp := h.dist_segment_le_max a b p hs
  rw [← h_loc_3117, max_self] at hp
  have hpq := G.dist_triangle_1 p (G.exists_iterate_stable_prime_subset a b s) q
  rw [G.dist_comm_1 (G.exists_iterate_stable_prime_subset a b s) q] at hpq
  rw [G.dist_comm_1 a p, G.dist_comm_1 b q, G.dist_comm_1 a q]
  rcases le_max_iff.1 (h.dist_segment_le_max a b q hs) with hq | hq
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

theorem prime_integral_of_analytic_bounds (h : ¬finite_differential_condition G) {O : GrowthScale} (hG : G.dist_le_of_observable_family_close O) : exists_flat_with_analytic_matrix_bounds O := by
  simp only [finite_differential_condition, not_forall, not_le] at h
  obtain ⟨a, b, q, r, k, hr, hab, hq, hd, hk⟩ := h
  obtain ⟨θ, hθ, rfl⟩ := linear_functional_polar_form hk
  obtain ⟨F, -, hF, -⟩ := G.first_variation_of_distance a b q r θ hr hθ hab hq hd _ _ _ !₂[0, 1] rfl rfl rfl (by simp)
  exact ⟨F, hF O hG⟩

end Ari_102.GaloisEquivariantPlaneData
