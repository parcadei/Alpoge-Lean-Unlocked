module

public import P.DistGeodesic_M63361

@[expose] public section

open Set

namespace Ari_102

namespace RealBounds
variable {P : Type}

theorem weighted_squared_distance_convexity_1 (F : MonotoneTensorFunctional P) {x c v : P} {p q : ℝ} (h₁ : F.d x c = p) (h₂ : F.d c v = q)
    (h : F.d x v = p + q) (z : P) :
    (p + q) * F.d c z ^ 2 ≤ q * F.d x z ^ 2 + p * F.d v z ^ 2 - p * q * (p + q) := by
  have hp := h₁ ▸ F.degree_nonneg_of_frame x c
  have hq := h₂ ▸ F.degree_nonneg_of_frame c v
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := by linarith
    obtain rfl : q = 0 := by linarith
    simp
  have hr : p / (p + q) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ (by linarith) h0.le⟩
  have k := F.common_zero_iff_of_span_eq (c := c) hr (by rw [h, h₁, div_mul_cancel₀ _ h0.ne'])
    (by rw [h, h₂]; field_simp; ring) z
  rw [h] at k
  calc _ ≤ (p + q) * _ := mul_le_mul_of_nonneg_left k h0.le
    _ = _ := by field_simp; ring

structure EquilateralQuadrilateral (F : MonotoneTensorFunctional P) (L : ℝ) (A B C D : P) : Prop where
  norm_bound_operator_action : F.d A B = L
  eval_eq_zero_of_aeval_eq_zero_of_indep : F.d B C = L
  cd : F.d C D = L
  adjoin_bound_of_polynomial_relation : F.d D A = L
  ac : F.d A C ^ 2 = 2 * L ^ 2
  norm_sq_mul_pow_le_sum_of_squares : F.d B D ^ 2 = 2 * L ^ 2

theorem quadrilateral_distance_bound (F : MonotoneTensorFunctional P) {L : ℝ} {A B C D : P} (norm_bound_operator_action : F.d A B ≤ L) (eval_eq_zero_of_aeval_eq_zero_of_indep : F.d B C ≤ L)
    (cd : F.d C D ≤ L) (adjoin_bound_of_polynomial_relation : F.d D A ≤ L) (h : 2 * √2 * L ≤ F.d A C + F.d B D) :
    EquilateralQuadrilateral F L A B C D := by
  have q := F.exists_hermitian_quadratic_potential A B C D
  have n := F.degree_nonneg_of_frame
  have hL := (n A B).trans norm_bound_operator_action
  have h_loc_9582 := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two] at h_loc_9582
  have s : ∀ {a b : P}, F.d a b ≤ L → F.d a b ^ 2 ≤ L ^ 2 := fun h => pow_le_pow_left₀ (n _ _) h 2
  have := s norm_bound_operator_action; have := s eval_eq_zero_of_aeval_eq_zero_of_indep; have := s cd; have := s adjoin_bound_of_polynomial_relation
  have e : F.d A C = F.d B D := by nlinarith [sq_nonneg (F.d A C - F.d B D)]
  have ac : F.d A C ^ 2 = 2 * L ^ 2 := by rw [← e] at h_loc_9582 q; nlinarith
  have t : ∀ {a b : P}, F.d a b ≤ L → L ^ 2 ≤ F.d a b ^ 2 → F.d a b = L :=
    fun {a b} h h' => le_antisymm h (by nlinarith [n a b])
  exact ⟨t norm_bound_operator_action (by nlinarith), t eval_eq_zero_of_aeval_eq_zero_of_indep (by nlinarith), t cd (by nlinarith), t adjoin_bound_of_polynomial_relation (by nlinarith), ac,
    e ▸ ac⟩

namespace EquilateralQuadrilateral
variable {F : MonotoneTensorFunctional P} {G : GeodesicTensorFunctional P} {L : ℝ} {A B C D : P}

theorem nonneg_of_invariant_approximation (h : EquilateralQuadrilateral F L A B C D) : 0 ≤ L := h.norm_bound_operator_action ▸ F.degree_nonneg_of_frame A B

theorem mul_by_i (h : EquilateralQuadrilateral F L A B C D) : EquilateralQuadrilateral F L B C D A :=
  ⟨h.eval_eq_zero_of_aeval_eq_zero_of_indep, h.cd, h.adjoin_bound_of_polynomial_relation, h.norm_bound_operator_action, h.norm_sq_mul_pow_le_sum_of_squares, F.dist_comm_1 A C ▸ h.ac⟩

theorem exists_reciprocal_polynomial (h : EquilateralQuadrilateral F L A B C D) : EquilateralQuadrilateral F L B A D C :=
  ⟨F.dist_comm_1 A B ▸ h.norm_bound_operator_action, F.dist_comm_1 D A ▸ h.adjoin_bound_of_polynomial_relation, F.dist_comm_1 C D ▸ h.cd, F.dist_comm_1 B C ▸ h.eval_eq_zero_of_aeval_eq_zero_of_indep, h.norm_sq_mul_pow_le_sum_of_squares, h.ac⟩

private theorem rational_matrix_bound_base : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem midpoint_dist_sq_lower (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) : L ^ 2 / 2 ≤ G.d (G.exists_iterate_stable_prime_subset A C (1 / 2)) B ^ 2 := by
  obtain ⟨h₁, h₂⟩ := G.dist_interpolate_2 A C _ rational_matrix_bound_base
  have k := G.common_zero_iff_of_span_eq rational_matrix_bound_base h₁ h₂ D
  rw [G.dist_comm_1 A D, h.adjoin_bound_of_polynomial_relation, h.cd, h.ac] at k
  have t := pow_le_pow_left₀ (G.degree_nonneg_of_frame _ _) (G.dist_triangle_1 B (G.exists_iterate_stable_prime_subset A C (1 / 2)) D) 2
  rw [h.norm_sq_mul_pow_le_sum_of_squares, G.dist_comm_1 B] at t
  nlinarith [sq_nonneg (G.d (G.exists_iterate_stable_prime_subset A C (1 / 2)) B - G.d (G.exists_iterate_stable_prime_subset A C (1 / 2)) D)]

theorem segment_dist_lower (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 - t) * L ≤ G.d (G.exists_iterate_stable_prime_subset A C t) B := by
  rcases h.nonneg_of_invariant_approximation.eq_or_lt with hL | hL
  · rw [← hL, mul_zero]; exact G.degree_nonneg_of_frame _ _
  have hs : 0 < G.d A C := by nlinarith [h.ac, G.degree_nonneg_of_frame A C]
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have e := G.dist_geodesic A C ht rational_matrix_bound_base
  rw [abs_of_nonpos (by linarith)] at e
  have k := weighted_squared_distance_convexity_1 G.toMonotoneTensorFunctional e (G.dist_interpolate_2 A C _ rational_matrix_bound_base).2 (by rw [(G.dist_interpolate_2 A C t ht).2]; ring) B
  rw [G.dist_comm_1 C B, h.eval_eq_zero_of_aeval_eq_zero_of_indep] at k
  have k' : (1 - t) * G.d (G.exists_iterate_stable_prime_subset A C (1 / 2)) B ^ 2 ≤ G.d (G.exists_iterate_stable_prime_subset A C t) B ^ 2 / 2
      + (1 / 2 - t) * L ^ 2 - (1 / 2 - t) * (1 - t) * (G.d A C ^ 2 / 2) :=
    le_of_mul_le_mul_left (by linarith) hs
  rw [h.ac] at k'
  have := mul_le_mul_of_nonneg_left h.midpoint_dist_sq_lower (by linarith : (0 : ℝ) ≤ 1 - t)
  have : ((1 - t) * L) ^ 2 ≤ G.d (G.exists_iterate_stable_prime_subset A C t) B ^ 2 := by nlinarith [sq_nonneg (t * L)]
  nlinarith [G.degree_nonneg_of_frame (G.exists_iterate_stable_prime_subset A C t) B, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) hL.le]

theorem square_side_distance_sq_lower_bound (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) {u : P} {r : ℝ} (hr : 0 ≤ r)
    (h₁ : G.d A u = r * L) (h₂ : G.d u B = (1 - r) * L) :
    L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 := by
  have hL := h.nonneg_of_invariant_approximation
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 + t * (2 * L ^ 2) := by
    intro t t0 t1
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨t0.le, by linarith⟩
    obtain ⟨e₁, e₂⟩ := G.dist_interpolate_2 A C t ht
    have c := G.common_zero_iff_of_span_eq ht e₁ e₂ u
    rw [h₁, h.ac, G.dist_comm_1 C u] at c
    have exi_200 := G.dist_triangle_1 (G.exists_iterate_stable_prime_subset A C t) u B
    rw [h₂] at exi_200
    have w := mul_le_mul_of_nonneg_left (by linarith [h.segment_dist_lower t0.le t1] :
      (r - t) * L ≤ G.d (G.exists_iterate_stable_prime_subset A C t) u) (mul_nonneg hr hL)
    refine le_of_mul_le_mul_left ?_ t0
    nlinarith [sq_nonneg (G.d (G.exists_iterate_stable_prime_subset A C t) u - r * L)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : 0 < 2 * L ^ 2 + 1 := by positivity
  have t0 : 0 < min (1 / 2) (ε / (2 * L ^ 2 + 1)) := lt_min (by norm_num) (div_pos hε hd)
  have := (le_div_iff₀ hd).1 (min_le_right (1 / 2 : ℝ) (ε / (2 * L ^ 2 + 1)))
  nlinarith [key _ t0 (min_le_left _ _)]

theorem side_le_opposite_points_distance (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) {z u : P} {r : ℝ} (hr : r ≤ 1)
    (z₁ : G.d A z = r * L) (z₂ : G.d z B = (1 - r) * L) (u₁ : G.d D u = r * L)
    (finite_index_system_data : G.d u C = (1 - r) * L) : L ≤ G.d z u := by
  have c₁ := h.exists_reciprocal_polynomial.square_side_distance_sq_lower_bound (u := z) (r := 1 - r) (by linarith) (by rw [G.dist_comm_1, z₂])
    (by rw [G.dist_comm_1, z₁]; ring)
  have c₂ := h.mul_by_i.mul_by_i.square_side_distance_sq_lower_bound (u := u) (r := 1 - r) (by linarith) (by rw [G.dist_comm_1, finite_index_system_data])
    (by rw [G.dist_comm_1, u₁]; ring)
  have q := G.exists_hermitian_quadratic_potential A z u D
  rw [z₁, G.dist_comm_1 u D, u₁, h.adjoin_bound_of_polynomial_relation, G.dist_comm_1 A u] at q
  have : L ^ 2 ≤ G.d z u ^ 2 := by nlinarith
  nlinarith [G.degree_nonneg_of_frame z u, h.nonneg_of_invariant_approximation]

end EquilateralQuadrilateral

end RealBounds

end Ari_102
