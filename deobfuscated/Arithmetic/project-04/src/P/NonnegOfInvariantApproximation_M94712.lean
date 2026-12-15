module

public import P.DistGeodesic_M63361

@[expose] public section

open Set

namespace Ari_102

namespace RealBounds
variable {P : Type}

theorem weighted_squared_distance_convexity_1 (F : MonotoneTensorFunctional P) {x c v : P} {p q : ℝ} (h₁ : F.d x c = p) (h₂ : F.d c v = q) (h : F.d x v = p + q)
    (z : P) : (p + q) * F.d c z ^ 2 ≤ q * F.d x z ^ 2 + p * F.d v z ^ 2 - p * q * (p + q) := by
  have hp : 0 ≤ p := h₁ ▸ F.degree_nonneg_of_frame _ _
  have hq : 0 ≤ q := h₂ ▸ F.degree_nonneg_of_frame _ _
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := by linarith
    obtain rfl : q = 0 := by linarith
    simp
  have hr : p / (p + q) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h0).2 (by linarith)⟩
  have key := F.common_zero_iff_of_span_eq (x := x) (v := v) (c := c) hr (by rw [h₁, h]; field_simp)
    (by rw [h₂, h]; field_simp; ring) z
  have := mul_le_mul_of_nonneg_left key h0.le
  refine this.trans_eq ?_
  rw [h]
  field_simp
  ring

structure EquilateralQuadrilateral (F : MonotoneTensorFunctional P) (L : ℝ) (A B C D : P) : Prop where
  norm_bound_operator_action : F.d A B = L
  eval_eq_zero_of_aeval_eq_zero_of_indep : F.d B C = L
  cd : F.d C D = L
  adjoin_bound_of_polynomial_relation : F.d D A = L
  ac : F.d A C ^ 2 = 2 * L ^ 2
  norm_sq_mul_pow_le_sum_of_squares : F.d B D ^ 2 = 2 * L ^ 2

theorem quadrilateral_distance_bound (F : MonotoneTensorFunctional P) {L : ℝ} {A B C D : P} (norm_bound_operator_action : F.d A B ≤ L) (eval_eq_zero_of_aeval_eq_zero_of_indep : F.d B C ≤ L)
    (cd : F.d C D ≤ L) (adjoin_bound_of_polynomial_relation : F.d D A ≤ L) (h : 2 * √2 * L ≤ F.d A C + F.d B D) : EquilateralQuadrilateral F L A B C D := by
  have hL : 0 ≤ L := (F.degree_nonneg_of_frame _ _).trans norm_bound_operator_action
  have hq := F.exists_hermitian_quadratic_potential A B C D
  have hs : 8 * L ^ 2 ≤ (F.d A C + F.d B D) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, show (2 : ℝ) ^ 2 * 2 = 8 by norm_num] at this
  have h1 := pow_le_pow_left₀ (F.degree_nonneg_of_frame _ _) norm_bound_operator_action 2
  have h2 := pow_le_pow_left₀ (F.degree_nonneg_of_frame _ _) eval_eq_zero_of_aeval_eq_zero_of_indep 2
  have h3 := pow_le_pow_left₀ (F.degree_nonneg_of_frame _ _) cd 2
  have h4 := pow_le_pow_left₀ (F.degree_nonneg_of_frame _ _) adjoin_bound_of_polynomial_relation 2
  have hd : (F.d A C - F.d B D) ^ 2 ≤ 0 := by nlinarith
  have he : F.d A C = F.d B D := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hd (sq_nonneg _)))
  rw [he] at hq hs
  have side : ∀ {s : ℝ}, 0 ≤ s → s ≤ L → L ^ 2 ≤ s ^ 2 → s = L := fun h0 h1 h2 =>
    le_antisymm h1 (le_of_sq_le_sq h2 h0)
  refine ⟨side (F.degree_nonneg_of_frame _ _) norm_bound_operator_action ?_, side (F.degree_nonneg_of_frame _ _) eval_eq_zero_of_aeval_eq_zero_of_indep ?_, side (F.degree_nonneg_of_frame _ _) cd ?_,
    side (F.degree_nonneg_of_frame _ _) adjoin_bound_of_polynomial_relation ?_, ?_, ?_⟩
  all_goals try rw [he]
  all_goals nlinarith

namespace EquilateralQuadrilateral
variable {F : MonotoneTensorFunctional P} {G : GeodesicTensorFunctional P} {L : ℝ} {A B C D : P}

theorem nonneg_of_invariant_approximation (h : EquilateralQuadrilateral F L A B C D) : 0 ≤ L := h.norm_bound_operator_action ▸ F.degree_nonneg_of_frame _ _

theorem mul_by_i (h : EquilateralQuadrilateral F L A B C D) : EquilateralQuadrilateral F L B C D A :=
  ⟨h.eval_eq_zero_of_aeval_eq_zero_of_indep, h.cd, h.adjoin_bound_of_polynomial_relation, h.norm_bound_operator_action, h.norm_sq_mul_pow_le_sum_of_squares, F.dist_comm_1 A C ▸ h.ac⟩

theorem exists_reciprocal_polynomial (h : EquilateralQuadrilateral F L A B C D) : EquilateralQuadrilateral F L B A D C :=
  ⟨F.dist_comm_1 A B ▸ h.norm_bound_operator_action, F.dist_comm_1 D A ▸ h.adjoin_bound_of_polynomial_relation, F.dist_comm_1 C D ▸ h.cd, F.dist_comm_1 B C ▸ h.eval_eq_zero_of_aeval_eq_zero_of_indep, h.norm_sq_mul_pow_le_sum_of_squares, h.ac⟩

theorem midpoint_dist_sq_lower (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) : L ^ 2 / 2 ≤ G.d (G.exists_iterate_stable_prime_subset A C (1 / 2)) B ^ 2 := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨h₁, h₂⟩ := G.dist_interpolate_2 A C _ hr
  have hD := G.common_zero_iff_of_span_eq hr h₁ h₂ D
  have ht := G.dist_triangle_1 B (G.exists_iterate_stable_prime_subset A C (1 / 2)) D
  rw [G.dist_comm_1 A D, h.adjoin_bound_of_polynomial_relation, h.cd, h.ac] at hD
  rw [G.dist_comm_1 B (G.exists_iterate_stable_prime_subset A C (1 / 2))] at ht
  have := pow_le_pow_left₀ (G.degree_nonneg_of_frame _ _) ht 2
  rw [h.norm_sq_mul_pow_le_sum_of_squares] at this
  nlinarith [sq_nonneg (G.d (G.exists_iterate_stable_prime_subset A C (1 / 2)) B - G.d (G.exists_iterate_stable_prime_subset A C (1 / 2)) D)]

theorem segment_dist_lower (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 - t) * L ≤ G.d (G.exists_iterate_stable_prime_subset A C t) B := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have hL := h.nonneg_of_invariant_approximation
  rcases hL.eq_or_lt with rfl | hL'
  · simpa using G.degree_nonneg_of_frame _ _
  have he : 0 < G.d A C := by
    refine (G.degree_nonneg_of_frame _ _).lt_of_ne' fun h0 => ?_
    have := h.ac
    rw [h0] at this
    nlinarith
  have e₁ : G.d (G.exists_iterate_stable_prime_subset A C t) (G.exists_iterate_stable_prime_subset A C (1 / 2)) = (1 / 2 - t) * G.d A C := by
    rw [G.dist_geodesic A C ht hr, abs_of_nonpos (by linarith), neg_sub]
  have key := weighted_squared_distance_convexity_1 G.toMonotoneTensorFunctional e₁ (G.dist_interpolate_2 A C _ hr).2 (by rw [(G.dist_interpolate_2 A C t ht).2]; ring) B
  rw [G.dist_comm_1 C B, h.eval_eq_zero_of_aeval_eq_zero_of_indep] at key
  have hm := mul_le_mul_of_nonneg_left h.midpoint_dist_sq_lower (show 0 ≤ 1 - t by linarith)
  have commutator_of_weight_vector : (1 - t) * G.d (G.exists_iterate_stable_prime_subset A C (1 / 2)) B ^ 2 ≤ G.d (G.exists_iterate_stable_prime_subset A C t) B ^ 2 / 2 + (1 / 2 - t) * L ^ 2 -
      (1 / 2 - t) * (1 - t) * G.d A C ^ 2 / 2 := le_of_mul_le_mul_left (by linarith) he
  rw [h.ac] at commutator_of_weight_vector
  refine le_of_sq_le_sq ?_ (G.degree_nonneg_of_frame _ _)
  nlinarith [sq_nonneg (t * L)]

theorem square_side_distance_sq_lower_bound (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) {u : P} {r : ℝ} (hr : 0 ≤ r) (h₁ : G.d A u = r * L)
    (h₂ : G.d u B = (1 - r) * L) : L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 := by
  have hL := h.nonneg_of_invariant_approximation
  have key : ∀ t, 0 < t → t ≤ 1 / 2 → L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 + t * (2 * L ^ 2) := fun t h0 h1 => by
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0.le, by linarith⟩
    have uniform_point_valuation_bound := G.common_zero_iff_of_span_eq ht (G.dist_interpolate_2 A C t ht).1 (G.dist_interpolate_2 A C t ht).2 u
    have trace_bound_of_entry_bounds := G.dist_triangle_1 (G.exists_iterate_stable_prime_subset A C t) u B
    have hB := h.segment_dist_lower h0.le h1
    rw [h₁, h.ac, G.dist_comm_1 C u] at uniform_point_valuation_bound
    have hu : (r - t) * L ≤ G.d (G.exists_iterate_stable_prime_subset A C t) u := by linarith
    have := mul_le_mul_of_nonneg_left hu (mul_nonneg hr hL)
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith [sq_nonneg (G.d (G.exists_iterate_stable_prime_subset A C t) u - r * L)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : 0 < 2 * L ^ 2 + 1 := by positivity
  refine (key (min (1 / 2) (ε / (2 * L ^ 2 + 1))) (by positivity) (min_le_left ..)).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  nlinarith

theorem side_le_opposite_points_distance (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) {z u : P} {r : ℝ} (hr : r ≤ 1) (z₁ : G.d A z = r * L)
    (z₂ : G.d z B = (1 - r) * L) (u₁ : G.d D u = r * L) (finite_index_system_data : G.d u C = (1 - r) * L) : L ≤ G.d z u := by
  have hz := h.exists_reciprocal_polynomial.square_side_distance_sq_lower_bound (u := z) (r := 1 - r) (by linarith) (G.dist_comm_1 z B ▸ z₂)
    (by rw [G.dist_comm_1, z₁]; ring)
  have hu := h.mul_by_i.mul_by_i.square_side_distance_sq_lower_bound (u := u) (r := 1 - r) (by linarith) (G.dist_comm_1 u C ▸ finite_index_system_data)
    (by rw [G.dist_comm_1, u₁]; ring)
  have hq := G.exists_hermitian_quadratic_potential A z u D
  rw [z₁, G.dist_comm_1 u D, u₁, h.adjoin_bound_of_polynomial_relation, G.dist_comm_1 A u] at hq
  refine le_of_sq_le_sq ?_ (G.degree_nonneg_of_frame _ _)
  nlinarith

end EquilateralQuadrilateral

end RealBounds

end Ari_102
