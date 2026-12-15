module

public import P.NonnegOfInvariantApproximation_M94712

@[expose] public section

open Set

namespace Ari_102

namespace RealBounds
variable {P : Type} {F : MonotoneTensorFunctional P} {G : GeodesicTensorFunctional P} {L : ℝ} {A B C D : P}

def four_point_interpolation (G : GeodesicTensorFunctional P) (A B C D : P) (x y : ℝ) : P := G.exists_iterate_stable_prime_subset (G.exists_iterate_stable_prime_subset A B x) (G.exists_iterate_stable_prime_subset D C x) y

theorem opposite_interpolants_distance_le (eval_eq_zero_of_aeval_eq_zero_of_indep : G.d B C ≤ L) (adjoin_bound_of_polynomial_relation : G.d D A ≤ L) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.exists_iterate_stable_prime_subset A B x) (G.exists_iterate_stable_prime_subset D C x) ≤ L := by
  have h := G.interpolation_distance_convex A B D C hx
  rw [G.dist_comm_1 A D] at h
  nlinarith [hx.1, hx.2]

theorem quadrilateral_distance_bound_1 (norm_bound_operator_action : G.d A B ≤ L) (eval_eq_zero_of_aeval_eq_zero_of_indep : G.d B C ≤ L) (cd : G.d C D ≤ L) (adjoin_bound_of_polynomial_relation : G.d D A ≤ L)
    {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1)
    (hy' : y' ∈ Icc (0 : ℝ) 1) :
    G.d (four_point_interpolation G A B C D x y) (four_point_interpolation G A B C D x' y') ≤ |x - x'| * L + |y - y'| * L := by
  refine (G.dist_triangle_1 _ (four_point_interpolation G A B C D x' y) _).trans (add_le_add ?_ ?_)
  · have h := G.interpolation_distance_convex (G.exists_iterate_stable_prime_subset A B x) (G.exists_iterate_stable_prime_subset D C x) (G.exists_iterate_stable_prime_subset A B x') (G.exists_iterate_stable_prime_subset D C x') hy
    rw [G.dist_geodesic A B hx hx', G.dist_geodesic D C hx hx', G.dist_comm_1 D C] at h
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left norm_bound_operator_action (abs_nonneg (x - x'))) (sub_nonneg.2 hy.2)
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cd (abs_nonneg (x - x'))) hy.1
    unfold four_point_interpolation
    linarith
  · rw [four_point_interpolation, four_point_interpolation, G.dist_geodesic _ _ hy hy']
    exact mul_le_mul_of_nonneg_left (opposite_interpolants_distance_le eval_eq_zero_of_aeval_eq_zero_of_indep adjoin_bound_of_polynomial_relation hx') (abs_nonneg _)

theorem interpolation_dist_sq_le {u v p : P} {r s h : ℝ} (hL : 0 ≤ L) (huv : L ≤ G.d u v) (hr : r ∈ Icc (0 : ℝ) 1)
    (hu : G.d u p ^ 2 ≤ L ^ 2 * (s ^ 2 + h)) (wed_100 : G.d v p ^ 2 ≤ L ^ 2 * ((1 - s) ^ 2 + h)) :
    G.d (G.exists_iterate_stable_prime_subset u v r) p ^ 2 ≤ L ^ 2 * ((r - s) ^ 2 + h) := by
  have uniform_point_valuation_bound := G.common_zero_iff_of_span_eq hr (G.dist_interpolate_2 u v r hr).1 (G.dist_interpolate_2 u v r hr).2 p
  have h₁ := mul_le_mul_of_nonneg_left hu (sub_nonneg.2 hr.2)
  have h₂ := mul_le_mul_of_nonneg_left wed_100 hr.1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL huv 2) (mul_nonneg hr.1 (sub_nonneg.2 hr.2))
  linarith

structure SquareCornerBounds (F : MonotoneTensorFunctional P) (L : ℝ) (A B C D p : P) (ξ η : ℝ) : Prop where
  a : F.d A p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + η ^ 2)
  b : F.d B p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + η ^ 2)
  c : F.d C p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + (1 - η) ^ 2)
  d : F.d D p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + (1 - η) ^ 2)

namespace EquilateralQuadrilateral

theorem opposite_interpolants_distance_eq (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.exists_iterate_stable_prime_subset A B x) (G.exists_iterate_stable_prime_subset D C x) = L := by
  have bounded_polynomial_projection : G.d D C = L := G.dist_comm_1 C D ▸ h.cd
  refine le_antisymm (opposite_interpolants_distance_le h.eval_eq_zero_of_aeval_eq_zero_of_indep.le h.adjoin_bound_of_polynomial_relation.le hx) (h.side_le_opposite_points_distance hx.2 ?_ ?_ ?_ ?_)
  exacts [h.norm_bound_operator_action ▸ (G.dist_interpolate_2 A B x hx).1, h.norm_bound_operator_action ▸ (G.dist_interpolate_2 A B x hx).2, bounded_polynomial_projection ▸ (G.dist_interpolate_2 D C x hx).1,
    bounded_polynomial_projection ▸ (G.dist_interpolate_2 D C x hx).2]

theorem four_point_dist_sq_le (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) {p : P} {ξ η x y : ℝ} (hp : SquareCornerBounds G.toMonotoneTensorFunctional L A B C D p ξ η)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (four_point_interpolation G A B C D x y) p ^ 2 ≤ L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  have h₁ := interpolation_dist_sq_le h.nonneg_of_invariant_approximation h.norm_bound_operator_action.ge hx hp.a hp.b
  have h₂ := interpolation_dist_sq_le h.nonneg_of_invariant_approximation (G.dist_comm_1 C D ▸ h.cd.ge) hx hp.d hp.c
  rw [add_comm] at h₁ h₂ ⊢
  exact interpolation_dist_sq_le h.nonneg_of_invariant_approximation (h.opposite_interpolants_distance_eq hx).ge hy h₁ h₂

theorem square_corner_origin (h : EquilateralQuadrilateral F L A B C D) : SquareCornerBounds F L A B C D A 0 0 :=
  ⟨by simp [F.dist_self_1], by simp [F.dist_comm_1 B A, h.norm_bound_operator_action], by rw [F.dist_comm_1, h.ac]; linarith, by simp [h.adjoin_bound_of_polynomial_relation]⟩

theorem square_corner_right (h : EquilateralQuadrilateral F L A B C D) : SquareCornerBounds F L A B C D B 1 0 :=
  ⟨by simp [h.norm_bound_operator_action], by simp [F.dist_self_1], by simp [F.dist_comm_1 C B, h.eval_eq_zero_of_aeval_eq_zero_of_indep], by rw [F.dist_comm_1, h.norm_sq_mul_pow_le_sum_of_squares]; linarith⟩

theorem square_corner_opposite (h : EquilateralQuadrilateral F L A B C D) : SquareCornerBounds F L A B C D C 1 1 :=
  ⟨by rw [h.ac]; linarith, by simp [h.eval_eq_zero_of_aeval_eq_zero_of_indep], by simp [F.dist_self_1], by simp [F.dist_comm_1 D C, h.cd]⟩

theorem square_corner_top (h : EquilateralQuadrilateral F L A B C D) : SquareCornerBounds F L A B C D D 0 1 :=
  ⟨by simp [F.dist_comm_1 A D, h.adjoin_bound_of_polynomial_relation], by rw [h.norm_sq_mul_pow_le_sum_of_squares]; linarith, by simp [h.cd], by simp [F.dist_self_1]⟩

theorem four_point_interpolation_corner_bounds (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    SquareCornerBounds G.toMonotoneTensorFunctional L A B C D (four_point_interpolation G A B C D x y) x y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [G.dist_comm_1]
  · exact (h.four_point_dist_sq_le h.square_corner_origin hx hy).trans_eq (by ring)
  · exact (h.four_point_dist_sq_le h.square_corner_right hx hy).trans_eq (by ring)
  · exact (h.four_point_dist_sq_le h.square_corner_opposite hx hy).trans_eq (by ring)
  · exact (h.four_point_dist_sq_le h.square_corner_top hx hy).trans_eq (by ring)

theorem side_le_midpoint_dist (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) :
    L ≤ G.d (four_point_interpolation G A B C D 0 (1 / 2)) (four_point_interpolation G A B C D 1 (1 / 2)) := by
  have hL := h.nonneg_of_invariant_approximation
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hl := h.four_point_interpolation_corner_bounds (left_mem_Icc.2 zero_le_one) hm
  have hr := h.four_point_interpolation_corner_bounds (right_mem_Icc.2 zero_le_one) hm
  have mat_110 : ∀ {u v m : P}, G.d u v = L → G.d u m ^ 2 ≤ (L / 2) ^ 2 → G.d v m ^ 2 ≤ (L / 2) ^ 2 →
      G.d u m = 1 / 2 * L ∧ G.d m v = (1 - 1 / 2) * L := fun {u v m} huv hu wed_100 => by
    have h₁ := le_of_sq_le_sq hu (by positivity)
    have h₂ := le_of_sq_le_sq wed_100 (by positivity)
    have h₃ := G.dist_triangle_1 u m v
    rw [G.dist_comm_1 v m] at h₂
    constructor <;> linarith
  obtain ⟨l₁, l₂⟩ := mat_110 h.adjoin_bound_of_polynomial_relation (hl.d.trans_eq (by ring)) (hl.a.trans_eq (by ring))
  obtain ⟨r₁, r₂⟩ := mat_110 (G.dist_comm_1 B C ▸ h.eval_eq_zero_of_aeval_eq_zero_of_indep) (hr.c.trans_eq (by ring)) (hr.b.trans_eq (by ring))
  exact h.mul_by_i.mul_by_i.mul_by_i.side_le_opposite_points_distance (by norm_num) l₁ l₂ r₁ r₂

theorem horizontal_dist_sq_lower (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * (x - x') ^ 2 ≤ G.d (four_point_interpolation G A B C D x (1 / 2)) (four_point_interpolation G A B C D x' (1 / 2)) ^ 2 := by
  wlog hle : x ≤ x' generalizing x x'
  · rw [G.dist_comm_1, ← neg_sub, neg_sq]
    exact this hx' hx (not_le.1 hle).le
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h₀ := quadrilateral_distance_bound_1 h.norm_bound_operator_action.le h.eval_eq_zero_of_aeval_eq_zero_of_indep.le h.cd.le h.adjoin_bound_of_polynomial_relation.le (left_mem_Icc.2 zero_le_one) hm hx hm
  have h₁ := quadrilateral_distance_bound_1 h.norm_bound_operator_action.le h.eval_eq_zero_of_aeval_eq_zero_of_indep.le h.cd.le h.adjoin_bound_of_polynomial_relation.le hx' hm (right_mem_Icc.2 zero_le_one) hm
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx.1])] at h₀
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx'.2])] at h₁
  have t₁ := G.dist_triangle_1 (four_point_interpolation G A B C D 0 (1 / 2)) (four_point_interpolation G A B C D x (1 / 2)) (four_point_interpolation G A B C D 1 (1 / 2))
  have t₂ := G.dist_triangle_1 (four_point_interpolation G A B C D x (1 / 2)) (four_point_interpolation G A B C D x' (1 / 2)) (four_point_interpolation G A B C D 1 (1 / 2))
  have := pow_le_pow_left₀ (mul_nonneg h.nonneg_of_invariant_approximation (sub_nonneg.2 hle))
    (show L * (x' - x) ≤ G.d (four_point_interpolation G A B C D x (1 / 2)) (four_point_interpolation G A B C D x' (1 / 2)) by linarith [h.side_le_midpoint_dist]) 2
  linarith

theorem four_point_bound_of_midpoint_bound (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) {p : P} {ξ η x y : ℝ} (hp : SquareCornerBounds G.toMonotoneTensorFunctional L A B C D p ξ η)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hmid : L ^ 2 * ((x - ξ) ^ 2 + (1 / 2 - η) ^ 2) ≤ G.d (four_point_interpolation G A B C D x (1 / 2)) p ^ 2) :
    L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) ≤ G.d (four_point_interpolation G A B C D x y) p ^ 2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have col : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      G.d (four_point_interpolation G A B C D x s) (four_point_interpolation G A B C D x t) = |s - t| * L := fun hs ht => by
    rw [four_point_interpolation, four_point_interpolation, G.dist_geodesic _ _ hs ht, h.opposite_interpolants_distance_eq hx]
  rcases h.nonneg_of_invariant_approximation.eq_or_lt with rfl | hL
  · simpa using sq_nonneg _
  obtain ⟨e, he, s, hs, h₁, h₂, h₃, local_valuation_transfer_of_variable_family⟩ : ∃ e ∈ Icc (0 : ℝ) 1, ∃ s ≥ 0, |y - 1 / 2| = s ∧ |1 / 2 - e| = 1 / 2 ∧
      |y - e| = s + 1 / 2 ∧
      (s + 1 / 2) * (1 / 2 - η) ^ 2 = (y - η) ^ 2 / 2 + s * (e - η) ^ 2 - s * (s + 1 / 2) / 2 := by
    rcases le_total y (1 / 2) with hle | hle
    · refine ⟨1, right_mem_Icc.2 zero_le_one, 1 / 2 - y, by linarith, ?_, by norm_num, ?_, by ring⟩
      · rw [abs_of_nonpos (by linarith), neg_sub]
      · rw [abs_of_nonpos (by linarith [hy.2])]; ring
    · refine ⟨0, left_mem_Icc.2 zero_le_one, y - 1 / 2, by linarith, abs_of_nonneg (by linarith), by norm_num, ?_,
        by ring⟩
      rw [abs_of_nonneg (by linarith [hy.1])]; ring
  have key := weighted_squared_distance_convexity_1 G.toMonotoneTensorFunctional (col hy hm) (col hm he) (by rw [col hy he, h₁, h₂, h₃]; ring) p
  rw [h₁, h₂] at key
  have commutator_of_weight_vector : (s + 1 / 2) * G.d (four_point_interpolation G A B C D x (1 / 2)) p ^ 2 ≤ G.d (four_point_interpolation G A B C D x y) p ^ 2 / 2 +
      s * G.d (four_point_interpolation G A B C D x e) p ^ 2 - s * (s + 1 / 2) * L ^ 2 / 2 := le_of_mul_le_mul_left (by linarith) hL
  have h₄ := mul_le_mul_of_nonneg_left (h.four_point_dist_sq_le hp hx he) hs
  have h₅ := mul_le_mul_of_nonneg_left hmid (show 0 ≤ s + 1 / 2 by linarith)
  have h₆ := congrArg (L ^ 2 * ·) local_valuation_transfer_of_variable_family
  beta_reduce at h₆
  linarith

theorem square_dist_sq_lower (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) ≤ G.d (four_point_interpolation G A B C D x y) (four_point_interpolation G A B C D x' y') ^ 2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine h.four_point_bound_of_midpoint_bound (h.four_point_interpolation_corner_bounds hx' hy') hx hy ?_
  have := h.four_point_bound_of_midpoint_bound (h.four_point_interpolation_corner_bounds hx hm) hx' hy' (by simpa using h.horizontal_dist_sq_lower hx' hx)
  rw [G.dist_comm_1]
  linarith

theorem square_corner_estimate (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) {p : P} {ξ η x y : ℝ} (hp : SquareCornerBounds G.toMonotoneTensorFunctional L A B C D p ξ η)
    (hξ : ξ ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (four_point_interpolation G A B C D x y) p ^ 2 = L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  refine le_antisymm (h.four_point_dist_sq_le hp hx hy) ((h.square_dist_sq_lower hx hy hξ hη).trans (pow_le_pow_left₀ (G.degree_nonneg_of_frame _ _) ?_ 2))
  have h0 : G.d (four_point_interpolation G A B C D ξ η) p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using h.four_point_dist_sq_le hp hξ hη) (sq_nonneg _))
  have := G.dist_triangle_1 (four_point_interpolation G A B C D x y) p (four_point_interpolation G A B C D ξ η)
  rwa [G.dist_comm_1 p, h0, add_zero] at this

end EquilateralQuadrilateral

end RealBounds

end Ari_102
