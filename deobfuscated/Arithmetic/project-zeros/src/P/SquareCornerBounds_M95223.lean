module

public import P.NonnegOfInvariantApproximation_M94712

@[expose] public section

open Set

namespace Ari_102

namespace RealBounds
variable {P : Type} {F : MonotoneTensorFunctional P} {G : GeodesicTensorFunctional P} {L : ℝ} {A B C D : P}

def four_point_interpolation (G : GeodesicTensorFunctional P) (A B C D : P) (x y : ℝ) : P := G.exists_iterate_stable_prime_subset (G.exists_iterate_stable_prime_subset A B x) (G.exists_iterate_stable_prime_subset D C x) y

private theorem half_characteristic_mem_level : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem opposite_interpolants_distance_le (eval_eq_zero_of_aeval_eq_zero_of_indep : G.d B C ≤ L) (adjoin_bound_of_polynomial_relation : G.d D A ≤ L) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.exists_iterate_stable_prime_subset A B x) (G.exists_iterate_stable_prime_subset D C x) ≤ L := by
  have := G.interpolation_distance_convex A B D C hx
  rw [G.dist_comm_1 A D] at this
  nlinarith [hx.1, hx.2]

theorem quadrilateral_distance_bound_1 (norm_bound_operator_action : G.d A B ≤ L) (eval_eq_zero_of_aeval_eq_zero_of_indep : G.d B C ≤ L) (cd : G.d C D ≤ L)
    (adjoin_bound_of_polynomial_relation : G.d D A ≤ L) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    G.d (four_point_interpolation G A B C D x y) (four_point_interpolation G A B C D x' y') ≤ |x - x'| * L + |y - y'| * L := by
  have h1 := G.interpolation_distance_convex (G.exists_iterate_stable_prime_subset A B x) (G.exists_iterate_stable_prime_subset D C x) (G.exists_iterate_stable_prime_subset A B x') (G.exists_iterate_stable_prime_subset D C x') hy
  rw [G.dist_geodesic A B hx hx', G.dist_geodesic D C hx hx', G.dist_comm_1 D C] at h1
  have := G.dist_triangle_1 (four_point_interpolation G A B C D x y) (four_point_interpolation G A B C D x' y) (four_point_interpolation G A B C D x' y')
  simp only [four_point_interpolation] at this ⊢
  have a0 := abs_nonneg (x - x')
  nlinarith [mul_le_mul_of_nonneg_left norm_bound_operator_action a0, mul_le_mul_of_nonneg_left cd a0, hy.1, hy.2,
    mul_le_mul_of_nonneg_left (opposite_interpolants_distance_le eval_eq_zero_of_aeval_eq_zero_of_indep adjoin_bound_of_polynomial_relation hx') (abs_nonneg (y - y')),
    G.dist_geodesic (G.exists_iterate_stable_prime_subset A B x') (G.exists_iterate_stable_prime_subset D C x') hy hy']

theorem interpolation_dist_sq_le {u v p : P} {r s h : ℝ} (hL : 0 ≤ L) (huv : L ≤ G.d u v)
    (hr : r ∈ Icc (0 : ℝ) 1) (hu : G.d u p ^ 2 ≤ L ^ 2 * (s ^ 2 + h))
    (wed_100 : G.d v p ^ 2 ≤ L ^ 2 * ((1 - s) ^ 2 + h)) :
    G.d (G.exists_iterate_stable_prime_subset u v r) p ^ 2 ≤ L ^ 2 * ((r - s) ^ 2 + h) := by
  have hc := G.common_zero_iff_of_span_eq hr (G.dist_interpolate_2 u v r hr).1 (G.dist_interpolate_2 u v r hr).2 p
  have h1 := sub_nonneg.2 hr.2
  nlinarith [mul_le_mul_of_nonneg_left hu h1, mul_le_mul_of_nonneg_left wed_100 hr.1,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL huv 2) (mul_nonneg hr.1 h1)]

structure SquareCornerBounds (F : MonotoneTensorFunctional P) (L : ℝ) (A B C D p : P) (ξ η : ℝ) : Prop where
  a : F.d A p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + η ^ 2)
  b : F.d B p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + η ^ 2)
  c : F.d C p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + (1 - η) ^ 2)
  d : F.d D p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + (1 - η) ^ 2)

private theorem distance_sq_extrapolation_bound {X M E z : P} {s a b c : ℝ} (hL : 0 < L) (hs : 0 ≤ s)
    (h₁ : F.d X M = s * L) (h₂ : F.d M E = 1 / 2 * L) (h₃ : F.d X E = s * L + 1 / 2 * L)
    (hM : L ^ 2 * a ≤ F.d M z ^ 2) (hE : F.d E z ^ 2 ≤ L ^ 2 * b)
    (hc : c = (2 * s + 1) * a - 2 * s * b + s * (s + 1 / 2)) : L ^ 2 * c ≤ F.d X z ^ 2 := by
  have := weighted_squared_distance_convexity_1 F h₁ h₂ h₃ z
  have : (s + 1 / 2) * F.d M z ^ 2 ≤
      1 / 2 * F.d X z ^ 2 + s * F.d E z ^ 2 - s / 2 * (s + 1 / 2) * L ^ 2 :=
    le_of_mul_le_mul_left (by linarith) hL
  subst hc
  linarith [mul_le_mul_of_nonneg_left hM (by linarith : (0 : ℝ) ≤ 2 * s + 1),
    mul_le_mul_of_nonneg_left hE hs]

namespace EquilateralQuadrilateral

theorem opposite_interpolants_distance_eq (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.exists_iterate_stable_prime_subset A B x) (G.exists_iterate_stable_prime_subset D C x) = L := by
  have h1 := G.dist_interpolate_2 A B x hx
  have h2 := G.dist_interpolate_2 D C x hx
  rw [h.norm_bound_operator_action] at h1
  rw [G.dist_comm_1 D C, h.cd] at h2
  exact le_antisymm (opposite_interpolants_distance_le h.eval_eq_zero_of_aeval_eq_zero_of_indep.le h.adjoin_bound_of_polynomial_relation.le hx) (h.side_le_opposite_points_distance hx.2 h1.1 h1.2 h2.1 h2.2)

theorem four_point_dist_sq_le (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : SquareCornerBounds G.toMonotoneTensorFunctional L A B C D p ξ η) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (four_point_interpolation G A B C D x y) p ^ 2 ≤ L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  have hL := h.nonneg_of_invariant_approximation
  have e1 := interpolation_dist_sq_le hL h.norm_bound_operator_action.ge hx hp.a hp.b
  have e2 := interpolation_dist_sq_le hL (by rw [G.dist_comm_1]; exact h.cd.ge) hx hp.d hp.c
  have spe_100 := interpolation_dist_sq_le (p := p) (s := η) (h := (x - ξ) ^ 2) hL (h.opposite_interpolants_distance_eq hx).ge hy
    (by linarith) (by linarith)
  unfold four_point_interpolation
  linarith

theorem square_corner_origin (h : EquilateralQuadrilateral F L A B C D) : SquareCornerBounds F L A B C D A 0 0 := by
  constructor <;> simp [F.dist_self_1, F.dist_comm_1 B A, F.dist_comm_1 C A, h.norm_bound_operator_action, h.ac, h.adjoin_bound_of_polynomial_relation] <;> linarith

theorem square_corner_right (h : EquilateralQuadrilateral F L A B C D) : SquareCornerBounds F L A B C D B 1 0 := by
  constructor <;> simp [F.dist_self_1, F.dist_comm_1 C B, F.dist_comm_1 D B, h.norm_bound_operator_action, h.eval_eq_zero_of_aeval_eq_zero_of_indep, h.norm_sq_mul_pow_le_sum_of_squares] <;> linarith

theorem square_corner_opposite (h : EquilateralQuadrilateral F L A B C D) : SquareCornerBounds F L A B C D C 1 1 := by
  constructor <;> simp [F.dist_self_1, F.dist_comm_1 D C, h.ac, h.eval_eq_zero_of_aeval_eq_zero_of_indep, h.cd] <;> linarith

theorem square_corner_top (h : EquilateralQuadrilateral F L A B C D) : SquareCornerBounds F L A B C D D 0 1 := by
  constructor <;> simp [F.dist_self_1, F.dist_comm_1 A D, h.adjoin_bound_of_polynomial_relation, h.norm_sq_mul_pow_le_sum_of_squares, h.cd] <;> linarith

theorem four_point_interpolation_corner_bounds (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : SquareCornerBounds G.toMonotoneTensorFunctional L A B C D (four_point_interpolation G A B C D x y) x y :=
  ⟨by rw [G.dist_comm_1]; linarith [h.four_point_dist_sq_le h.square_corner_origin hx hy],
    by rw [G.dist_comm_1]; linarith [h.four_point_dist_sq_le h.square_corner_right hx hy],
    by rw [G.dist_comm_1]; linarith [h.four_point_dist_sq_le h.square_corner_opposite hx hy],
    by rw [G.dist_comm_1]; linarith [h.four_point_dist_sq_le h.square_corner_top hx hy]⟩

private theorem exists_balanced_sum_decomposition {p q m : P} (hpq : F.d p q = L) (hp : F.d p m ^ 2 ≤ L ^ 2 / 4)
    (hq : F.d q m ^ 2 ≤ L ^ 2 / 4) : F.d p m = 1 / 2 * L ∧ F.d m q = (1 - 1 / 2) * L := by
  have hL : 0 ≤ L := hpq ▸ F.degree_nonneg_of_frame p q
  have h1 : F.d p m ≤ L / 2 := by nlinarith [F.degree_nonneg_of_frame p m]
  have h2 : F.d q m ≤ L / 2 := by nlinarith [F.degree_nonneg_of_frame q m]
  have := F.dist_triangle_1 p m q
  rw [F.dist_comm_1 m q] at this ⊢
  constructor <;> linarith

theorem side_le_midpoint_dist (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) :
    L ≤ G.d (four_point_interpolation G A B C D 0 (1 / 2)) (four_point_interpolation G A B C D 1 (1 / 2)) := by
  have h0 := h.four_point_interpolation_corner_bounds (x := 0) ⟨le_rfl, zero_le_one⟩ half_characteristic_mem_level
  have h1 := h.four_point_interpolation_corner_bounds (x := 1) ⟨zero_le_one, le_rfl⟩ half_characteristic_mem_level
  obtain ⟨z₁, z₂⟩ := exists_balanced_sum_decomposition (m := four_point_interpolation G A B C D 0 (1 / 2)) h.adjoin_bound_of_polynomial_relation (by linarith [h0.d])
    (by linarith [h0.a])
  obtain ⟨u₁, finite_index_system_data⟩ := exists_balanced_sum_decomposition (m := four_point_interpolation G A B C D 1 (1 / 2)) ((G.dist_comm_1 C B).trans h.eval_eq_zero_of_aeval_eq_zero_of_indep)
    (by linarith [h1.c]) (by linarith [h1.b])
  exact h.mul_by_i.mul_by_i.mul_by_i.side_le_opposite_points_distance (by norm_num) z₁ z₂ u₁ finite_index_system_data

theorem horizontal_dist_sq_lower (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * (x - x') ^ 2 ≤ G.d (four_point_interpolation G A B C D x (1 / 2)) (four_point_interpolation G A B C D x' (1 / 2)) ^ 2 := by
  wlog hxx : x ≤ x' generalizing x x'
  · have := this hx' hx (by linarith)
    rw [G.dist_comm_1]
    linarith
  have l1 := quadrilateral_distance_bound_1 h.norm_bound_operator_action.le h.eval_eq_zero_of_aeval_eq_zero_of_indep.le h.cd.le h.adjoin_bound_of_polynomial_relation.le ⟨le_rfl, zero_le_one⟩ half_characteristic_mem_level hx
    half_characteristic_mem_level
  have exists_square_decomposition_of_quartic := quadrilateral_distance_bound_1 h.norm_bound_operator_action.le h.eval_eq_zero_of_aeval_eq_zero_of_indep.le h.cd.le h.adjoin_bound_of_polynomial_relation.le hx' half_characteristic_mem_level ⟨zero_le_one, le_rfl⟩
    half_characteristic_mem_level
  rw [abs_of_nonpos (by linarith [hx.1]), sub_self, abs_zero] at l1
  rw [abs_of_nonpos (by linarith [hx'.2]), sub_self, abs_zero] at exists_square_decomposition_of_quartic
  set S := four_point_interpolation G A B C D
  have key : (x' - x) * L ≤ G.d (S x (1 / 2)) (S x' (1 / 2)) := by
    linarith [h.side_le_midpoint_dist, G.dist_triangle_1 (S 0 (1 / 2)) (S x (1 / 2)) (S 1 (1 / 2)),
      G.dist_triangle_1 (S x (1 / 2)) (S x' (1 / 2)) (S 1 (1 / 2))]
  linarith [pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hxx) h.nonneg_of_invariant_approximation) key 2]

theorem four_point_bound_of_midpoint_bound (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : SquareCornerBounds G.toMonotoneTensorFunctional L A B C D p ξ η) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hmid : L ^ 2 * ((x - ξ) ^ 2 + (1 / 2 - η) ^ 2) ≤ G.d (four_point_interpolation G A B C D x (1 / 2)) p ^ 2) :
    L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) ≤ G.d (four_point_interpolation G A B C D x y) p ^ 2 := by
  rcases h.nonneg_of_invariant_approximation.eq_or_lt with hL | hL
  · rw [← hL]
    linarith [sq_nonneg (G.d (four_point_interpolation G A B C D x y) p)]
  have hd : ∀ {t t'}, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      G.d (four_point_interpolation G A B C D x t) (four_point_interpolation G A B C D x t') = |t - t'| * L := fun ht ht' => by
    simp only [four_point_interpolation, G.dist_geodesic _ _ ht ht', h.opposite_interpolants_distance_eq hx]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases le_total y (1 / 2) with h' | h'
  · exact distance_sq_extrapolation_bound (s := 1 / 2 - y) hL (by linarith)
      ((hd hy half_characteristic_mem_level).trans (by rw [abs_of_nonpos (by linarith)]; ring))
      ((hd half_characteristic_mem_level h1).trans (by rw [abs_of_nonpos (by norm_num)]; ring))
      ((hd hy h1).trans (by rw [abs_of_nonpos (by linarith)]; ring)) hmid (h.four_point_dist_sq_le hp hx h1)
      (by ring)
  · exact distance_sq_extrapolation_bound (s := y - 1 / 2) hL (by linarith)
      ((hd hy half_characteristic_mem_level).trans (by rw [abs_of_nonneg (by linarith)]))
      ((hd half_characteristic_mem_level h0).trans (by rw [abs_of_nonneg (by norm_num)]; ring))
      ((hd hy h0).trans (by rw [abs_of_nonneg (by linarith)]; ring)) hmid (h.four_point_dist_sq_le hp hx h0)
      (by ring)

theorem square_dist_sq_lower (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) ≤
      G.d (four_point_interpolation G A B C D x y) (four_point_interpolation G A B C D x' y') ^ 2 := by
  have h1 := h.four_point_bound_of_midpoint_bound (h.four_point_interpolation_corner_bounds hx half_characteristic_mem_level) hx' hy'
    (by linarith [h.horizontal_dist_sq_lower hx' hx])
  exact h.four_point_bound_of_midpoint_bound (h.four_point_interpolation_corner_bounds hx' hy') hx hy (by rw [G.dist_comm_1]; linarith)

theorem square_corner_estimate (h : EquilateralQuadrilateral G.toMonotoneTensorFunctional L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : SquareCornerBounds G.toMonotoneTensorFunctional L A B C D p ξ η) (hξ : ξ ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (four_point_interpolation G A B C D x y) p ^ 2 = L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  refine le_antisymm (h.four_point_dist_sq_le hp hx hy) ?_
  have hb : G.d (four_point_interpolation G A B C D ξ η) p = 0 := by
    nlinarith [G.degree_nonneg_of_frame (four_point_interpolation G A B C D ξ η) p, h.four_point_dist_sq_le hp hξ hη]
  have t := G.dist_triangle_1 (four_point_interpolation G A B C D x y) p (four_point_interpolation G A B C D ξ η)
  rw [G.dist_comm_1 p, hb] at t
  linarith [pow_le_pow_left₀ (G.degree_nonneg_of_frame _ _) t 2, h.square_dist_sq_lower hx hy hξ hη]

end EquilateralQuadrilateral

end RealBounds

end Ari_102
