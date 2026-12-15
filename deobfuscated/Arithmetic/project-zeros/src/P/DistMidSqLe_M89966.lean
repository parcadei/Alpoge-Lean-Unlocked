module
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

open scoped NNReal
namespace com_125
open Ari_102 Ari_102.MetricCone

variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X]

theorem dist_mid_sq_le (x y z : X) :
    dist z (Had_100.mid x y) ^ 2 ≤ dist z x ^ 2 / 2 + dist z y ^ 2 / 2 - dist x y ^ 2 / 4 := by
  have h := Had_100.dist_sq_geodesic_le x y z (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have e : Had_100.mid x y = Had_100.exists_iterate_stable_prime_subset x y (1 / 2) := rfl
  rw [e]
  linarith

theorem dist_left_mid_sq_le (x y : X) : dist x (Had_100.mid x y) ^ 2 ≤ dist x y ^ 2 / 4 := by
  have h := dist_mid_sq_le x y x
  rw [dist_self] at h
  linarith

theorem dist_right_mid_sq_le (x y : X) : dist y (Had_100.mid x y) ^ 2 ≤ dist x y ^ 2 / 4 := by
  have h := dist_mid_sq_le x y y
  rw [dist_self, dist_comm y x] at h
  linarith

theorem dist_sq_quadrilateral_le (x y a b : X) :
    dist x b ^ 2 + dist y a ^ 2 ≤ dist x a ^ 2 + dist y b ^ 2 + 2 * dist x y * dist a b := by
  have h := pairing_mixed_sub_le x y a b
  have e1 := dist_sq_eq_symm_integral x a
  have e2 := dist_sq_eq_symm_integral y a
  have spe_100 := dist_sq_eq_symm_integral x b
  have finite_prime_condition_of_max_valuation_diff := dist_sq_eq_symm_integral y b
  linarith

theorem box_add_eq_mid_double (x y : X) : x ⊞₂ y = Had_100.mid ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) := by
  rw [midpoint_eq_half_smul_sum, ← smul_metric_cone_box, smul_smul]
  norm_num

theorem dist_sum_sq_le_sub {A B F x y S : X} {r : ℝ≥0} (hx : x = A ⊞₂ r • F) (hy : y = B ⊞₂ r • F)
    (hS : S = A ⊞₂ B) : dist (x ⊞₂ y) (S ⊞₂ (2 * r) • F) ^ 2 ≤ dist A B ^ 2 - dist x y ^ 2 := by
  have mem_succ_of_bounded_iteration : isi_100 x ^ 2 = isi_100 A ^ 2 + r ^ 2 * isi_100 F ^ 2 + 2 * r * matrix_family_bilinear_form A F := by
    rw [hx, norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right]; ring
  have ny : isi_100 y ^ 2 = isi_100 B ^ 2 + r ^ 2 * isi_100 F ^ 2 + 2 * r * matrix_family_bilinear_form B F := by
    rw [hy, norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right]; ring
  have scale_cutoff_1 : isi_100 S ^ 2 = isi_100 A ^ 2 + isi_100 B ^ 2 + 2 * matrix_family_bilinear_form A B := by rw [hS, norm_add_sq_1]
  have nu := norm_add_sq_1 x y
  have integral_field_realization_norm_of_coords : isi_100 (S ⊞₂ (2 * r) • F) ^ 2 = isi_100 S ^ 2 + 4 * r ^ 2 * isi_100 F ^ 2 + 4 * r * matrix_family_bilinear_form S F := by
    rw [norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right]; push_cast; ring
  have duv := dist_sq_eq_symm_integral (x ⊞₂ y) (S ⊞₂ (2 * r) • F)
  have h_loc_18553 := dist_sq_eq_symm_integral x y
  have h_loc_9249 := dist_sq_eq_symm_integral A B
  have p1 := pairing_box_add_of_opposite (x ⊞₂ y) S ((2 * r) • F)
  rw [matrix_family_bilinear_form_smul_right] at p1
  push_cast at p1
  have p2 := pairing_box_add_of_opposite S x y
  have projection_eq_of_bracket_eq_zero := pairing_box_add_of_opposite S A (r • F)
  rw [matrix_family_bilinear_form_smul_right, ← hx] at projection_eq_of_bracket_eq_zero
  have transpose_mul_form_eq_form_mul := pairing_box_add_of_opposite S B (r • F)
  rw [matrix_family_bilinear_form_smul_right, ← hy] at transpose_mul_form_eq_form_mul
  have closed_pair_orbit_bound := pairing_box_add_of_opposite A A B
  rw [← hS, pairing_self_eq_norm_sq] at closed_pair_orbit_bound
  have mul_vec_mem := pairing_box_add_of_opposite B A B
  rw [← hS, pairing_self_eq_norm_sq] at mul_vec_mem
  have meromorphic_data := pairing_box_add_of_opposite F x y
  rw [matrix_family_pairing_comm F (x ⊞₂ y)] at meromorphic_data
  have eip_100 := pairing_box_add_of_opposite F A (r • F)
  rw [matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, ← hx, matrix_family_pairing_comm F A] at eip_100
  have h_loc_6805 := pairing_box_add_of_opposite F B (r • F)
  rw [matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, ← hy, matrix_family_pairing_comm F B] at h_loc_6805
  have hr : (0 : ℝ) ≤ r := r.2
  have h_loc_15742 := mul_le_mul_of_nonneg_left (le_trans (add_le_add eip_100 h_loc_6805) meromorphic_data) (by positivity : (0 : ℝ) ≤ 2 * r)
  have c1 := matrix_family_pairing_comm (x ⊞₂ y) S
  have curve_point_vanishing_of_fiber_hypotheses := matrix_family_pairing_comm A S
  have integer_ring_criterion_of_saturation := matrix_family_pairing_comm B S
  have curve_point_bound_of_auxiliary_bounds := matrix_family_pairing_comm B A
  linarith

theorem dist_sq_pairing_defect_le (A B F : X) (r : ℝ≥0) :
    dist ((2 : ℝ≥0) • (r • F)) (A ⊞₂ B) ^ 2 =
      (dist ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • (r • F)) ^ 2 + dist ((2 : ℝ≥0) • B) ((2 : ℝ≥0) • (r • F)) ^ 2) / 2 -
        dist A B ^ 2 - 4 * r * (matrix_family_bilinear_form (A ⊞₂ B) F - matrix_family_bilinear_form A F - matrix_family_bilinear_form B F) := by
  have d1 := dist_sq_eq_symm_integral ((2 : ℝ≥0) • (r • F)) (A ⊞₂ B)
  have d2 := dist_sq_eq_symm_integral ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • (r • F))
  have d3 := dist_sq_eq_symm_integral ((2 : ℝ≥0) • B) ((2 : ℝ≥0) • (r • F))
  have analytic_complexity_bound := dist_sq_eq_symm_integral A B
  have n1 : isi_100 ((2 : ℝ≥0) • (r • F)) = 2 * r * isi_100 F := by rw [gauss_valuation_smul, gauss_valuation_smul]; push_cast; ring
  have power_growth_estimate_of_le_pow : isi_100 ((2 : ℝ≥0) • A) = 2 * isi_100 A := by rw [gauss_valuation_smul]; push_cast; ring
  have polynomial_bound_by_sixth_power : isi_100 ((2 : ℝ≥0) • B) = 2 * isi_100 B := by rw [gauss_valuation_smul]; push_cast; ring
  have eight_mul_sq_le_add_three_cube := norm_add_sq_1 A B
  have ist_101 : matrix_family_bilinear_form ((2 : ℝ≥0) • (r • F)) (A ⊞₂ B) = 2 * r * matrix_family_bilinear_form (A ⊞₂ B) F := by
    rw [bilinear_form_smul_left, bilinear_form_smul_left, matrix_family_pairing_comm F]; push_cast; ring
  have ite_101 : matrix_family_bilinear_form ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • (r • F)) = 4 * r * matrix_family_bilinear_form A F := by
    rw [bilinear_form_smul_invariant, matrix_family_bilinear_form_smul_right]; push_cast; ring
  have ite_102 : matrix_family_bilinear_form ((2 : ℝ≥0) • B) ((2 : ℝ≥0) • (r • F)) = 4 * r * matrix_family_bilinear_form B F := by
    rw [bilinear_form_smul_invariant, matrix_family_bilinear_form_smul_right]; push_cast; ring
  rw [n1, eight_mul_sq_le_add_three_cube, ist_101] at d1
  rw [power_growth_estimate_of_le_pow, n1, ite_101] at d2
  rw [polynomial_bound_by_sixth_power, n1, ite_102] at d3
  rw [d1, d2, d3]
  linarith

theorem four_point_distance_bound {a b f x y S : X} (hx : x = Had_100.mid a f) (hy : y = Had_100.mid b f)
    (hS : S = Had_100.mid a b) :
    dist f S ^ 2 ≤ (dist a f ^ 2 + dist b f ^ 2) / 2 + dist x y * dist a b - dist a b ^ 2 / 2 - dist x y ^ 2 := by
  have h1 := dist_mid_sq_le x y f
  have h2 := dist_right_mid_sq_le a f
  rw [← hx] at h2
  have h3 := dist_right_mid_sq_le b f
  rw [← hy] at h3
  have h4 := dist_mid_sq_le x y S
  rw [dist_comm S x, dist_comm S y] at h4
  have h5 := dist_mid_sq_le a b x
  rw [← hS] at h5
  have abv_100 := dist_mid_sq_le a b y
  rw [← hS] at abv_100
  have h7 := dist_left_mid_sq_le a f
  rw [← hx, dist_comm a x] at h7
  have h_loc_9582 := dist_left_mid_sq_le b f
  rw [← hy, dist_comm b y] at h_loc_9582
  have h_loc_102 := dist_sq_quadrilateral_le x y a b
  have hlo_156 := dist_triangle f (Had_100.mid x y) S
  rw [dist_comm (Had_100.mid x y) S] at hlo_156
  have h_loc_5274 := pow_le_pow_left₀ dist_nonneg hlo_156 2
  have h12 := sq_nonneg (dist f (Had_100.mid x y) - dist S (Had_100.mid x y))
  nlinarith

theorem pairing_add_defect_bound {A B F x y : X} {r : ℝ≥0} (hx : x = A ⊞₂ r • F) (hy : y = B ⊞₂ r • F) :
    (dist A B - dist x y) ^ 2 ≤ 4 * r * (matrix_family_bilinear_form (A ⊞₂ B) F - matrix_family_bilinear_form A F - matrix_family_bilinear_form B F) := by
  have key := four_point_distance_bound (hx.trans (box_add_eq_mid_double A (r • F))) (hy.trans (box_add_eq_mid_double B (r • F)))
    (box_add_eq_mid_double A B)
  have h_loc_14126 := dist_sq_pairing_defect_le A B F r
  have h_loc_14802 : dist ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • B) = 2 * dist A B := by rw [MetricCone.dist_smul_smul]; push_cast; ring
  rw [h_loc_14802] at key
  nlinarith

theorem sq_sub_sq_le_mul_sqrt {c D t : ℝ} (hD0 : 0 ≤ D) (h_loc_1476 : D ≤ c) (h : (c - D) ^ 2 ≤ 4 * t) :
    c ^ 2 - D ^ 2 ≤ 4 * c * √t := by
  have ht : 0 ≤ t := by nlinarith [sq_nonneg (c - D)]
  have hs := Real.sq_sqrt ht
  have hs0 := Real.sqrt_nonneg t
  have h1 : c - D ≤ 2 * √t := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0 : ℝ) < c - D + 2 * √t)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ c + D),
    mul_le_mul_of_nonneg_left (by linarith : c + D ≤ 2 * c) (by linarith : (0 : ℝ) ≤ 2 * √t)]

theorem dist_add_pairing_identity (A B F : X) (r : ℝ≥0) :
    dist ((A ⊞₂ r • F) ⊞₂ (B ⊞₂ r • F)) ((A ⊞₂ B) ⊞₂ (2 * r) • F) ^ 2 ≤
      4 * dist A B * √(r * (matrix_family_bilinear_form (A ⊞₂ B) F - matrix_family_bilinear_form A F - matrix_family_bilinear_form B F)) := by
  have h1 := dist_sum_sq_le_sub (A := A) (B := B) (F := F) (r := r) rfl rfl rfl
  have h2 := pairing_add_defect_bound (A := A) (B := B) (F := F) (r := r) (x := A ⊞₂ r • F) (y := B ⊞₂ r • F) rfl rfl
  have hD : dist (A ⊞₂ r • F) (B ⊞₂ r • F) ≤ dist A B := by
    have h := dist_translate_scaled_sum A (r • F) B (r • F)
    rwa [dist_self, add_zero] at h
  refine h1.trans (sq_sub_sq_le_mul_sqrt dist_nonneg hD ?_)
  linarith

end com_125
