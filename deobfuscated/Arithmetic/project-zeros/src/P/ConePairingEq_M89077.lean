module

public import P.DistLeOfRareResidueError_M97387
public import P.NormalizeEqSelfOfZero_M27767
import P.ResidueMapPreservesInvariants_M93060
import P.BinarySumComm_M19347
import P.DistNormalizeLeOfZero_M88122
import P.LocalDefectBound_M63302
import P.PrimeProjectionErrorBound_M17862

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantResidueModel
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis com_125.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}

theorem lifted_pairing_bound (Z : GradedCoefficientSystem B ι R) (y z : M.F) :
    dist (Z.map_105 (y ⊞₂ z)) (Z.map_105 y ⊞₂ Z.map_105 z) ^ 2 ≤
      2 * (matrix_family_bilinear_form (Z.map_105 y).exists_maximal_ideal_of_valuation (Z.map_105 z).exists_maximal_ideal_of_valuation - matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation) := by
  have hM : Ari_102.paired_integrals_eq_diagonal (M.Sub Unit) = 1 := Fin_101.weight_integral_eq_double_sum.trans B.pairing_singleton_eq_integral
  have hR : Ari_102.paired_integrals_eq_diagonal (R.Sub Unit) = 1 := Fin_101.weight_integral_eq_double_sum.trans Z.diagonal_eq_one_1
  obtain ⟨m1, n1⟩ := Z.residue_map_preserves_invariants y
  obtain ⟨dot_product_singleton_words, power_growth_estimate_of_le_pow⟩ := Z.residue_map_preserves_invariants z
  obtain ⟨-, polynomial_bound_by_sixth_power⟩ := Z.residue_map_preserves_invariants (y ⊞₂ z)
  rw [Mri_100.bilinear_form_centered hR, Mri_100.bilinear_form_centered hM, m1, dot_product_singleton_words]
  have ist_101 := Z.pairing_le_residue_pairing (y ⊞₂ z) y
  have ite_101 := Z.pairing_le_residue_pairing (y ⊞₂ z) z
  have ite_102 := pairing_box_add_of_opposite (Z.map_105 (y ⊞₂ z)) (Z.map_105 y) (Z.map_105 z)
  have e1 := ContinuousWeights.pairing_add_self y z
  have e2 := ContinuousWeights.pairing_add_self z y
  rw [binary_sum_comm z y] at e2
  have evr_100 := norm_add_sq_1 y z
  have blm_100 := norm_add_sq_1 (Z.map_105 y) (Z.map_105 z)
  rw [n1, power_growth_estimate_of_le_pow] at blm_100
  have d := dist_sq_eq_symm_integral (Z.map_105 (y ⊞₂ z)) (Z.map_105 y ⊞₂ Z.map_105 z)
  rw [polynomial_bound_by_sixth_power] at d
  have c1 := matrix_family_pairing_comm (y ⊞₂ z) y
  have c2 := matrix_family_pairing_comm (y ⊞₂ z) z
  have curve_point_vanishing_of_fiber_hypotheses := matrix_family_pairing_comm z y
  nlinarith

theorem residue_pairing_formula (Z : GradedCoefficientSystem B ι R) {w y z : M.F} (hw : w.mul_volume_ball_le_lintegral_of_circle_average = 0) (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hz : z.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    B.exists_alg_closed_valuation_extension.b w (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent y) + matrix_family_bilinear_form w z -
        isi_100 w * √(2 * (matrix_family_bilinear_form (Z.map_105 y).exists_maximal_ideal_of_valuation (Z.map_105 z).exists_maximal_ideal_of_valuation - matrix_family_bilinear_form y z + 2 * isi_100 z)) ≤
      B.exists_alg_closed_valuation_extension.b w (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (y ⊞₂ z)) := by
  have hb := com_125.local_defect_bound B.exists_alg_closed_valuation_extension hw hy hz
  have hu := PrimeIdealModel.prime_projection_error_bound Z z y 1
  rw [_root_.one_smul, NNReal.coe_one, one_mul, com_125.normalize_eq_self_of_zero hz] at hu
  have c1 := matrix_family_pairing_comm (Z.map_105 z).exists_maximal_ideal_of_valuation (Z.map_105 y).exists_maximal_ideal_of_valuation
  have c2 := matrix_family_pairing_comm z y
  have hd : 2 * com_125.local_derivation_defect B.exists_alg_closed_valuation_extension z y ≤ 2 * (matrix_family_bilinear_form (Z.map_105 y).exists_maximal_ideal_of_valuation (Z.map_105 z).exists_maximal_ideal_of_valuation - matrix_family_bilinear_form y z + 2 * isi_100 z) := by
    unfold com_125.local_derivation_defect
    linarith
  have hs := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (matrix_norm_nonneg w)
  linarith

theorem residue_map_dist_bound (Z : GradedCoefficientSystem B ι R) {y y' : M.F} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hy' : y'.mul_volume_ball_le_lintegral_of_circle_average = 0) {t₀ : ℝ≥0}
    (ht : 0 < t₀) {w : ℝ} (hw : dist (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (t₀ • y)) (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (t₀ • y')) ≤ w) :
    dist (Z.map_105 y) (Z.map_105 y') ^ 2 ≤ isi_100 y' ^ 2 - isi_100 y ^ 2 + 2 * isi_100 y * (w + 2) / t₀ := by
  have exc_101 : (0 : ℝ) < t₀ := ht
  have h_loc_18247 : (t₀ • y).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hy, mul_zero]
  have h_loc_5031 : (t₀ • y').mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hy', mul_zero]
  have h1 := (B.exists_alg_closed_valuation_extension.pairing_le_and_dist_sq_le y (t₀ • y)).1
  rw [com_125.normalize_eq_self_of_zero hy, com_125.normalize_eq_self_of_zero h_loc_18247, matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq] at h1
  have h2 := com_125.pairing_lipschitz_on_zero_fiber B.exists_alg_closed_valuation_extension hy (B.exists_alg_closed_valuation_extension.filtration_projection_properties (t₀ • y) (t₀ • y)).2.1
    (B.exists_alg_closed_valuation_extension.filtration_projection_properties (t₀ • y') (t₀ • y')).2.1
  have h2' := (abs_le.mp h2).2
  have h3 := PrimeIdealModel.prime_projection_error_bound Z y y' t₀
  obtain ⟨m1, n1⟩ := Z.residue_map_preserves_invariants y
  obtain ⟨dot_product_singleton_words, power_growth_estimate_of_le_pow⟩ := Z.residue_map_preserves_invariants y'
  rw [com_125.normalize_eq_self_of_zero hy, com_125.normalize_eq_self_of_zero (m1.trans hy), com_125.normalize_eq_self_of_zero (dot_product_singleton_words.trans hy')] at h3
  have d := dist_sq_eq_symm_integral (Z.map_105 y) (Z.map_105 y')
  rw [n1, power_growth_estimate_of_le_pow] at d
  have hw' := mul_le_mul_of_nonneg_left hw (matrix_norm_nonneg y)
  have key : (t₀ : ℝ) * isi_100 y ^ 2 ≤ t₀ * matrix_family_bilinear_form (Z.map_105 y) (Z.map_105 y') + isi_100 y * w + 2 * isi_100 y := by linarith
  set X := 2 * isi_100 y * (w + 2) / t₀ with hX
  have e : X * t₀ = 2 * isi_100 y * (w + 2) := by rw [hX]; field_simp
  have mul_106 : 0 ≤ matrix_family_bilinear_form (Z.map_105 y) (Z.map_105 y') - isi_100 y ^ 2 + X / 2 := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc exc_101
    nlinarith
  linarith

theorem sector_1 {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏) {y z : Mri_100 𝔏} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hz : z.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (n : v.T.toCommensurableSublatticeFamily.X) (hn : v.compact_chart_density_gluing n = 0) {t : ℝ≥0} (ht : 0 < t) :
    v.b y n + v.b z n - dist n ProjectiveKobayashiChain.o ^ 2 / (2 * t) -
        (com_125.local_derivation_defect v ((2 * t) • y) ((2 * t) • z) + com_125.local_derivation_defect v ((2 * t) • z) ((2 * t) • y)) / (4 * t) -
        isi_100 (y ⊞₂ z) *
          √((com_125.local_derivation_defect v ((2 * t) • y) ((2 * t) • z) + com_125.local_derivation_defect v ((2 * t) • z) ((2 * t) • y)) / 2) ≤
      v.b (y ⊞₂ z) n := by
  set s := y ⊞₂ z with h_arg_4937
  set Y := (2 * t) • y with hY
  set PositiveWeightFrame := (2 * t) • z with int_109
  set Δ := com_125.local_derivation_defect v Y PositiveWeightFrame + com_125.local_derivation_defect v PositiveWeightFrame Y with hΔ
  have exc_101 : (0 : ℝ) < t := ht
  have h_le_4947 : Y.mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [hY, Mri_100.residue_weight_eq_succ, hy, mul_zero]
  have h_exists_100 : PositiveWeightFrame.mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [int_109, Mri_100.residue_weight_eq_succ, hz, mul_zero]
  have eval2_smul_of_is_homogeneous : s.mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [h_arg_4937, Mri_100.filtration_sum_projection, hy, hz, add_zero]
  have h_measurable_43 : (t • s).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, eval2_smul_of_is_homogeneous, mul_zero]
  have h_loc_2946 : ((1 : ℝ) / 2) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hG : exists_iterate_stable_prime_subset Y PositiveWeightFrame (1 / 2) = t • s := by
    rw [geodesic_eq_weighted_pair _ _ h_loc_2946]
    have h1 : (1 - 1 / 2 : ℝ).toNNReal = 1 / 2 := by ext; norm_num [Real.coe_toNNReal']
    have h2 : (1 / 2 : ℝ).toNNReal = 1 / 2 := by ext; norm_num [Real.coe_toNNReal']
    have h3 : (1 / 2 : ℝ≥0) * (2 * t) = t := by rw [← mul_assoc]; norm_num
    rw [h1, h2, hY, int_109, smul_smul, smul_smul, h3, h_arg_4937, smul_metric_cone_box]
  have scale_eq := (v.pairing_le_and_dist_sq_le Y Y).2 n hn
  have h_mem_481 := (v.pairing_le_and_dist_sq_le PositiveWeightFrame PositiveWeightFrame).2 n hn
  rw [com_125.normalize_eq_self_of_zero h_le_4947] at scale_eq
  rw [com_125.normalize_eq_self_of_zero h_exists_100] at h_mem_481
  have index_scale : v.b Y n = 2 * t * v.b y n := by
    have h := v.bound_smul (2 * t) 0 y n
    rw [Mri_100.scalar_action_zero] at h
    rw [hY, h]
    push_cast
    ring
  have h_loc_13401 : v.b PositiveWeightFrame n = 2 * t * v.b z n := by
    have h := v.bound_smul (2 * t) 0 z n
    rw [Mri_100.scalar_action_zero] at h
    rw [int_109, h]
    push_cast
    ring
  have log_growth_bound_1 : isi_100 Y = 2 * t * isi_100 y := by rw [hY, gauss_valuation_smul]; push_cast; ring
  have h_le_8611 : isi_100 PositiveWeightFrame = 2 * t * isi_100 z := by rw [int_109, gauss_valuation_smul]; push_cast; ring
  rw [index_scale, log_growth_bound_1] at scale_eq
  rw [h_loc_13401, h_le_8611] at h_mem_481
  have h_loc_7710 : dist Y PositiveWeightFrame = 2 * t * dist y z := by rw [hY, int_109, MetricCone.dist_smul_smul]; push_cast; ring
  have h_le_267 := com_125.completion_limit_of_lie_relations v h_le_4947 h_exists_100
  rw [h_loc_7710] at h_le_267
  have uniform_point_valuation_bound := dist_sq_geodesic_le (v.exists_fixed_tripotent_of_idempotent Y) (v.exists_fixed_tripotent_of_idempotent PositiveWeightFrame) n h_loc_2946
  have h_loc_2516 : dist (v.exists_fixed_tripotent_of_idempotent (t • s)) (v.exists_fixed_tripotent_of_idempotent Y) ≤ dist (t • s) Y := by
    have h := (v.filtration_projection_properties (t • s) Y).1
    rwa [com_125.normalize_eq_self_of_zero h_measurable_43, com_125.normalize_eq_self_of_zero h_le_4947] at h
  have h_lt_599 : dist (v.exists_fixed_tripotent_of_idempotent (t • s)) (v.exists_fixed_tripotent_of_idempotent PositiveWeightFrame) ≤ dist (t • s) PositiveWeightFrame := by
    have h := (v.filtration_projection_properties (t • s) PositiveWeightFrame).1
    rwa [com_125.normalize_eq_self_of_zero h_measurable_43, com_125.normalize_eq_self_of_zero h_exists_100] at h
  have c1 : dist Y (t • s) ^ 2 ≤ (1 / 2) ^ 2 * dist Y PositiveWeightFrame ^ 2 := by
    have h := dist_sq_geodesic_le Y PositiveWeightFrame Y h_loc_2946
    rw [dist_self, hG] at h
    nlinarith [h]
  have c2 : dist PositiveWeightFrame (t • s) ^ 2 ≤ (1 / 2) ^ 2 * dist Y PositiveWeightFrame ^ 2 := by
    have h := dist_sq_geodesic_le Y PositiveWeightFrame PositiveWeightFrame h_loc_2946
    rw [dist_self, hG, dist_comm PositiveWeightFrame Y] at h
    nlinarith [h]
  have card_self_prod_le : dist (v.exists_fixed_tripotent_of_idempotent (t • s)) (v.exists_fixed_tripotent_of_idempotent Y) ^ 2 ≤ (1 / 2) ^ 2 * dist Y PositiveWeightFrame ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg h_loc_2516 2
    rw [dist_comm (t • s) Y] at h
    linarith
  have norm_sub_sq_le : dist (v.exists_fixed_tripotent_of_idempotent (t • s)) (v.exists_fixed_tripotent_of_idempotent PositiveWeightFrame) ^ 2 ≤ (1 / 2) ^ 2 * dist Y PositiveWeightFrame ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg h_lt_599 2
    rw [dist_comm (t • s) PositiveWeightFrame] at h
    linarith
  rw [h_loc_7710] at card_self_prod_le norm_sub_sq_le
  have h_le_8253 := dist_sq_geodesic_le (v.exists_fixed_tripotent_of_idempotent Y) (v.exists_fixed_tripotent_of_idempotent PositiveWeightFrame) (v.exists_fixed_tripotent_of_idempotent (t • s)) h_loc_2946
  have lie_derivation_defects : 0 ≤ Δ := add_nonneg (com_125.local_derivation_defect_nonneg v h_le_4947 h_exists_100) (com_125.local_derivation_defect_nonneg v h_exists_100 h_le_4947)
  have hA : dist (v.exists_fixed_tripotent_of_idempotent (t • s)) (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent Y) (v.exists_fixed_tripotent_of_idempotent PositiveWeightFrame) (1 / 2)) ^ 2 ≤ Δ / 2 := by
    rw [hΔ]
    linarith [h_le_8253, h_le_267, card_self_prod_le, norm_sub_sq_le]
  have hd : dist (v.exists_fixed_tripotent_of_idempotent (t • s)) (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent Y) (v.exists_fixed_tripotent_of_idempotent PositiveWeightFrame) (1 / 2)) ≤ √(Δ / 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hA)
  have hbs := (v.pairing_le_and_dist_sq_le s (t • s)).1
  rw [com_125.normalize_eq_self_of_zero eval2_smul_of_is_homogeneous, com_125.normalize_eq_self_of_zero h_measurable_43, matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq] at hbs
  have h_loc_2787 := (v.filtration_projection_properties (t • s) (t • s)).2.1
  have hlip := (abs_le.mp (com_125.pairing_lipschitz_on_zero_fiber v eval2_smul_of_is_homogeneous hn h_loc_2787)).1
  have h_loc_16003 := dist_triangle n (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent Y) (v.exists_fixed_tripotent_of_idempotent PositiveWeightFrame) (1 / 2)) (v.exists_fixed_tripotent_of_idempotent (t • s))
  have hdc := dist_comm (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent Y) (v.exists_fixed_tripotent_of_idempotent PositiveWeightFrame) (1 / 2)) (v.exists_fixed_tripotent_of_idempotent (t • s))
  have hs0 := matrix_norm_nonneg s
  have h_ne_zero_496 : dist n (v.exists_fixed_tripotent_of_idempotent (t • s)) ≤ dist n (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent Y) (v.exists_fixed_tripotent_of_idempotent PositiveWeightFrame) (1 / 2)) + √(Δ / 2) := by linarith
  have hmul := mul_le_mul_of_nonneg_left h_ne_zero_496 hs0
  have zero_free_polydisc_iff_ring_bifiltration : isi_100 s ^ 2 = 2 * isi_100 y ^ 2 + 2 * isi_100 z ^ 2 - dist y z ^ 2 := by
    have h1 := norm_add_sq_1 y z
    have h2 := dist_sq_eq_symm_integral y z
    rw [h_arg_4937]
    linarith
  set A := dist n (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent Y) (v.exists_fixed_tripotent_of_idempotent PositiveWeightFrame) (1 / 2)) with h_arg_14139
  have A2 : A ^ 2 ≤ dist n ProjectiveKobayashiChain.o ^ 2 + t ^ 2 * isi_100 s ^ 2 - 2 * t * (v.b y n + v.b z n) + Δ / 2 := by
    have exists_local_orthogonal_decomposition : (t : ℝ) ^ 2 * isi_100 s ^ 2 = 2 * t ^ 2 * isi_100 y ^ 2 + 2 * t ^ 2 * isi_100 z ^ 2 - t ^ 2 * dist y z ^ 2 := by
      rw [zero_free_polydisc_iff_ring_bifiltration]; ring
    rw [hΔ]
    linarith [uniform_point_valuation_bound, scale_eq, h_mem_481, h_le_267, exists_local_orthogonal_decomposition]
  have am : 2 * t * (isi_100 s * A) ≤ t ^ 2 * isi_100 s ^ 2 + A ^ 2 := by
    linarith [sq_nonneg (t * isi_100 s - A)]
  set exists_minor_with_bounded_coordinates_1 := dist n ProjectiveKobayashiChain.o ^ 2 / (2 * (t : ℝ)) with hX1
  set log_product_ratio_le_matrix_bound := Δ / (4 * (t : ℝ)) with hX2
  have e1 : exists_minor_with_bounded_coordinates_1 * (2 * t) = dist n ProjectiveKobayashiChain.o ^ 2 := by rw [hX1]; field_simp
  have e2 : log_product_ratio_le_matrix_bound * (4 * t) = Δ := by rw [hX2]; field_simp
  have hsA : isi_100 s * A ≤ t * isi_100 s ^ 2 + exists_minor_with_bounded_coordinates_1 - (v.b y n + v.b z n) + log_product_ratio_le_matrix_bound := by
    by_contra hc
    push_neg at hc
    have h := mul_lt_mul_of_pos_left hc exc_101
    linarith
  linarith

theorem local_derivation_defect_le_1 {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏) {u z : Mri_100 𝔏} (hu : u.mul_volume_ball_le_lintegral_of_circle_average = 0) (hz : z.mul_volume_ball_le_lintegral_of_circle_average = 0)
    {r : ℝ≥0} (hr : 0 < r) {e : ℝ} (he : com_125.local_derivation_defect v u (r • z) ≤ e) :
    com_125.local_derivation_defect v z u ≤ e * (1 / r + isi_100 z / isi_100 u) + r * isi_100 z ^ 2 / 2 := by
  have h_ne_zero_640 : (r • z).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hz, mul_zero]
  have hr0 : (0 : ℝ) < r := hr
  have e0 : 0 ≤ e := (com_125.local_derivation_defect_nonneg v hu h_ne_zero_640).trans he
  have hvu := (v.filtration_projection_properties u u).2.1
  have h_loc_12225 := (v.filtration_projection_properties (r • z) (r • z)).2.1
  have hB := (v.pairing_le_and_dist_sq_le (r • z) (r • z)).2 (v.exists_fixed_tripotent_of_idempotent u) hvu
  rw [v.dist_basepoint_eq_filtration_value, com_125.normalize_eq_self_of_zero hu, com_125.normalize_eq_self_of_zero h_ne_zero_640, gauss_valuation_smul] at hB
  have hbs : v.b (r • z) (v.exists_fixed_tripotent_of_idempotent u) = r * v.b z (v.exists_fixed_tripotent_of_idempotent u) := by
    have h := v.bound_smul r 0 z (v.exists_fixed_tripotent_of_idempotent u)
    rwa [Mri_100.scalar_action_zero] at h
  rw [hbs] at hB
  have hL := com_125.pairing_lipschitz_on_zero_fiber v hu h_loc_12225 hvu
  have hL' := (abs_le.mp hL).1
  rw [com_125.pairing_eq_norm_sq v hu] at hL'
  rw [dist_comm (v.exists_fixed_tripotent_of_idempotent (r • z)) (v.exists_fixed_tripotent_of_idempotent u)] at hL'
  unfold com_125.local_derivation_defect at he ⊢
  rw [matrix_family_bilinear_form_smul_right] at he
  rw [matrix_family_pairing_comm z u]
  have key : 2 * r * (v.b z (v.exists_fixed_tripotent_of_idempotent u) - matrix_family_bilinear_form u z) ≤ 2 * e + r ^ 2 * isi_100 z ^ 2 := by
    linarith [sq_nonneg (isi_100 u - dist (v.exists_fixed_tripotent_of_idempotent u) (v.exists_fixed_tripotent_of_idempotent (r • z)))]
  have t1 : v.b z (v.exists_fixed_tripotent_of_idempotent u) - matrix_family_bilinear_form u z ≤ e / r + r * isi_100 z ^ 2 / 2 := by
    have q : e / r * r = e := by field_simp
    nlinarith
  have t2 : 0 ≤ e * (isi_100 z / isi_100 u) := mul_nonneg e0 (div_nonneg (matrix_norm_nonneg z) (matrix_norm_nonneg u))
  have matrix_submodule_bound_combined : e * (1 / r + isi_100 z / isi_100 u) = e / r + e * (isi_100 z / isi_100 u) := by ring
  linarith

theorem cone_pairing_eq {K : Type} [Field K] {N : Fin_101.{0} K} {ξ α k ζ : N.F} {t' : ℝ≥0} (ht' : 0 < t') {δ : ℝ}
    (hd : dist ξ α ≤ isi_100 k) (hk : isi_100 k ^ 2 - δ ≤ matrix_family_bilinear_form ξ k) (hα : matrix_family_bilinear_form α (ζ ⊞₂ t' • k) ≤ t' * δ) :
    matrix_family_bilinear_form ξ ζ ≤ matrix_family_bilinear_form k ζ + isi_100 ζ ^ 2 / (2 * t') + 2 * t' * δ := by
  have ht : (0 : ℝ) < t' := ht'
  have h1 : matrix_family_bilinear_form ξ ζ + t' * matrix_family_bilinear_form ξ k ≤ matrix_family_bilinear_form ξ (ζ ⊞₂ t' • k) := by
    have h := pairing_box_add_of_opposite ξ ζ (t' • k)
    rwa [matrix_family_bilinear_form_smul_right] at h
  have h2 : matrix_family_bilinear_form ξ (ζ ⊞₂ t' • k) - matrix_family_bilinear_form α (ζ ⊞₂ t' • k) ≤ isi_100 (ζ ⊞₂ t' • k) * dist ξ α := by
    have h := pairing_sub_le_dist_mul_norm (ζ ⊞₂ t' • k) ξ α
    rwa [matrix_family_pairing_comm (ζ ⊞₂ t' • k) ξ, matrix_family_pairing_comm (ζ ⊞₂ t' • k) α] at h
  have h3 : isi_100 (ζ ⊞₂ t' • k) ^ 2 = isi_100 ζ ^ 2 + (t' : ℝ) ^ 2 * isi_100 k ^ 2 + 2 * t' * matrix_family_bilinear_form k ζ := by
    rw [norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm ζ k]
    ring
  have h4 : isi_100 (ζ ⊞₂ t' • k) * dist ξ α ≤ isi_100 (ζ ⊞₂ t' • k) * isi_100 k :=
    mul_le_mul_of_nonneg_left hd (matrix_norm_nonneg _)
  have h5 : 2 * t' * (isi_100 (ζ ⊞₂ t' • k) * isi_100 k) ≤ isi_100 (ζ ⊞₂ t' • k) ^ 2 + (t' : ℝ) ^ 2 * isi_100 k ^ 2 := by
    nlinarith [sq_nonneg (isi_100 (ζ ⊞₂ t' • k) - t' * isi_100 k)]
  have abv_100 : (t' : ℝ) * (isi_100 k ^ 2 - δ) ≤ t' * matrix_family_bilinear_form ξ k := mul_le_mul_of_nonneg_left hk ht.le
  have hA : matrix_family_bilinear_form ξ ζ ≤ 2 * t' * δ + isi_100 (ζ ⊞₂ t' • k) * isi_100 k - t' * isi_100 k ^ 2 := by linarith
  have hB := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * t')
  have hC : 2 * t' * matrix_family_bilinear_form ξ ζ ≤ 2 * t' * (matrix_family_bilinear_form k ζ + 2 * t' * δ) + isi_100 ζ ^ 2 := by nlinarith
  have e : isi_100 ζ ^ 2 / (2 * (t' : ℝ)) * (2 * t') = isi_100 ζ ^ 2 := by field_simp
  nlinarith

end ExtendedRiemannHypothesis_1.EquivariantResidueModel
