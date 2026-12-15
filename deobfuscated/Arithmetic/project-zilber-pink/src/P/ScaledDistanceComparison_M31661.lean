module

public import P.LocalDefectBound_M63302

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone Had_100

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏)

theorem dist_scaled_sum_sq_le (y u : Mri_100 𝔏) (t : ℝ≥0) :
    dist (t • (y ⊞₂ u)) ((2 * t) • y) ^ 2 ≤ (t : ℝ) ^ 2 * dist y u ^ 2 := by
  have h1 := MetricCone.dist_sq_eq_symm_integral (t • (y ⊞₂ u)) ((2 * t) • y)
  rw [MetricCone.gauss_valuation_smul, MetricCone.gauss_valuation_smul, MetricCone.bilinear_form_smul_invariant, mul_pow, mul_pow, MetricCone.norm_add_sq_1] at h1
  have h2 := MetricCone.pairing_box_add_of_opposite y y u
  rw [MetricCone.pairing_self_eq_norm_sq] at h2
  have h3 : matrix_family_bilinear_form (y ⊞₂ u) y = matrix_family_bilinear_form y (y ⊞₂ u) := MetricCone.matrix_family_pairing_comm _ _
  have h4 := MetricCone.dist_sq_eq_symm_integral y u
  have ht : (0 : ℝ) ≤ t := t.2
  push_cast at h1
  rw [h1, h4, h3]
  nlinarith [mul_nonneg (mul_nonneg ht ht) (sub_nonneg.mpr h2)]

theorem dist_smul_add_sq_le (y u : Mri_100 𝔏) (t : ℝ≥0) :
    dist (t • (y ⊞₂ u)) ((2 * t) • u) ^ 2 ≤ (t : ℝ) ^ 2 * dist y u ^ 2 := by
  have h := dist_scaled_sum_sq_le u y t
  rwa [MetricCone.binary_sum_comm u y, dist_comm u y] at h

theorem nonpos_of_quadratic_bounds {X P Q T D : ℝ} (h : X ≤ (1 - 1 / 2) * P + 1 / 2 * Q - 1 / 2 * (1 - 1 / 2) * (2 * T * D) ^ 2)
    (hP : P ≤ T ^ 2 * D ^ 2) (hQ : Q ≤ T ^ 2 * D ^ 2) : X ≤ 0 := by
  nlinarith

theorem paired_quadratic_estimate {M A₁ A₂ N T a b c D w b₁ b₂ : ℝ}
    (hnp : M ≤ (1 - 1 / 2) * A₁ + 1 / 2 * A₂ - 1 / 2 * (1 - 1 / 2) * (2 * T * D) ^ 2)
    (h₁ : A₁ ≤ N + (2 * T * a) ^ 2 - 2 * (2 * T * b₁)) (h₂ : A₂ ≤ N + (2 * T * b) ^ 2 - 2 * (2 * T * b₂))
    (hD : D ^ 2 = a ^ 2 + b ^ 2 - 2 * c) (hW : w ^ 2 = a ^ 2 + b ^ 2 + 2 * c) :
    M ≤ N + T ^ 2 * w ^ 2 - 2 * T * (b₁ + b₂) := by
  nlinarith

theorem twice_mul_excess_le_sq {r d N t B S : ℝ} (hr : 0 < r) (h1 : (t * r ^ 2 - B) ^ 2 ≤ (r * d) ^ 2)
    (constraint_indicator_product : d ^ 2 ≤ N ^ 2 + t ^ 2 * r ^ 2 - 2 * t * S) : 2 * t * (S - B) ≤ N ^ 2 := by
  have h_loc_18282 := mul_le_mul_of_nonneg_left constraint_indicator_product (sq_nonneg r)
  have h2 : r ^ 2 * (2 * t * (S - B)) ≤ r ^ 2 * N ^ 2 := by nlinarith [sq_nonneg B]
  exact le_of_mul_le_mul_left h2 (by positivity)

theorem chart_density_zero_estimate {y u : Mri_100 𝔏} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hu : u.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hiso : ∀ t : ℝ≥0, dist (v.exists_fixed_tripotent_of_idempotent (t • y)) (v.exists_fixed_tripotent_of_idempotent (t • u)) = t * dist y u) {n : v.T.toCommensurableSublatticeFamily.X}
    (hn : v.compact_chart_density_gluing n = 0) (t : ℝ≥0) (ht : 0 < t)
    (hA : isi_100 (y ⊞₂ u) * dist n ProjectiveKobayashiChain.o ≤ t * isi_100 (y ⊞₂ u) ^ 2) :
    2 * t * (v.b y n + v.b u n - v.b (y ⊞₂ u) n) ≤ dist n ProjectiveKobayashiChain.o ^ 2 := by
  set w := y ⊞₂ u with h_arg_5646
  have hw : w.mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [h_arg_5646, Mri_100.filtration_sum_projection, hy, hu, add_zero]
  have hm : (t • w).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hw, mul_zero]
  have ha : ((2 * t) • y).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hy, mul_zero]
  have ha' : ((2 * t) • u).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hu, mul_zero]
  have trace_bound_of_entry_bounds : (0 : ℝ) < t := ht
  set padic_field_derivation := dist y u
  set a := v.exists_fixed_tripotent_of_idempotent ((2 * t) • y)
  set a' := v.exists_fixed_tripotent_of_idempotent ((2 * t) • u)
  set m := v.exists_fixed_tripotent_of_idempotent (t • w)
  have parabolic_automorphism_of_scale : dist m a ^ 2 ≤ (t : ℝ) ^ 2 * padic_field_derivation ^ 2 := by
    have h := (v.filtration_projection_properties (t • w) ((2 * t) • y)).1
    rw [normalize_eq_self_of_zero hm, normalize_eq_self_of_zero ha] at h
    exact (pow_le_pow_left₀ dist_nonneg h 2).trans (dist_scaled_sum_sq_le y u t)
  have h_le_2030 : dist m a' ^ 2 ≤ (t : ℝ) ^ 2 * padic_field_derivation ^ 2 := by
    have h := (v.filtration_projection_properties (t • w) ((2 * t) • u)).1
    rw [normalize_eq_self_of_zero hm, normalize_eq_self_of_zero ha'] at h
    exact (pow_le_pow_left₀ dist_nonneg h 2).trans (dist_smul_add_sq_le y u t)
  have idempotent_1 : dist a a' = 2 * t * padic_field_derivation := by
    have h := hiso (2 * t)
    push_cast at h
    exact h
  have h_loc_2946 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set p := exists_iterate_stable_prime_subset a a' (1 / 2)
  have hmp : dist m p = 0 := by
    have h := dist_sq_geodesic_le a a' m h_loc_2946
    rw [idempotent_1] at h
    have h0 : dist m p ^ 2 ≤ 0 := nonpos_of_quadratic_bounds h parabolic_automorphism_of_scale h_le_2030
    have hsq : dist m p ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  have h_loc_12595 : m = p := dist_eq_zero.mp hmp
  have hnp := dist_sq_geodesic_le a a' n h_loc_2946
  rw [show exists_iterate_stable_prime_subset a a' (1 / 2) = m from h_loc_12595.symm, idempotent_1] at hnp
  have hba := (v.pairing_le_and_dist_sq_le ((2 * t) • y) ((2 * t) • y)).2 n hn
  have h_loc_11864 := (v.pairing_le_and_dist_sq_le ((2 * t) • u) ((2 * t) • u)).2 n hn
  have hby : v.b ((2 * t) • y) n = (2 * t : ℝ≥0) * v.b y n := by
    have := v.bound_smul (2 * t) 0 y n
    rwa [Mri_100.scalar_action_zero] at this
  have hbu : v.b ((2 * t) • u) n = (2 * t : ℝ≥0) * v.b u n := by
    have := v.bound_smul (2 * t) 0 u n
    rwa [Mri_100.scalar_action_zero] at this
  rw [normalize_eq_self_of_zero ha, MetricCone.gauss_valuation_smul, hby] at hba
  rw [normalize_eq_self_of_zero ha', MetricCone.gauss_valuation_smul, hbu] at h_loc_11864
  push_cast at hba h_loc_11864
  have hD0 := MetricCone.dist_sq_eq_symm_integral y u
  have hW := MetricCone.norm_add_sq_1 y u
  rw [← h_arg_5646] at hW
  have constraint_indicator_product : dist n m ^ 2 ≤ dist n ProjectiveKobayashiChain.o ^ 2 + (t : ℝ) ^ 2 * isi_100 w ^ 2 -
      2 * t * (v.b y n + v.b u n) := paired_quadratic_estimate hnp hba h_loc_11864 hD0 hW
  have hvm : v.compact_chart_density_gluing m = 0 := (v.filtration_projection_properties (t • w) (t • w)).2.1
  have h_loc_21049 := pairing_lipschitz_on_zero_fiber v hw hn hvm
  have weierstrass_reduction_to_dedekind_condition := (v.pairing_le_and_dist_sq_le w (t • w)).1
  rw [normalize_eq_self_of_zero hw, normalize_eq_self_of_zero hm, MetricCone.matrix_family_bilinear_form_smul_right, MetricCone.pairing_self_eq_norm_sq] at weierstrass_reduction_to_dedekind_condition
  have joint_observable_filtration : (t : ℝ) * isi_100 w ^ 2 - v.b w n ≤ isi_100 w * dist n m := by
    have := (abs_le.mp h_loc_21049).1
    linarith
  have binary_cubic_value_1 := v.abs_coordinate_le_mul_dist w n
  rw [normalize_eq_self_of_zero hw] at binary_cubic_value_1
  have hr0 := MetricCone.matrix_norm_nonneg w
  have has_matrix_derivative_at_ratio : 0 ≤ dist n m := dist_nonneg
  rcases hr0.lt_or_eq with hr | hr
  · have h_ne_zero_861 : 0 ≤ (t : ℝ) * isi_100 w ^ 2 - v.b w n := by
      have := (abs_le.mp binary_cubic_value_1).2
      linarith
    have h1 : ((t : ℝ) * isi_100 w ^ 2 - v.b w n) ^ 2 ≤ (isi_100 w * dist n m) ^ 2 := pow_le_pow_left₀ h_ne_zero_861 joint_observable_filtration 2
    exact twice_mul_excess_le_sq hr h1 constraint_indicator_product
  · have hB : v.b w n = 0 := by
      rw [← hr, zero_mul] at binary_cubic_value_1
      exact abs_nonpos_iff.mp binary_cubic_value_1
    rw [← hr] at constraint_indicator_product
    rw [hB]
    nlinarith [sq_nonneg (dist n m)]

theorem pair_weight_le_of_density_zero {y u : Mri_100 𝔏} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hu : u.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hiso : ∀ t : ℝ≥0, dist (v.exists_fixed_tripotent_of_idempotent (t • y)) (v.exists_fixed_tripotent_of_idempotent (t • u)) = t * dist y u) {n : v.T.toCommensurableSublatticeFamily.X}
    (hn : v.compact_chart_density_gluing n = 0) : v.b y n + v.b u n ≤ v.b (y ⊞₂ u) n := by
  by_contra hlt
  push_neg at hlt
  set δ := v.b y n + v.b u n - v.b (y ⊞₂ u) n with hδ
  have prime_bound_le : 0 < δ := by rw [hδ]; linarith
  set N := dist n ProjectiveKobayashiChain.o
  set r := isi_100 (y ⊞₂ u)
  have lie_103 : 0 ≤ N := dist_nonneg
  have hr0 : 0 ≤ r := MetricCone.matrix_norm_nonneg _
  set T : ℝ := N / r + N ^ 2 / δ + 1
  have pol_110 : 1 ≤ T := by
    have : 0 ≤ N / r := div_nonneg lie_103 hr0
    have : 0 ≤ N ^ 2 / δ := div_nonneg (sq_nonneg N) prime_bound_le.le
    linarith
  have adj_101 : (0 : ℝ) ≤ T := by linarith
  have hA : r * N ≤ T * r ^ 2 := by
    rcases hr0.lt_or_eq with hr | hr
    · have h1 : N / r * r ^ 2 = r * N := by field_simp
      have h2 : 0 ≤ (N ^ 2 / δ + 1) * r ^ 2 := by
        have : 0 ≤ N ^ 2 / δ := div_nonneg (sq_nonneg N) prime_bound_le.le
        positivity
      nlinarith
    · rw [← hr]; simp
  have exists_square_parameter_configuration := chart_density_zero_estimate v hy hu hiso hn ⟨T, adj_101⟩ (by show (0 : ℝ) < T; linarith) hA
  change 2 * T * δ ≤ N ^ 2 at exists_square_parameter_configuration
  have h_loc_16901 : N ^ 2 / δ * δ = N ^ 2 := by field_simp
  have : 2 * T * δ ≥ 2 * (N ^ 2 / δ + 1) * δ := by
    have : N / r * δ ≥ 0 := mul_nonneg (div_nonneg lie_103 hr0) prime_bound_le.le
    nlinarith
  nlinarith [sq_nonneg N]

theorem derivation_defect_eq_zero {x u u' : Mri_100 𝔏} (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (hu : u.mul_volume_ball_le_lintegral_of_circle_average = 0) (hu' : u'.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : dist (v.exists_fixed_tripotent_of_idempotent u) (v.exists_fixed_tripotent_of_idempotent u') = dist u u') (hip : matrix_family_bilinear_form x u + matrix_family_bilinear_form x u' = 0) :
    local_derivation_defect v u x = 0 ∧ dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent u) = dist x u := by
  have e1 := MetricCone.pairing_box_add_of_opposite u u u'
  have e2 := MetricCone.pairing_box_add_of_opposite u' u u'
  have spe_100 := MetricCone.norm_add_sq_1 u u'
  rw [hsum, MetricCone.bilinear_form_zero_right] at e1 e2
  rw [hsum, MetricCone.prime_local_map_zero] at spe_100
  rw [MetricCone.pairing_self_eq_norm_sq] at e1
  rw [MetricCone.pairing_self_eq_norm_sq, MetricCone.matrix_family_pairing_comm u' u] at e2
  have r1 : isi_100 u ^ 2 = - matrix_family_bilinear_form u u' := by nlinarith
  have r2 : isi_100 u' ^ 2 = - matrix_family_bilinear_form u u' := by nlinarith
  have hD := MetricCone.dist_sq_eq_symm_integral u u'
  have h_loc_2946 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set p := exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent u) (v.exists_fixed_tripotent_of_idempotent u') (1 / 2)
  have pri_108 : dist ProjectiveKobayashiChain.o p = 0 := by
    have h := dist_sq_geodesic_le (v.exists_fixed_tripotent_of_idempotent u) (v.exists_fixed_tripotent_of_idempotent u') ProjectiveKobayashiChain.o h_loc_2946
    rw [dist_comm ProjectiveKobayashiChain.o (v.exists_fixed_tripotent_of_idempotent u), dist_comm ProjectiveKobayashiChain.o (v.exists_fixed_tripotent_of_idempotent u'), v.dist_basepoint_eq_filtration_value, v.dist_basepoint_eq_filtration_value,
      normalize_eq_self_of_zero hu, normalize_eq_self_of_zero hu', hiso] at h
    have h0 : dist ProjectiveKobayashiChain.o p ^ 2 ≤ 0 := by nlinarith
    have hsq : dist ProjectiveKobayashiChain.o p ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  have hpo : p = ProjectiveKobayashiChain.o := (dist_eq_zero.mp pri_108).symm
  have uniform_point_valuation_bound := dist_sq_geodesic_le (v.exists_fixed_tripotent_of_idempotent u) (v.exists_fixed_tripotent_of_idempotent u') (v.exists_fixed_tripotent_of_idempotent x) h_loc_2946
  rw [show exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent u) (v.exists_fixed_tripotent_of_idempotent u') (1 / 2) = ProjectiveKobayashiChain.o from hpo, v.dist_basepoint_eq_filtration_value, normalize_eq_self_of_zero hx, hiso] at uniform_point_valuation_bound
  have hs' : dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent u') ^ 2 ≤ dist x u' ^ 2 := by
    have h := (v.filtration_projection_properties x u').1
    rw [normalize_eq_self_of_zero hx, normalize_eq_self_of_zero hu'] at h
    exact pow_le_pow_left₀ dist_nonneg h 2
  have hs : dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent u) ≤ dist x u := by
    have h := (v.filtration_projection_properties x u).1
    rwa [normalize_eq_self_of_zero hx, normalize_eq_self_of_zero hu] at h
  have hxu := MetricCone.dist_sq_eq_symm_integral x u
  have h_loc_9196 := MetricCone.dist_sq_eq_symm_integral x u'
  have hei_109 : dist x u ^ 2 ≤ dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent u) ^ 2 := by nlinarith
  have heq : dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent u) = dist x u := by
    have h0 : 0 ≤ dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent u) := dist_nonneg
    have h1 : 0 ≤ dist x u := dist_nonneg
    nlinarith [sq_nonneg (dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent u) - dist x u)]
  refine ⟨?_, heq⟩
  have hb := (v.pairing_le_and_dist_sq_le u u).2 (v.exists_fixed_tripotent_of_idempotent x) (v.filtration_projection_properties x x).2.1
  rw [v.dist_basepoint_eq_filtration_value, normalize_eq_self_of_zero hx, normalize_eq_self_of_zero hu, heq] at hb
  have hnn := local_derivation_defect_nonneg v hu hx
  have hc := MetricCone.matrix_family_pairing_comm x u
  unfold local_derivation_defect at hnn ⊢
  apply le_antisymm _ hnn
  nlinarith

theorem bilinear_midpoint_comparison {x u u' : Mri_100 𝔏} (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (hu : u.mul_volume_ball_le_lintegral_of_circle_average = 0) (hu' : u'.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.exists_fixed_tripotent_of_idempotent (t • u)) (v.exists_fixed_tripotent_of_idempotent (t • u')) = t * dist u u')
    (hip : matrix_family_bilinear_form x u + matrix_family_bilinear_form x u' = 0) :
    local_derivation_defect v u x = 0 ∧ dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent u) = dist x u := by
  have h1 := hiso 1
  simp only [one_smul, NNReal.coe_one, one_mul] at h1
  exact derivation_defect_eq_zero v hx hu hu' hsum h1 hip

theorem bilinear_distance_estimate_1 {x u u' : Mri_100 𝔏} (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (hu : u.mul_volume_ball_le_lintegral_of_circle_average = 0) (hu' : u'.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.exists_fixed_tripotent_of_idempotent (t • u)) (v.exists_fixed_tripotent_of_idempotent (t • u')) = t * dist u u')
    (hip : matrix_family_bilinear_form x u + matrix_family_bilinear_form x u' = 0) {n : v.T.toCommensurableSublatticeFamily.X} (hn : v.compact_chart_density_gluing n = 0) :
    v.b x n + v.b u n ≤ v.b (x ⊞₂ u) n := by
  refine pair_weight_le_of_density_zero v hx hu (fun t => ?_) hn
  have htx : (t • x).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hx, mul_zero]
  have htu : (t • u).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hu, mul_zero]
  have h_loc_18595 : (t • u').mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hu', mul_zero]
  have hs : t • u ⊞₂ t • u' = 0 := by rw [← MetricCone.smul_metric_cone_box, hsum, MetricCone.smul_zero_1]
  have hi : dist (v.exists_fixed_tripotent_of_idempotent (t • u)) (v.exists_fixed_tripotent_of_idempotent (t • u')) = dist (t • u) (t • u') := by
    rw [hiso t, MetricCone.dist_smul_smul]
  have hp : matrix_family_bilinear_form (t • x) (t • u) + matrix_family_bilinear_form (t • x) (t • u') = 0 := by
    rw [MetricCone.bilinear_form_smul_invariant, MetricCone.bilinear_form_smul_invariant, ← mul_add, hip, mul_zero]
  rw [(derivation_defect_eq_zero v htx htu h_loc_18595 hs hi hp).2, MetricCone.dist_smul_smul]

theorem scaled_distance_comparison {x u u' y : Mri_100 𝔏} (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (hu : u.mul_volume_ball_le_lintegral_of_circle_average = 0) (hu' : u'.mul_volume_ball_le_lintegral_of_circle_average = 0) (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.exists_fixed_tripotent_of_idempotent (t • u)) (v.exists_fixed_tripotent_of_idempotent (t • u')) = t * dist u u')
    (hip : matrix_family_bilinear_form x u + matrix_family_bilinear_form x u' = 0) :
    v.b y (v.exists_fixed_tripotent_of_idempotent x) + matrix_family_bilinear_form y u ≤ v.b y (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ u)) := by
  have h0 := (bilinear_midpoint_comparison v hx hu hu' hsum hiso hip).1
  have h := local_defect_bound v hy hx hu
  rw [h0, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h
  exact h

end com_125
