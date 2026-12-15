module

public import P.NormalizeEqSelfOfZero_M27767

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
open Filter Topology
namespace com_125
open Ari_102 MetricCone Had_100

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏)

theorem defect_zero_dist_sq_bound {x u : Mri_100 𝔏} (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (hu : u.mul_volume_ball_le_lintegral_of_circle_average = 0) (hu0 : u ≠ 0)
    (h : local_derivation_defect v u x = 0) {T : ℝ≥0} (adj_101 : 0 < T) (hT : isi_100 x ≤ T * isi_100 u) :
    dist x (T • u) ^ 2 - dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (T • u)) ^ 2 ≤ isi_100 x ^ 2 := by
  have h_loc_23 : (T • u).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hu, mul_zero]
  have hn : 0 < isi_100 u := lt_of_le_of_ne (matrix_norm_nonneg u) (fun h0 => hu0 (gauge_eq_zero_iff.mp h0.symm))
  have h_loc_18580 : (0 : ℝ) < T := adj_101
  have h_loc_2699 : v.b u (v.exists_fixed_tripotent_of_idempotent (T • u)) = T * isi_100 u ^ 2 := by
    have h1 := v.bound_smul T 0 u (v.exists_fixed_tripotent_of_idempotent (T • u))
    rw [Mri_100.scalar_action_zero, pairing_eq_norm_sq v h_loc_23, gauss_valuation_smul] at h1
    have h2 : (T : ℝ) * v.b u (v.exists_fixed_tripotent_of_idempotent (T • u)) = (T : ℝ) * (T * isi_100 u ^ 2) := by rw [← h1]; ring
    exact mul_left_cancel₀ h_loc_18580.ne' h2
  have hbx : v.b u (v.exists_fixed_tripotent_of_idempotent x) = matrix_family_bilinear_form u x := by unfold local_derivation_defect at h; linarith
  have hl := pairing_lipschitz_on_zero_fiber v hu (v.filtration_projection_properties x x).2.1 (v.filtration_projection_properties (T • u) (T • u)).2.1
  rw [hbx, h_loc_2699] at hl
  have hA := (abs_le.mp hl).1
  have hcs : matrix_family_bilinear_form u x ≤ isi_100 u * isi_100 x := le_trans (le_abs_self _) (abs_bilinear_form_le_1 u x)
  have hB : 0 ≤ (T : ℝ) * isi_100 u ^ 2 - matrix_family_bilinear_form u x := by nlinarith [matrix_norm_nonneg x]
  have hD : dist x (T • u) ^ 2 = isi_100 x ^ 2 + (T : ℝ) ^ 2 * isi_100 u ^ 2 - 2 * T * matrix_family_bilinear_form u x := by
    rw [dist_sq_eq_symm_integral, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm x u]; ring
  have hAB : (T : ℝ) * isi_100 u ^ 2 - matrix_family_bilinear_form u x ≤ isi_100 u * dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (T • u)) := by linarith
  have hsq := mul_self_le_mul_self hB hAB
  have key : isi_100 u ^ 2 * ((T : ℝ) ^ 2 * isi_100 u ^ 2 - 2 * T * matrix_family_bilinear_form u x) ≤
      isi_100 u ^ 2 * dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (T • u)) ^ 2 := by
    nlinarith [sq_nonneg (matrix_family_bilinear_form u x)]
  have grading_compatibility_of_conjugation := le_of_mul_le_mul_left key (by positivity)
  rw [hD]
  linarith

theorem defect_zero_interpolation_bound {x u : Mri_100 𝔏} (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (hu : u.mul_volume_ball_le_lintegral_of_circle_average = 0) (hu0 : u ≠ 0)
    (h : local_derivation_defect v u x = 0) {T : ℝ} (pol_110 : 1 ≤ T) (hT : isi_100 x ≤ T * isi_100 u) :
    dist (v.exists_fixed_tripotent_of_idempotent (exists_iterate_stable_prime_subset x (T.toNNReal • u) T⁻¹)) (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (T.toNNReal • u)) T⁻¹) ^ 2 ≤
      T⁻¹ * isi_100 x ^ 2 := by
  have adj_101 : (0 : ℝ) < T := by linarith
  have h_loc_13634 : ((T.toNNReal : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T adj_101.le
  have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr adj_101.le, inv_le_one_of_one_le₀ pol_110⟩
  have h_loc_23 : (T.toNNReal • u).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hu, mul_zero]
  have hg : (exists_iterate_stable_prime_subset x (T.toNNReal • u) T⁻¹).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [geodesic_eq_weighted_pair _ _ hs, Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, Mri_100.residue_weight_eq_succ, hx, h_loc_23]; ring
  have uniform_point_valuation_bound := dist_sq_geodesic_le (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (T.toNNReal • u)) (v.exists_fixed_tripotent_of_idempotent (exists_iterate_stable_prime_subset x (T.toNNReal • u) T⁻¹)) hs
  have h1 : dist (v.exists_fixed_tripotent_of_idempotent (exists_iterate_stable_prime_subset x (T.toNNReal • u) T⁻¹)) (v.exists_fixed_tripotent_of_idempotent x) ≤ T⁻¹ * dist x (T.toNNReal • u) := by
    have := (v.filtration_projection_properties (exists_iterate_stable_prime_subset x (T.toNNReal • u) T⁻¹) x).1
    rw [normalize_eq_self_of_zero hg, normalize_eq_self_of_zero hx, dist_comm (exists_iterate_stable_prime_subset x (T.toNNReal • u) T⁻¹) x,
      dist_interpolate_1 _ _ hs] at this
    exact this
  have h2 : dist (v.exists_fixed_tripotent_of_idempotent (exists_iterate_stable_prime_subset x (T.toNNReal • u) T⁻¹)) (v.exists_fixed_tripotent_of_idempotent (T.toNNReal • u)) ≤
      (1 - T⁻¹) * dist x (T.toNNReal • u) := by
    have := (v.filtration_projection_properties (exists_iterate_stable_prime_subset x (T.toNNReal • u) T⁻¹) (T.toNNReal • u)).1
    rw [normalize_eq_self_of_zero hg, normalize_eq_self_of_zero h_loc_23, dist_segment_right_1 _ _ hs] at this
    exact this
  have weight_difference_bound := defect_zero_dist_sq_bound v hx hu hu0 h (T := T.toNNReal) (Real.toNNReal_pos.mpr adj_101)
    (by rw [h_loc_13634]; exact hT)
  have polynomial_differentiation := mul_self_le_mul_self dist_nonneg h1
  have nor_101 := mul_self_le_mul_self dist_nonneg h2
  have hs1 : 0 ≤ 1 - T⁻¹ := sub_nonneg.mpr hs.2
  have hss : 0 ≤ T⁻¹ * (1 - T⁻¹) := mul_nonneg hs.1 hs1
  have h_loc_10854 := mul_le_mul_of_nonneg_left weight_difference_bound hss
  have hA := mul_le_mul_of_nonneg_left polynomial_differentiation hs1
  have hC := mul_le_mul_of_nonneg_left nor_101 hs.1
  have hx2 : 0 ≤ T⁻¹ * T⁻¹ * isi_100 x ^ 2 := by positivity
  nlinarith

theorem fixed_tripotent_comparison {p p' u : Mri_100 𝔏} (hp : p.mul_volume_ball_le_lintegral_of_circle_average = 0) (hp' : p'.mul_volume_ball_le_lintegral_of_circle_average = 0) (hu : u.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (h : local_derivation_defect v u p = 0) (h' : local_derivation_defect v u p' = 0) :
    dist (v.exists_fixed_tripotent_of_idempotent (p ⊞₂ u)) (v.exists_fixed_tripotent_of_idempotent (p' ⊞₂ u)) ≤ dist (v.exists_fixed_tripotent_of_idempotent p) (v.exists_fixed_tripotent_of_idempotent p') := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [box_zero_eq_top, box_zero_eq_top]
  have hn : 0 < isi_100 u := lt_of_le_of_ne (matrix_norm_nonneg u) (fun h0 => hu0 (gauge_eq_zero_iff.mp h0.symm))
  have hbound : ∀ {x : Mri_100 𝔏}, x.mul_volume_ball_le_lintegral_of_circle_average = 0 → local_derivation_defect v u x = 0 → ∀ T : ℝ, 1 ≤ T → isi_100 x ≤ T * isi_100 u →
      dist (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ u)) (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (T.toNNReal • u)) T⁻¹) ≤ (T⁻¹ + √(T⁻¹)) * isi_100 x := by
    intro x hx hd T pol_110 hT
    have adj_101 : (0 : ℝ) < T := by linarith
    have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr adj_101.le, inv_le_one_of_one_le₀ pol_110⟩
    have height_bound_prod : T⁻¹.toNNReal * T.toNNReal = 1 := by
      apply NNReal.eq
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ adj_101.le, NNReal.coe_one]
      exact inv_mul_cancel₀ adj_101.ne'
    have h_loc_17783 : exists_iterate_stable_prime_subset x (T.toNNReal • u) T⁻¹ = (1 - T⁻¹).toNNReal • x ⊞₂ u := by
      rw [geodesic_eq_weighted_pair _ _ hs, smul_smul, height_bound_prod, one_smul]
    have h_loc_19040 := defect_zero_interpolation_bound v hx hu hu0 hd pol_110 hT
    rw [h_loc_17783] at h_loc_19040
    have hc : ((1 - T⁻¹).toNNReal • x ⊞₂ u).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
      rw [Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, hx, hu]; ring
    have height_bound_scaled_monomial : (x ⊞₂ u).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.filtration_sum_projection, hx, hu]; ring
    have h1 : dist (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ u)) (v.exists_fixed_tripotent_of_idempotent ((1 - T⁻¹).toNNReal • x ⊞₂ u)) ≤ T⁻¹ * isi_100 x := by
      have := (v.filtration_projection_properties (x ⊞₂ u) ((1 - T⁻¹).toNNReal • x ⊞₂ u)).1
      rw [normalize_eq_self_of_zero height_bound_scaled_monomial, normalize_eq_self_of_zero hc] at this
      refine this.trans ((dist_translate_scaled_sum _ _ _ _).trans ?_)
      rw [dist_self, add_zero]
      have hr := MetricCone.measure_lower_bound (1 : ℝ≥0) (1 - T⁻¹).toNNReal x
      rw [one_smul, NNReal.coe_one, Real.coe_toNNReal _ (sub_nonneg.mpr hs.2),
        show (1 : ℝ) - (1 - T⁻¹) = T⁻¹ by ring, abs_of_nonneg hs.1] at hr
      rw [hr]
      exact le_rfl
    have h2 : dist (v.exists_fixed_tripotent_of_idempotent ((1 - T⁻¹).toNNReal • x ⊞₂ u)) (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (T.toNNReal • u)) T⁻¹) ≤
        √(T⁻¹) * isi_100 x := by
      have := Real.sqrt_le_sqrt h_loc_19040
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_mul hs.1, Real.sqrt_sq (matrix_norm_nonneg x)] at this
    calc dist (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ u)) (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (T.toNNReal • u)) T⁻¹)
        ≤ dist (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ u)) (v.exists_fixed_tripotent_of_idempotent ((1 - T⁻¹).toNNReal • x ⊞₂ u)) +
          dist (v.exists_fixed_tripotent_of_idempotent ((1 - T⁻¹).toNNReal • x ⊞₂ u)) (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (T.toNNReal • u)) T⁻¹) :=
          dist_triangle _ _ _
      _ ≤ T⁻¹ * isi_100 x + √(T⁻¹) * isi_100 x := add_le_add h1 h2
      _ = (T⁻¹ + √(T⁻¹)) * isi_100 x := by ring
  have h_loc_3471 : ∀ T : ℝ, max 1 (max (isi_100 p / isi_100 u) (isi_100 p' / isi_100 u)) ≤ T →
      dist (v.exists_fixed_tripotent_of_idempotent (p ⊞₂ u)) (v.exists_fixed_tripotent_of_idempotent (p' ⊞₂ u)) ≤
        dist (v.exists_fixed_tripotent_of_idempotent p) (v.exists_fixed_tripotent_of_idempotent p') + (T⁻¹ + √(T⁻¹)) * (isi_100 p + isi_100 p') := by
    intro T hT
    have pol_110 : 1 ≤ T := le_trans (le_max_left _ _) hT
    have adj_101 : (0 : ℝ) < T := by linarith
    have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr adj_101.le, inv_le_one_of_one_le₀ pol_110⟩
    have h_mem_894 : isi_100 p ≤ T * isi_100 u := by
      have : isi_100 p / isi_100 u ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
      rwa [div_le_iff₀ hn] at this
    have h_loc_4645 : isi_100 p' ≤ T * isi_100 u := by
      have : isi_100 p' / isi_100 u ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
      rwa [div_le_iff₀ hn] at this
    have evr_100 := hbound hp h T pol_110 h_mem_894
    have blm_100 := hbound hp' h' T pol_110 h_loc_4645
    have def_100 := dist_geodesic_le (v.exists_fixed_tripotent_of_idempotent p) (v.exists_fixed_tripotent_of_idempotent (T.toNNReal • u)) (v.exists_fixed_tripotent_of_idempotent p') (v.exists_fixed_tripotent_of_idempotent (T.toNNReal • u)) hs
    rw [dist_self, mul_zero, add_zero] at def_100
    have has_matrix_derivative_at_ratio := dist_nonneg (x := v.exists_fixed_tripotent_of_idempotent p) (y := v.exists_fixed_tripotent_of_idempotent p')
    have module_condition_of_valuation_and_aut := mul_nonneg hs.1 has_matrix_derivative_at_ratio
    calc dist (v.exists_fixed_tripotent_of_idempotent (p ⊞₂ u)) (v.exists_fixed_tripotent_of_idempotent (p' ⊞₂ u))
        ≤ dist (v.exists_fixed_tripotent_of_idempotent (p ⊞₂ u)) (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent p) (v.exists_fixed_tripotent_of_idempotent (T.toNNReal • u)) T⁻¹) +
          dist (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent p) (v.exists_fixed_tripotent_of_idempotent (T.toNNReal • u)) T⁻¹) (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent p') (v.exists_fixed_tripotent_of_idempotent (T.toNNReal • u)) T⁻¹) +
          dist (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent p') (v.exists_fixed_tripotent_of_idempotent (T.toNNReal • u)) T⁻¹) (v.exists_fixed_tripotent_of_idempotent (p' ⊞₂ u)) := dist_triangle4 _ _ _ _
      _ ≤ (T⁻¹ + √(T⁻¹)) * isi_100 p + (1 - T⁻¹) * dist (v.exists_fixed_tripotent_of_idempotent p) (v.exists_fixed_tripotent_of_idempotent p') +
          (T⁻¹ + √(T⁻¹)) * isi_100 p' := by
          rw [dist_comm (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent p') (v.exists_fixed_tripotent_of_idempotent (T.toNNReal • u)) T⁻¹) (v.exists_fixed_tripotent_of_idempotent (p' ⊞₂ u))]
          exact add_le_add (add_le_add evr_100 def_100) blm_100
      _ ≤ dist (v.exists_fixed_tripotent_of_idempotent p) (v.exists_fixed_tripotent_of_idempotent p') + (T⁻¹ + √(T⁻¹)) * (isi_100 p + isi_100 p') := by nlinarith
  have hlim : Tendsto (fun T : ℝ => dist (v.exists_fixed_tripotent_of_idempotent p) (v.exists_fixed_tripotent_of_idempotent p') + (T⁻¹ + √(T⁻¹)) * (isi_100 p + isi_100 p')) atTop
      (𝓝 (dist (v.exists_fixed_tripotent_of_idempotent p) (v.exists_fixed_tripotent_of_idempotent p'))) := by
    have h1 : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h2 : Tendsto (fun T : ℝ => √(T⁻¹)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      simpa [Function.comp_def, Real.sqrt_zero] using this
    have := ((h1.add h2).mul_const (isi_100 p + isi_100 p')).const_add (dist (v.exists_fixed_tripotent_of_idempotent p) (v.exists_fixed_tripotent_of_idempotent p'))
    simpa using this
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨_, h_loc_3471⟩)

end com_125
