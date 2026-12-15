module

public import P.NormalizeEqSelfOfZero_M27767

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone Had_100

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏)

theorem local_defect_sqrt_bound {y x u : Mri_100 𝔏} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (hu : u.mul_volume_ball_le_lintegral_of_circle_average = 0) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (1 - s) * v.b y (v.exists_fixed_tripotent_of_idempotent x) + matrix_family_bilinear_form y u - isi_100 y * √(isi_100 x ^ 2 * s + 2 * local_derivation_defect v u x) - isi_100 y * (s * isi_100 x) ≤
      v.b y (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ u)) := by
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs1⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ≥0, σ = s.toNNReal := ⟨_, rfl⟩
  have h_ne_zero_788 : (σ : ℝ) = s := by rw [hσ]; exact Real.coe_toNNReal s hs0.le
  have h_le_6533 : σ ≠ 0 := by
    intro h
    rw [h, NNReal.coe_zero] at h_ne_zero_788
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, t = σ⁻¹ := ⟨_, rfl⟩
  have polynomial_criterion_of_level_bounds : (t : ℝ) * s = 1 := by
    rw [ht, NNReal.coe_inv, h_ne_zero_788]
    exact inv_mul_cancel₀ hs0.ne'
  have exc_101 : (0 : ℝ) ≤ t := t.2
  have h_loc_24055 : (t • u).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hu, mul_zero]
  have hvx : v.compact_chart_density_gluing (v.exists_fixed_tripotent_of_idempotent x) = 0 := (v.filtration_projection_properties x x).2.1
  have hvt : v.compact_chart_density_gluing (v.exists_fixed_tripotent_of_idempotent (t • u)) = 0 := (v.filtration_projection_properties (t • u) (t • u)).2.1
  have hbt : v.b u (v.exists_fixed_tripotent_of_idempotent (t • u)) = t * isi_100 u ^ 2 := by
    have h1 := pairing_eq_norm_sq v h_loc_24055
    have h2 := v.bound_smul t 0 u (v.exists_fixed_tripotent_of_idempotent (t • u))
    rw [Mri_100.scalar_action_zero] at h2
    rw [h2, gauss_valuation_smul] at h1
    have h3 : (t : ℝ) * (v.b u (v.exists_fixed_tripotent_of_idempotent (t • u)) - t * isi_100 u ^ 2) = 0 := by rw [mul_sub, h1]; ring
    rcases mul_eq_zero.mp h3 with h | h
    · rw [h, zero_mul] at polynomial_criterion_of_level_bounds; exact absurd polynomial_criterion_of_level_bounds zero_ne_one
    · linarith
  have he0 : 0 ≤ local_derivation_defect v u x := local_derivation_defect_nonneg v hu hx
  have analytic_norm_bound_eq : dist x (t • u) ^ 2 = isi_100 x ^ 2 + (t : ℝ) ^ 2 * isi_100 u ^ 2 - 2 * t * matrix_family_bilinear_form x u := by
    rw [dist_sq_eq_symm_integral, gauss_valuation_smul, matrix_family_bilinear_form_smul_right]; ring
  have h_le_7000 : (t : ℝ) * isi_100 u ^ 2 - (matrix_family_bilinear_form u x + local_derivation_defect v u x) ≤
      isi_100 u * dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (t • u)) := by
    have h1 : v.b u (v.exists_fixed_tripotent_of_idempotent x) = matrix_family_bilinear_form u x + local_derivation_defect v u x := by rw [local_derivation_defect]; ring
    have h2 := (abs_le.mp (pairing_lipschitz_on_zero_fiber v hu hvx hvt)).1
    rw [← h1, ← hbt]
    linarith
  have weight_difference_bound : dist x (t • u) ^ 2 - dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (t • u)) ^ 2 ≤ isi_100 x ^ 2 + 2 * t * local_derivation_defect v u x := by
    have hsq : 0 ≤ (dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (t • u)) - t * isi_100 u) ^ 2 := sq_nonneg _
    have hm : (t : ℝ) * ((t : ℝ) * isi_100 u ^ 2 - (matrix_family_bilinear_form u x + local_derivation_defect v u x)) ≤
        t * (isi_100 u * dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (t • u))) := mul_le_mul_of_nonneg_left h_le_7000 exc_101
    rw [analytic_norm_bound_eq, matrix_family_pairing_comm x u]
    nlinarith [hsq, hm]
  have h_loc_21646 := v.busemann_function_condition y (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (t • u)) s hs
  have h_le_8549 : (t : ℝ) * matrix_family_bilinear_form y u ≤ v.b y (v.exists_fixed_tripotent_of_idempotent (t • u)) := by
    have h := (v.pairing_le_and_dist_sq_le y (t • u)).1
    rw [normalize_eq_self_of_zero hy, normalize_eq_self_of_zero h_loc_24055, matrix_family_bilinear_form_smul_right] at h
    exact h
  obtain ⟨w, hw⟩ : ∃ w, w = exists_iterate_stable_prime_subset x (t • u) s := ⟨_, rfl⟩
  have h_loc_23565 : w = (1 - s).toNNReal • x ⊞₂ u := by
    rw [hw, geodesic_eq_weighted_pair x (t • u) hs, smul_smul]
    congr 1
    rw [show s.toNNReal * t = 1 by rw [ht, ← hσ]; exact mul_inv_cancel₀ h_le_6533, one_smul]
  have h_lt_729 : w.mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [h_loc_23565, Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, hx, hu]; ring
  have h_loc_3545 : (x ⊞₂ u).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.filtration_sum_projection, hx, hu]; ring
  have hwx : dist x w ^ 2 ≤ s ^ 2 * dist x (t • u) ^ 2 := by
    have h := dist_sq_geodesic_le x (t • u) x hs
    rw [dist_self, ← hw] at h
    nlinarith [h]
  have hwt : dist (t • u) w ^ 2 ≤ (1 - s) ^ 2 * dist x (t • u) ^ 2 := by
    have h := dist_sq_geodesic_le x (t • u) (t • u) hs
    rw [dist_self, dist_comm (t • u) x, ← hw] at h
    nlinarith [h]
  have h_le_316 : dist (v.exists_fixed_tripotent_of_idempotent w) (v.exists_fixed_tripotent_of_idempotent x) ^ 2 ≤ s ^ 2 * dist x (t • u) ^ 2 := by
    have h := (v.filtration_projection_properties w x).1
    rw [normalize_eq_self_of_zero h_lt_729, normalize_eq_self_of_zero hx, dist_comm w x] at h
    have := pow_le_pow_left₀ dist_nonneg h 2
    linarith
  have h_le_616 : dist (v.exists_fixed_tripotent_of_idempotent w) (v.exists_fixed_tripotent_of_idempotent (t • u)) ^ 2 ≤ (1 - s) ^ 2 * dist x (t • u) ^ 2 := by
    have h := (v.filtration_projection_properties w (t • u)).1
    rw [normalize_eq_self_of_zero h_lt_729, normalize_eq_self_of_zero h_loc_24055, dist_comm w (t • u)] at h
    have := pow_le_pow_left₀ dist_nonneg h 2
    linarith
  have hwp : dist (v.exists_fixed_tripotent_of_idempotent w) (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (t • u)) s) ^ 2 ≤ isi_100 x ^ 2 * s + 2 * local_derivation_defect v u x := by
    have h := dist_sq_geodesic_le (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (t • u)) (v.exists_fixed_tripotent_of_idempotent w) hs
    have h1s : 0 ≤ 1 - s := by linarith
    have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_left h_le_316 h1s
    have mul_106 := mul_le_mul_of_nonneg_left h_le_616 hs0.le
    have h1 : 0 ≤ s * (1 - s) := mul_nonneg hs0.le h1s
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := mul_le_mul_of_nonneg_left weight_difference_bound h1
    have h3 : 0 ≤ isi_100 x ^ 2 + 2 * t * local_derivation_defect v u x := by positivity
    have scaled_product_le_scaled_sq : 0 ≤ s * s * (isi_100 x ^ 2 + 2 * t * local_derivation_defect v u x) := by positivity
    have local_valuation_transfer_of_variable_family : s * (isi_100 x ^ 2 + 2 * t * local_derivation_defect v u x) = isi_100 x ^ 2 * s + 2 * local_derivation_defect v u x := by
      have : s * (2 * t * local_derivation_defect v u x) = 2 * local_derivation_defect v u x * (t * s) := by ring
      rw [mul_add, this, polynomial_criterion_of_level_bounds]; ring
    calc dist (v.exists_fixed_tripotent_of_idempotent w) (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (t • u)) s) ^ 2
        ≤ (1 - s) * dist (v.exists_fixed_tripotent_of_idempotent w) (v.exists_fixed_tripotent_of_idempotent x) ^ 2 + s * dist (v.exists_fixed_tripotent_of_idempotent w) (v.exists_fixed_tripotent_of_idempotent (t • u)) ^ 2 -
            s * (1 - s) * dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (t • u)) ^ 2 := h
      _ ≤ (1 - s) * (s ^ 2 * dist x (t • u) ^ 2) + s * ((1 - s) ^ 2 * dist x (t • u) ^ 2) -
            s * (1 - s) * dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (t • u)) ^ 2 := by linarith
      _ = s * (1 - s) * (dist x (t • u) ^ 2 - dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (t • u)) ^ 2) := by ring
      _ ≤ s * (1 - s) * (isi_100 x ^ 2 + 2 * t * local_derivation_defect v u x) := ad_mul_vec_eq_inclusion_mul_ad_mul_projection
      _ = s * (isi_100 x ^ 2 + 2 * t * local_derivation_defect v u x) - s * s * (isi_100 x ^ 2 + 2 * t * local_derivation_defect v u x) := by ring
      _ ≤ s * (isi_100 x ^ 2 + 2 * t * local_derivation_defect v u x) := by linarith
      _ = isi_100 x ^ 2 * s + 2 * local_derivation_defect v u x := local_valuation_transfer_of_variable_family
  have hvp : v.compact_chart_density_gluing (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (t • u)) s) = 0 :=
    (v.density_fiber_closed_convex.convex (v.exists_fixed_tripotent_of_idempotent x) ⟨v.coordinate_mem_first_power x, hvx⟩ (v.exists_fixed_tripotent_of_idempotent (t • u)) ⟨v.coordinate_mem_first_power (t • u), hvt⟩ s hs).2
  have hvw : v.compact_chart_density_gluing (v.exists_fixed_tripotent_of_idempotent w) = 0 := (v.filtration_projection_properties w w).2.1
  have h_le_2884 : dist (v.exists_fixed_tripotent_of_idempotent w) (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (t • u)) s) ≤ √(isi_100 x ^ 2 * s + 2 * local_derivation_defect v u x) := by
    rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist (v.exists_fixed_tripotent_of_idempotent w) (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (t • u)) s))]
    exact Real.sqrt_le_sqrt hwp
  have hny : 0 ≤ isi_100 y := matrix_norm_nonneg y
  have hbw : v.b y (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (t • u)) s) - isi_100 y * √(isi_100 x ^ 2 * s + 2 * local_derivation_defect v u x) ≤
      v.b y (v.exists_fixed_tripotent_of_idempotent w) := by
    have h := (abs_le.mp (pairing_lipschitz_on_zero_fiber v hy hvw hvp)).1
    have := mul_le_mul_of_nonneg_left h_le_2884 hny
    linarith
  have hwu : dist w (x ⊞₂ u) ≤ s * isi_100 x := by
    rw [h_loc_23565]
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    have h := MetricCone.measure_lower_bound (1 - s).toNNReal 1 x
    rw [one_smul] at h
    rw [h, Real.coe_toNNReal _ (by linarith), NNReal.coe_one,
      show (1 : ℝ) - s - 1 = -s by ring, abs_neg, abs_of_pos hs0]
    exact le_rfl
  have hlast : v.b y (v.exists_fixed_tripotent_of_idempotent w) - isi_100 y * (s * isi_100 x) ≤ v.b y (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ u)) := by
    have polynomial_span_condition_holds : v.compact_chart_density_gluing (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ u)) = 0 := (v.filtration_projection_properties (x ⊞₂ u) (x ⊞₂ u)).2.1
    have h := (abs_le.mp (pairing_lipschitz_on_zero_fiber v hy hvw polynomial_span_condition_holds)).2
    have h_loc_20222 := (v.filtration_projection_properties w (x ⊞₂ u)).1
    rw [normalize_eq_self_of_zero h_lt_729, normalize_eq_self_of_zero h_loc_3545] at h_loc_20222
    have := mul_le_mul_of_nonneg_left (h_loc_20222.trans hwu) hny
    linarith
  have h_loc_24339 : matrix_family_bilinear_form y u ≤ s * v.b y (v.exists_fixed_tripotent_of_idempotent (t • u)) := by
    have h1 : matrix_family_bilinear_form y u = s * (t * matrix_family_bilinear_form y u) := by rw [← mul_assoc, mul_comm s, polynomial_criterion_of_level_bounds, one_mul]
    rw [h1]
    exact mul_le_mul_of_nonneg_left h_le_8549 hs0.le
  linarith

theorem local_defect_bound {y x u : Mri_100 𝔏} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (hu : u.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    v.b y (v.exists_fixed_tripotent_of_idempotent x) + matrix_family_bilinear_form y u - isi_100 y * √(2 * local_derivation_defect v u x) ≤ v.b y (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ u)) := by
  have hcont : Continuous fun s : ℝ => (1 - s) * v.b y (v.exists_fixed_tripotent_of_idempotent x) + matrix_family_bilinear_form y u -
      isi_100 y * √(isi_100 x ^ 2 * s + 2 * local_derivation_defect v u x) - isi_100 y * (s * isi_100 x) := by fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have exi_115 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), (1 - s) * v.b y (v.exists_fixed_tripotent_of_idempotent x) + matrix_family_bilinear_form y u -
      isi_100 y * √(isi_100 x ^ 2 * s + 2 * local_derivation_defect v u x) - isi_100 y * (s * isi_100 x) ≤ v.b y (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ u)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact local_defect_sqrt_bound v hy hx hu hs.1 hs.2.le
  have h := le_of_tendsto hlim exi_115
  have h0 : (1 - 0) * v.b y (v.exists_fixed_tripotent_of_idempotent x) + matrix_family_bilinear_form y u - isi_100 y * √(isi_100 x ^ 2 * 0 + 2 * local_derivation_defect v u x) -
      isi_100 y * (0 * isi_100 x) = v.b y (v.exists_fixed_tripotent_of_idempotent x) + matrix_family_bilinear_form y u - isi_100 y * √(2 * local_derivation_defect v u x) := by
    rw [mul_zero, zero_add, zero_mul, mul_zero, sub_zero, sub_zero, one_mul]
  rw [h0] at h
  exact h

end com_125
