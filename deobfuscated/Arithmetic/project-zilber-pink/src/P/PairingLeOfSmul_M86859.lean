module

public import P.NormalizeEqSelfOfZero_M27767
import P.FixedTripotentDistLe_M13728

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone Had_100

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏)

theorem local_defect_sqrt_estimate {y x x' : Mri_100 𝔏} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (hx' : x'.mul_volume_ball_le_lintegral_of_circle_average = 0) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * v.b y (v.exists_fixed_tripotent_of_idempotent x) + t * v.b y (v.exists_fixed_tripotent_of_idempotent x') - isi_100 y * √((local_derivation_defect v x' x + local_derivation_defect v x x') / 2) ≤
      v.b y (v.exists_fixed_tripotent_of_idempotent (exists_iterate_stable_prime_subset x x' t)) := by
  have hvol : ∀ z : Mri_100 𝔏, v.compact_chart_density_gluing (v.exists_fixed_tripotent_of_idempotent z) = 0 := fun z => (v.filtration_projection_properties z z).2.1
  have hmem : ∀ z : Mri_100 𝔏, v.exists_fixed_tripotent_of_idempotent z ∈ {n ∈ v.B | v.compact_chart_density_gluing n = 0} := fun z => ⟨v.coordinate_mem_first_power z, hvol z⟩
  have hp0 : v.compact_chart_density_gluing (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent x') t) = 0 :=
    (v.density_fiber_closed_convex.convex _ (hmem x) _ (hmem x') t ht).2
  have h_loc_21646 : (1 - t) * v.b y (v.exists_fixed_tripotent_of_idempotent x) + t * v.b y (v.exists_fixed_tripotent_of_idempotent x') ≤ v.b y (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent x') t) :=
    v.busemann_function_condition y _ _ t ht
  have hlip := pairing_lipschitz_on_zero_fiber v hy (hvol (exists_iterate_stable_prime_subset x x' t)) hp0
  have hgx : dist (v.exists_fixed_tripotent_of_idempotent (exists_iterate_stable_prime_subset x x' t)) (v.exists_fixed_tripotent_of_idempotent x) ≤ dist (exists_iterate_stable_prime_subset x x' t) x := fixed_tripotent_dist_le v _ x
  have hgx' : dist (v.exists_fixed_tripotent_of_idempotent (exists_iterate_stable_prime_subset x x' t)) (v.exists_fixed_tripotent_of_idempotent x') ≤ dist (exists_iterate_stable_prime_subset x x' t) x' := fixed_tripotent_dist_le v _ x'
  have exc_101 : 0 ≤ t := ht.1
  have mem_base_of_mem_dvr_localizations : t ≤ 1 := ht.2
  have h1 : dist x (exists_iterate_stable_prime_subset x x' t) ^ 2 ≤ t ^ 2 * dist x x' ^ 2 := by
    have h := dist_sq_geodesic_le x x' x ht
    rw [dist_self] at h
    nlinarith [h]
  have h2 : dist x' (exists_iterate_stable_prime_subset x x' t) ^ 2 ≤ (1 - t) ^ 2 * dist x x' ^ 2 := by
    have h := dist_sq_geodesic_le x x' x' ht
    rw [dist_self, dist_comm x' x] at h
    nlinarith [h]
  have h_le_7972 : dist (v.exists_fixed_tripotent_of_idempotent (exists_iterate_stable_prime_subset x x' t)) (v.exists_fixed_tripotent_of_idempotent x) ^ 2 ≤ t ^ 2 * dist x x' ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg hgx 2
    rw [dist_comm (exists_iterate_stable_prime_subset x x' t) x] at h
    linarith
  have h_le_7863 : dist (v.exists_fixed_tripotent_of_idempotent (exists_iterate_stable_prime_subset x x' t)) (v.exists_fixed_tripotent_of_idempotent x') ^ 2 ≤ (1 - t) ^ 2 * dist x x' ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg hgx' 2
    rw [dist_comm (exists_iterate_stable_prime_subset x x' t) x'] at h
    linarith
  have uniform_point_valuation_bound := dist_sq_geodesic_le (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent x') (v.exists_fixed_tripotent_of_idempotent (exists_iterate_stable_prime_subset x x' t)) ht
  have h_le_267 := completion_limit_of_lie_relations v hx hx'
  have he := local_derivation_defect_nonneg v hx' hx
  have lie_bracket_eq_zero_of_ne := local_derivation_defect_nonneg v hx hx'
  have h_loc_16547 : 0 ≤ t * (1 - t) := mul_nonneg exc_101 (sub_nonneg.2 mem_base_of_mem_dvr_localizations)
  have hA : dist (v.exists_fixed_tripotent_of_idempotent (exists_iterate_stable_prime_subset x x' t)) (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent x') t) ^ 2 ≤
      t * (1 - t) * (dist x x' ^ 2 - dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent x') ^ 2) := by
    nlinarith [uniform_point_valuation_bound, mul_le_mul_of_nonneg_left h_le_7972 (sub_nonneg.2 mem_base_of_mem_dvr_localizations), mul_le_mul_of_nonneg_left h_le_7863 exc_101]
  have hB : t * (1 - t) * (dist x x' ^ 2 - dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent x') ^ 2) ≤
      t * (1 - t) * (2 * (local_derivation_defect v x' x + local_derivation_defect v x x')) :=
    mul_le_mul_of_nonneg_left (by linarith) h_loc_16547
  have hC : t * (1 - t) * (2 * (local_derivation_defect v x' x + local_derivation_defect v x x')) ≤ (local_derivation_defect v x' x + local_derivation_defect v x x') / 2 := by
    nlinarith [mul_nonneg (add_nonneg he lie_bracket_eq_zero_of_ne) (sq_nonneg (t - 1 / 2))]
  have hd : dist (v.exists_fixed_tripotent_of_idempotent (exists_iterate_stable_prime_subset x x' t)) (exists_iterate_stable_prime_subset (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent x') t) ≤
      √((local_derivation_defect v x' x + local_derivation_defect v x x') / 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have hy0 : 0 ≤ isi_100 y := by unfold MetricCone.isi_100; exact dist_nonneg
  have h3 := mul_le_mul_of_nonneg_left hd hy0
  linarith [(abs_le.1 hlip).1, h_loc_21646, h3]

theorem pairing_le_of_smul {y x : Mri_100 𝔏} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) {t : ℝ≥0} (ht : t ≤ 1) :
    (t : ℝ) * v.b y (v.exists_fixed_tripotent_of_idempotent x) ≤ v.b y (v.exists_fixed_tripotent_of_idempotent (t • x)) := by
  have ht' : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨t.2, by exact_mod_cast ht⟩
  have key := local_defect_sqrt_estimate v hy Mri_100.projection_eq_zero_of_galois hx ht'
  have h_loc_17783 : exists_iterate_stable_prime_subset (0 : Mri_100 𝔏) x (t : ℝ) = t • x := by
    rw [geodesic_eq_weighted_pair _ _ ht']
    simp
  have exists_normalized_moment_derivative : local_derivation_defect v x 0 = 0 := by
    unfold local_derivation_defect
    rw [v.valuation_transform_zero, v.base_value_eq_zero]
    simp [MetricCone.matrix_family_bilinear_form, MetricCone.isi_100]
  have has_deriv_at_linear_mul_difference : local_derivation_defect v 0 x = 0 := by
    unfold local_derivation_defect
    rw [filtration_coeff_zero]
    simp [MetricCone.matrix_family_bilinear_form, MetricCone.isi_100, dist_comm (0 : Mri_100 𝔏) x]
  have h_loc_12161 : v.b y (v.exists_fixed_tripotent_of_idempotent 0) = 0 := by rw [v.valuation_transform_zero, v.base_value_eq_zero]
  rw [h_loc_17783, exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference, h_loc_12161] at key
  simpa using key

end com_125
