module

public import P.FlatUltrafilterModel_M04735

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone Had_100

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏)

def local_derivation_defect (u x : Mri_100 𝔏) : ℝ := v.b u (v.exists_fixed_tripotent_of_idempotent x) - matrix_family_bilinear_form u x

theorem normalize_eq_self_of_zero {x : Mri_100 𝔏} (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) : x.exists_maximal_ideal_of_valuation = x := by
  unfold Mri_100.exists_maximal_ideal_of_valuation
  rw [hx, neg_zero, Mri_100.scalar_action_zero]

theorem local_derivation_defect_nonneg {u x : Mri_100 𝔏} (hu : u.mul_volume_ball_le_lintegral_of_circle_average = 0) (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) : 0 ≤ local_derivation_defect v u x := by
  have h := (v.pairing_le_and_dist_sq_le u x).1
  rw [normalize_eq_self_of_zero hu, normalize_eq_self_of_zero hx] at h
  unfold local_derivation_defect
  linarith

theorem coordinate_dist_bound {y y' : Mri_100 𝔏} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hy' : y'.mul_volume_ball_le_lintegral_of_circle_average = 0) {n : v.T.toCommensurableSublatticeFamily.X}
    (hn : v.compact_chart_density_gluing n = 0) : |v.b y n - v.b y' n| ≤ dist y y' * dist n ProjectiveKobayashiChain.o := by
  have h := (v.filtration_projection_properties y y').2.2.2.2 n ProjectiveKobayashiChain.o hn v.map_origin_eq_zero
  rw [v.base_value_eq_zero, v.base_value_eq_zero, sub_zero, sub_zero, normalize_eq_self_of_zero hy, normalize_eq_self_of_zero hy'] at h
  exact h

theorem pairing_lipschitz_on_zero_fiber {y : Mri_100 𝔏} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) {n n' : v.T.toCommensurableSublatticeFamily.X} (hn : v.compact_chart_density_gluing n = 0)
    (hn' : v.compact_chart_density_gluing n' = 0) : |v.b y n - v.b y n'| ≤ isi_100 y * dist n n' := by
  have h0 : ∀ m, v.b ((0 : ℝ≥0) • y) m = 0 := fun m => by
    have := v.bound_smul (0 : ℝ≥0) 0 y m
    rw [Mri_100.scalar_action_zero] at this
    rw [this, NNReal.coe_zero, zero_mul]
  have hz : ((0 : ℝ≥0) • y).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [MetricCone.nnreal_zero_smul, Mri_100.projection_eq_zero_of_galois]
  have h := (v.filtration_projection_properties y ((0 : ℝ≥0) • y)).2.2.2.2 n n' hn hn'
  rw [h0, h0, sub_zero, sub_zero, normalize_eq_self_of_zero hy, normalize_eq_self_of_zero hz, MetricCone.nnreal_zero_smul] at h
  simpa [MetricCone.isi_100] using h

theorem abs_pairing_sub_le {y y' x x' : Mri_100 𝔏} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hy' : y'.mul_volume_ball_le_lintegral_of_circle_average = 0) (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hx' : x'.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    |v.b y (v.exists_fixed_tripotent_of_idempotent x) - v.b y' (v.exists_fixed_tripotent_of_idempotent x')| ≤ isi_100 y * dist x x' + dist y y' * isi_100 x' := by
  have hl := v.filtration_projection_properties x x'
  have h1 := pairing_lipschitz_on_zero_fiber v hy (hl.2.1) ((v.filtration_projection_properties x' x).2.1) (n := v.exists_fixed_tripotent_of_idempotent x) (n' := v.exists_fixed_tripotent_of_idempotent x')
  have h2 := coordinate_dist_bound v hy hy' ((v.filtration_projection_properties x' x).2.1) (n := v.exists_fixed_tripotent_of_idempotent x')
  rw [v.dist_basepoint_eq_filtration_value, normalize_eq_self_of_zero hx'] at h2
  have hd : dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent x') ≤ dist x x' := by
    have := hl.1
    rwa [normalize_eq_self_of_zero hx, normalize_eq_self_of_zero hx'] at this
  have hy0 := MetricCone.matrix_norm_nonneg y
  calc |v.b y (v.exists_fixed_tripotent_of_idempotent x) - v.b y' (v.exists_fixed_tripotent_of_idempotent x')|
      ≤ |v.b y (v.exists_fixed_tripotent_of_idempotent x) - v.b y (v.exists_fixed_tripotent_of_idempotent x')| + |v.b y (v.exists_fixed_tripotent_of_idempotent x') - v.b y' (v.exists_fixed_tripotent_of_idempotent x')| := abs_sub_le _ _ _
    _ ≤ isi_100 y * dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent x') + dist y y' * isi_100 x' := add_le_add h1 h2
    _ ≤ isi_100 y * dist x x' + dist y y' * isi_100 x' := by gcongr

theorem pairing_eq_norm_sq {x : Mri_100 𝔏} (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) : v.b x (v.exists_fixed_tripotent_of_idempotent x) = isi_100 x ^ 2 := by
  have h1 := (v.pairing_le_and_dist_sq_le x x).1
  have h2 := v.abs_coordinate_le_mul_dist x (v.exists_fixed_tripotent_of_idempotent x)
  rw [v.dist_basepoint_eq_filtration_value, normalize_eq_self_of_zero hx] at h2
  rw [normalize_eq_self_of_zero hx, MetricCone.pairing_self_eq_norm_sq] at h1
  have h3 := (abs_le.mp h2).2
  nlinarith

theorem completion_limit_of_lie_relations {x x' : Mri_100 𝔏} (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (hx' : x'.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    dist x x' ^ 2 - 2 * (local_derivation_defect v x' x + local_derivation_defect v x x') ≤ dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent x') ^ 2 := by
  have hl := (v.filtration_projection_properties x x').2.2.2.2 (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent x') (v.filtration_projection_properties x x).2.1
    (v.filtration_projection_properties x' x').2.1
  rw [normalize_eq_self_of_zero hx, normalize_eq_self_of_zero hx', pairing_eq_norm_sq v hx, pairing_eq_norm_sq v hx'] at hl
  have hD := MetricCone.dist_sq_eq_symm_integral x x'
  have hc := MetricCone.matrix_family_pairing_comm x x'
  have e1 := local_derivation_defect_nonneg v hx' hx
  have e2 := local_derivation_defect_nonneg v hx hx'
  unfold local_derivation_defect at e1 e2 ⊢
  have h := (abs_le.mp hl).2
  have form_nonneg_of_mem := dist_nonneg (x := v.exists_fixed_tripotent_of_idempotent x) (y := v.exists_fixed_tripotent_of_idempotent x')
  have has_matrix_derivative_at_ratio := dist_nonneg (x := x) (y := x')
  nlinarith [sq_nonneg (dist x x' - dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent x'))]

end com_125
