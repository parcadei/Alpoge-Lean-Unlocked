module

public import P.PlaneMeasureUpperRectangle_M00392
public import P.ResidueWeightEqSucc_M71103

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace Ari_102
open MetricCone

theorem local_factor_eq_of_gram_eq {p q r p' q' r' : ℝ} (h₁ : p ^ 2 = p' ^ 2) (h₂ : p * q = p' * q')
    (h₃ : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) (a b : ℝ) : local_factor p q r a b = local_factor p' q' r' a b := by
  have law : plane_measure p q r = plane_measure p' q' r' := by
    refine eq_of_measure_transform_eq (plane_measure_exponential_integrable _ _ _) (plane_measure_exponential_integrable _ _ _) fun s _ t _ => ?_
    rw [plane_measure_transform, plane_measure_transform]
    congr 2
    linear_combination s ^ 2 * h₁ + 2 * s * t * h₂ + t ^ 2 * h₃
  rw [← plane_measure_upper_rectangle, law, plane_measure_upper_rectangle]

theorem plane_measure_fst_second_moment (p q r : ℝ) : ∫ z, z.1 ^ 2 ∂plane_measure p q r = p ^ 2 := by
  have h := plane_measure_variance_difference p 0 0
  rw [integral_plane_measure _ _ _ (by fun_prop)] at h ⊢
  simpa using h

theorem plane_measure_snd_second_moment (p q r : ℝ) : ∫ z, z.2 ^ 2 ∂plane_measure p q r = q ^ 2 + r ^ 2 := by
  have h := plane_measure_variance_difference 0 q r
  rw [integral_plane_measure _ _ _ (by fun_prop)] at h ⊢
  simpa only [zero_mul, zero_sub, neg_sq] using h

theorem Mri_100.exists_gram_coordinates {L : Type*} [CompleteValuedLattice L] {x y : Mri_100 L} {p q r : ℝ}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = local_factor p q r a b) :
    isi_100 x ^ 2 = p ^ 2 ∧ matrix_family_bilinear_form x y = p * q ∧ isi_100 y ^ 2 = q ^ 2 + r ^ 2 := by
  have law : Mri_100.theta_add_two_smul x y = plane_measure p q r :=
    Mri_100.joint_measure_eq_of_upper_rectangles _ _ fun a b => (plane_measure_upper_rectangle p q r a b).trans (h a b).symm
  have fst : isi_100 x ^ 2 = p ^ 2 := by
    rw [Mri_100.norm_sq_eq_integral_sq, ← Mri_100.map_fst_joint_measure x y, integral_map (by fun_prop) (by fun_prop), law,
      plane_measure_fst_second_moment]
  have snd : isi_100 y ^ 2 = q ^ 2 + r ^ 2 := by
    rw [Mri_100.norm_sq_eq_integral_sq, ← Mri_100.coupling_snd_marginal x y, integral_map (by fun_prop) (by fun_prop), law,
      plane_measure_snd_second_moment]
  refine ⟨fst, ?_, snd⟩
  rw [matrix_family_bilinear_form, fst, snd, Mri_100.frame_dist_sq_eq_integral, law, plane_measure_variance_difference]
  ring

end Ari_102
