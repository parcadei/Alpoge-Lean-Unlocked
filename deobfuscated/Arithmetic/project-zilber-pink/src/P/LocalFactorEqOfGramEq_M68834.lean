module

public import P.PlaneMeasureUpperRectangle_M00392
public import P.ResidueWeightEqSucc_M71103

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace Ari_102
open MetricCone

theorem local_factor_eq_of_gram_eq {p q r p' q' r' : ℝ} (h₁ : p ^ 2 = p' ^ 2) (h₂ : p * q = p' * q')
    (h₃ : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) (a b : ℝ) :
    local_factor p q r a b = local_factor p' q' r' a b := by
  rw [← plane_measure_upper_rectangle, ← plane_measure_upper_rectangle, eq_of_measure_transform_eq (plane_measure_exponential_integrable p q r)
    (plane_measure_exponential_integrable p' q' r') fun s _ t _ => ?_]
  have e : (s * p + t * q) ^ 2 + (t * r) ^ 2 = (s * p' + t * q') ^ 2 + (t * r') ^ 2 := by
    linear_combination s ^ 2 * h₁ + 2 * s * t * h₂ + t ^ 2 * h₃
  rw [plane_measure_transform, plane_measure_transform, e]

theorem plane_measure_fst_second_moment (p q r : ℝ) : ∫ z, z.1 ^ 2 ∂plane_measure p q r = p ^ 2 := by
  have h := integral_plane_measure p 0 0 (f := fun z => (z.1 - z.2) ^ 2) (by fun_prop)
  rw [plane_measure_variance_difference] at h
  simpa [integral_plane_measure p q r (f := fun z => z.1 ^ 2) (by fun_prop)] using h.symm

theorem plane_measure_snd_second_moment (p q r : ℝ) :
    ∫ z, z.2 ^ 2 ∂plane_measure p q r = q ^ 2 + r ^ 2 := by
  have h := integral_plane_measure 0 q r (f := fun z => (z.1 - z.2) ^ 2) (by fun_prop)
  rw [plane_measure_variance_difference] at h
  simpa [integral_plane_measure p q r (f := fun z => z.2 ^ 2) (by fun_prop), ← neg_add_rev, neg_sq]
    using h.symm

theorem Mri_100.exists_gram_coordinates {L : Type*} [CompleteValuedLattice L] {x y : Mri_100 L} {p q r : ℝ}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = local_factor p q r a b) :
    isi_100 x ^ 2 = p ^ 2 ∧ matrix_family_bilinear_form x y = p * q ∧ isi_100 y ^ 2 = q ^ 2 + r ^ 2 := by
  have h_loc_11455 := joint_measure_eq_of_upper_rectangles x y fun a b => (plane_measure_upper_rectangle p q r a b).trans (h a b).symm
  have hx : isi_100 x ^ 2 = p ^ 2 := by
    rw [norm_sq_eq_integral_sq, ← map_fst_joint_measure x y, integral_map (by fun_prop) (by fun_prop), h_loc_11455,
      plane_measure_fst_second_moment]
  have hy : isi_100 y ^ 2 = q ^ 2 + r ^ 2 := by
    rw [norm_sq_eq_integral_sq, ← coupling_snd_marginal x y, integral_map (by fun_prop) (by fun_prop), h_loc_11455,
      plane_measure_snd_second_moment]
  refine ⟨hx, ?_, hy⟩
  rw [MetricCone.matrix_family_bilinear_form, hx, hy, frame_dist_sq_eq_integral, h_loc_11455, plane_measure_variance_difference]
  ring

end Ari_102
