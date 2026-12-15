module

public import P.ResidueWeightEqSucc_M71103
import P.FiltrationSumProjection_M65838

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace Mri_100
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

theorem joint_measure_ae_le {x y : Mri_100 L} (h : ∀ a, x.step a ≤ y.step a) : ∀ᵐ p ∂theta_add_two_smul x y, p.1 ≤ p.2 := by
  have hq : ∀ q : ℚ, theta_add_two_smul x y (Ici (q : ℝ) ×ˢ Iio (q : ℝ)) = 0 := fun q => by
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _), joint_measure_rectangle, Con_101.ree_100 (h q)]
  rw [ae_iff]
  refine measure_mono_null (fun p hp => ?_) (measure_iUnion_null hq)
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (not_le.1 hp)
  exact mem_iUnion.2 ⟨q, mem_prod.2 ⟨h2.le, h1⟩⟩

theorem theta_level_eq_2 {x y : Mri_100 L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.mul_volume_ball_le_lintegral_of_circle_average ≤ x.mul_volume_ball_le_lintegral_of_circle_average) :
    x.exists_computable_theta_level = y.exists_computable_theta_level := by
  have hle : ∀ᵐ p ∂theta_add_two_smul x y, 0 ≤ p.2 - p.1 := (joint_measure_ae_le h).mono fun p hp => sub_nonneg.2 hp
  have hi : Integrable (fun p : ℝ × ℝ => p.2 - p.1) (theta_add_two_smul x y) :=
    (integrable_snd_1 x y).sub (integrable_fst_joint_measure x y)
  have h0 : ∫ p, (p.2 - p.1) ∂theta_add_two_smul x y = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hle)
    rw [integral_sub (integrable_snd_1 x y) (integrable_fst_joint_measure x y), ← eq_integral_fst, ← integral_snd_eq]
    linarith
  have he := (integral_eq_zero_iff_of_nonneg_ae hle hi).1 h0
  rw [← map_fst_joint_measure x y, ← coupling_snd_marginal x y]
  exact Measure.map_congr (he.mono fun p hp => by simpa [sub_eq_zero, eq_comm] using hp)

theorem convolution_step_le {x y z : Mri_100 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) (c : ℝ) :
    (x ⊞₂ y).step c ≤ z.step c := by
  rw [sum_step_eq_finset_sup, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem theta_level_eq_map_add {x y z : Mri_100 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.mul_volume_ball_le_lintegral_of_circle_average ≤ x.mul_volume_ball_le_lintegral_of_circle_average + y.mul_volume_ball_le_lintegral_of_circle_average) : z.exists_computable_theta_level = (theta_add_two_smul x y).map fun p => p.1 + p.2 := by
  rw [← theta_level_add_eq_map]
  exact (theta_level_eq_2 (convolution_step_le h) (by rwa [filtration_sum_projection])).symm

end Mri_100
end Ari_102
