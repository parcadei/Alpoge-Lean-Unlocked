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
  have null : ∀ a : ℚ, ∀ᵐ p ∂theta_add_two_smul x y, p ∉ Ici (a : ℝ) ×ˢ univ \ Ici (a : ℝ) ×ˢ Ici (a : ℝ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      real_ici_prod_univ, measure_upper_rectangle_eq_inf, inf_eq_left.2 (h _), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge hmem.2⟩

theorem theta_level_eq_2 {x y : Mri_100 L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.mul_volume_ball_le_lintegral_of_circle_average ≤ x.mul_volume_ball_le_lintegral_of_circle_average) : x.exists_computable_theta_level = y.exists_computable_theta_level := by
  have eq : (fun p : ℝ × ℝ => p.1) =ᵐ[theta_add_two_smul x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (integrable_fst_joint_measure x y) (integrable_snd_1 x y) (joint_measure_ae_le h)]
    refine le_antisymm (integral_mono_ae (integrable_fst_joint_measure x y) (integrable_snd_1 x y) (joint_measure_ae_le h)) ?_
    rwa [← eq_integral_fst, ← integral_snd_eq]
  rw [← map_fst_joint_measure x y, ← coupling_snd_marginal x y]
  exact Measure.map_congr eq

theorem convolution_step_le {x y z : Mri_100 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) (c : ℝ) :
    (x ⊞₂ y).step c ≤ z.step c := by
  rw [sum_step_eq_finset_sup, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem theta_level_eq_map_add {x y z : Mri_100 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.mul_volume_ball_le_lintegral_of_circle_average ≤ x.mul_volume_ball_le_lintegral_of_circle_average + y.mul_volume_ball_le_lintegral_of_circle_average) : z.exists_computable_theta_level = (theta_add_two_smul x y).map fun p => p.1 + p.2 := by
  rw [← theta_level_add_eq_map, theta_level_eq_2 (convolution_step_le h) (by rwa [filtration_sum_projection])]

end Mri_100
end Ari_102
