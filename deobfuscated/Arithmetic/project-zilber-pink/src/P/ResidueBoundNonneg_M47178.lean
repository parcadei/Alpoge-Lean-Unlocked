module

public import P.ProjectiveImageCriterion_M17294
import P.ValMono_M81603

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace Ari_102.FiniteConfigurations.WeightedPrimeFamily
universe u

variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {I : Finset N} {x : configuration_space N}

private theorem residue_bound_nonneg (I : Finset N) (Y : RelationTerm N) : 0 ≤ exists_uniform_residue_bound I Y := by
  unfold exists_uniform_residue_bound
  refine Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) ?_)
  exact_mod_cast Finset.dens_le_one

private theorem configuration_pairing_nonnegative (I : Finset N) (x : configuration_space N) :
    0 ≤ configuration_space.pairing_eq_weighted_sum I x x :=
  intervalIntegral.integral_nonneg (residue_bound_nonneg I _) fun _ _ => mul_self_nonneg _

omit [DecidableEq N] in
private theorem agree_on_finset_refl (h : x.FiniteLeftContinuousFiltration I) : configuration_space.agree_on_finset I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun st => sup_le_sup_right (h.mono st) _)
    fun residue_approximation_of_discrete_norm => sup_le_sup_right (h.mono residue_approximation_of_discrete_norm) _⟩

theorem finite_filtration_action_eq_zero {K : Type} [Field K] {M : Fin_101.{u} K} {Q : configuration_space N → Prop}
    {F : configuration_space N → M.F}
    (h : configuration_function_condition Q F) (hx : Q x) (hI : x.FiniteLeftContinuousFiltration I) : (F x).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  set p := √(configuration_space.pairing_eq_weighted_sum I x x)
  have hp : p ^ 2 = configuration_space.pairing_eq_weighted_sum I x x := Real.sq_sqrt (configuration_pairing_nonnegative I x)
  have hc := h I x x hx hx (agree_on_finset_refl hI) p p 0 hp (by rw [← sq, hp]) (by simpa using hp)
  have h_loc_11455 : (F x).exists_computable_theta_level = (gaussianReal 0 1).map (p * ·) := by
    refine Mri_100.mee_100 _ fun a => ?_
    have e := hc a a
    rw [inf_idem] at e
    have hs : {z : ℝ × ℝ | a ≤ p * z.1 ∧ a ≤ p * z.1 + 0 * z.2} =
        ((p * ·) ⁻¹' Set.Ici a) ×ˢ Set.univ := by
      ext; simp
    rw [Fin_101.val_eq_ratio_multiplier, e, local_factor, hs, measureReal_prod_prod,
      map_measureReal_apply (measurable_const_mul p) measurableSet_Ici]
    simp
  rw [Mri_100.mul_volume_ball_le_lintegral_of_circle_average, h_loc_11455, gaussianReal_map_const_mul, integral_id_gaussianReal, mul_zero]

end Ari_102.FiniteConfigurations.WeightedPrimeFamily
