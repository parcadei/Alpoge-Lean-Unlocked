module

public import P.ProjectiveImageCriterion_M17294
import P.ValMono_M81603

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace Ari_102.FiniteConfigurations.WeightedPrimeFamily
universe u

variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {I : Finset N} {x : configuration_space N}

private theorem residue_bound_nonneg (I : Finset N) (Y : RelationTerm N) : 0 ≤ exists_uniform_residue_bound I Y :=
  Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) (by exact_mod_cast Finset.dens_le_one))

private theorem configuration_pairing_nonnegative (I : Finset N) (x : configuration_space N) : 0 ≤ configuration_space.pairing_eq_weighted_sum I x x :=
  intervalIntegral.integral_nonneg (residue_bound_nonneg _ _) fun _ _ => mul_self_nonneg _

omit [DecidableEq N] in
private theorem agree_on_finset_refl (h : x.FiniteLeftContinuousFiltration I) : configuration_space.agree_on_finset I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun e => sup_le_sup_right (h.mono e) _) fun e => sup_le_sup_right (h.mono e) _⟩

theorem finite_filtration_action_eq_zero {K : Type} [Field K] {M : Fin_101.{u} K} {Q : configuration_space N → Prop} {F : configuration_space N → M.F}
    (h : configuration_function_condition Q F) (hx : Q x) (hI : x.FiniteLeftContinuousFiltration I) : (F x).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  set p := √(configuration_space.pairing_eq_weighted_sum I x x)
  have sq : p ^ 2 = configuration_space.pairing_eq_weighted_sum I x x := Real.sq_sqrt (configuration_pairing_nonnegative I x)
  have law : (F x).exists_computable_theta_level = (gaussianReal 0 1).map fun z => p * z := Mri_100.mee_100 _ fun a => by
    have corner := h I x x hx hx (agree_on_finset_refl hI) p p 0 sq (by rw [← sq, pow_two]) (by simp [sq]) a a
    have exists_hermitian_quadratic_potential : {z : ℝ × ℝ | a ≤ p * z.1 ∧ a ≤ p * z.1 + 0 * z.2} = {z | a ≤ p * z} ×ˢ Set.univ := by
      ext
      simp
    rw [inf_idem, local_factor, exists_hermitian_quadratic_potential, measureReal_prod_prod, probReal_univ, mul_one] at corner
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, Fin_101.val_eq_ratio_multiplier, corner]
    rfl
  rw [Mri_100.mul_volume_ball_le_lintegral_of_circle_average, law, integral_map (by fun_prop) (by fun_prop), integral_const_mul, integral_id_gaussianReal, mul_zero]

end Ari_102.FiniteConfigurations.WeightedPrimeFamily
