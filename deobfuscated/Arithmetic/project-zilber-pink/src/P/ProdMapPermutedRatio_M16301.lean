module

public import P.PolynomialBackwardOrbitId_M48127
public import P.FiltrationEstimateOfFiniteRange_M16947
public import P.ValLeVal_M50206

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Mri_100.FiniteSumIntegration
variable {L : Type*} [CompleteValuedLattice L]

def prod_map_permuted_ratio (x y : Mri_100 L) : ℝ := ∫ p, p.1 * p.2 ∂theta_add_two_smul x y

private theorem integrable_fst_joint_measure (x y : Mri_100 L) : Integrable (fun p : ℝ × ℝ => p.1) (theta_add_two_smul x y) :=
  (fst_mem_lp_two x y).integrable one_le_two

private theorem int_101 (x y : Mri_100 L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (theta_add_two_smul x y) :=
  (fst_mem_lp_two x y).integrable_mul (mem_lp_snd x y)

theorem integral_indicator_eq_step_sup (z x : Mri_100 L) {U : Set ℝ} (hU : IsUpperSet U) :
    prod_map_permuted_ratio z (algebraic_independent_of_adjoin_eq_top (⨆ b ∈ U, x.step b)) = ∫ p, p.1 * U.indicator 1 p.2 ∂theta_add_two_smul z x := by
  have h := joint_measure_comp id (U.indicator 1) polynomial_backward_orbit_id (upper_set_indicator_orbit hU) z x
  rw [comp_id_1] at h
  rw [residual_isup_step x hU, prod_map_permuted_ratio, h, integral_map]
  · rfl
  · exact (measurable_fst.prodMk
      ((upper_set_indicator_orbit hU).mono.measurable.comp measurable_snd)).aemeasurable
  · fun_prop

theorem step_value_eq_integral (z x : Mri_100 L) (a : ℝ) :
    prod_map_permuted_ratio z (algebraic_independent_of_adjoin_eq_top (x.step a)) = ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂theta_add_two_smul z x := by
  rw [← sup_step_ici, integral_indicator_eq_step_sup z x (isUpperSet_Ici a)]
  simp [indicator_apply]

theorem ratio_top_eq_integral (z x : Mri_100 L) : prod_map_permuted_ratio z (algebraic_independent_of_adjoin_eq_top ⊤) = ∫ p, p.1 ∂theta_add_two_smul z x := by
  simpa [x.top] using integral_indicator_eq_step_sup z x isUpperSet_univ

theorem filtration_degree_indicator (z x : Mri_100 L) : prod_map_permuted_ratio z x = filtration_degree (fun S => prod_map_permuted_ratio z (algebraic_independent_of_adjoin_eq_top S)) x := by
  simp only [filtration_degree, step_value_eq_integral]
  rw [ratio_top_eq_integral z x, integral_split_at_zero (integrable_centered_weighted_tail measurable_snd measurable_fst
      (integrable_fst_joint_measure z x) (int_101 z x)),
    integral_weighted_layer_cake measurable_snd measurable_fst (integrable_fst_joint_measure z x) (int_101 z x)]
  rfl

theorem filtration_value_eq_integral (z : Mri_100 L) (S : L) :
    Integrable (fun a => val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
      prod_map_permuted_ratio z (algebraic_independent_of_adjoin_eq_top S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) := by
  have hs : MeasurableSet ((univ : Set ℝ) ×ˢ Ici (1 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ici
  set g : ℝ × ℝ → ℝ := (univ ×ˢ Ici 1).indicator 1
  have exists_congruent_lift_of_small_coordinates : Measurable g := measurable_one.indicator hs
  have gi : Integrable g (theta_add_two_smul z (algebraic_independent_of_adjoin_eq_top S)) := (integrable_const 1).indicator hs
  have h_integrable_68 : Integrable (fun p => g p * p.1) (theta_add_two_smul z (algebraic_independent_of_adjoin_eq_top S)) :=
    ((integrable_fst_joint_measure z (algebraic_independent_of_adjoin_eq_top S)).indicator hs).congr
      (ae_of_all _ fun p => by simp [g, indicator_apply])
  have hS : (algebraic_independent_of_adjoin_eq_top S).step 1 = S := step_indicator S one_pos le_rfl
  have key (a : ℝ) : ((∫ p, g p * (if a ≤ p.1 then 1 else 0) ∂theta_add_two_smul z (algebraic_independent_of_adjoin_eq_top S)) -
      if a ≤ 0 then ∫ p, g p ∂theta_add_two_smul z (algebraic_independent_of_adjoin_eq_top S) else 0) =
      val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := by
    have e1 : (fun p => g p * if a ≤ p.1 then 1 else 0) = (Ici a ×ˢ Ici (1 : ℝ)).indicator 1 := by
      ext p
      simp only [g, indicator_apply, mem_prod, mem_univ, mem_Ici, Pi.one_apply]
      split_ifs <;> simp_all
    rw [e1, integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici),
      integral_indicator_one hs, measure_upper_rectangle_eq_inf, measure_univ_prod_ici, hS]
  refine ⟨(integrable_centered_weighted_tail measurable_fst exists_congruent_lift_of_small_coordinates gi h_integrable_68).congr (ae_of_all _ key), ?_⟩
  have h := step_value_eq_integral z (algebraic_independent_of_adjoin_eq_top S) 1
  rw [hS] at h
  rw [h, ← integral_congr_ae (ae_of_all _ key), integral_weighted_layer_cake measurable_fst exists_congruent_lift_of_small_coordinates gi h_integrable_68]
  simp [g, indicator_apply, mul_comm]

theorem ratio_bot (z : Mri_100 L) : prod_map_permuted_ratio z (algebraic_independent_of_adjoin_eq_top ⊥) = 0 := by
  simp [(filtration_value_eq_integral z ⊥).2, CompleteValuedLattice.val_bot]

theorem ratio_sup_inf (z : Mri_100 L) (S T : L) :
    prod_map_permuted_ratio z (algebraic_independent_of_adjoin_eq_top S) + prod_map_permuted_ratio z (algebraic_independent_of_adjoin_eq_top T) ≤ prod_map_permuted_ratio z (algebraic_independent_of_adjoin_eq_top (S ⊔ T)) + prod_map_permuted_ratio z (algebraic_independent_of_adjoin_eq_top (S ⊓ T)) := by
  obtain ⟨ist_101, h1⟩ := filtration_value_eq_integral z S
  obtain ⟨ite_101, h2⟩ := filtration_value_eq_integral z T
  obtain ⟨ite_102, h3⟩ := filtration_value_eq_integral z (S ⊔ T)
  obtain ⟨fou_104, h4⟩ := filtration_value_eq_integral z (S ⊓ T)
  rw [h1, h2, h3, h4, ← integral_add ist_101 ite_101, ← integral_add ite_102 fou_104]
  refine integral_mono (ist_101.add ite_101) (ite_102.add fou_104) fun a => ?_
  have shifted_commutator_sandwich_eq_zero := Con_101.meet_value_supermodular (z.step a) S T
  have mul_106 := Con_101.sym_101 S T
  dsimp only
  split_ifs <;> linarith

theorem ratio_add_le_sum (z : Mri_100 L) {x y : Mri_100 L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) :
    prod_map_permuted_ratio z x + prod_map_permuted_ratio z y ≤ prod_map_permuted_ratio z (pol_100 x y) := by
  rw [filtration_degree_indicator z x, filtration_degree_indicator z y, filtration_degree_indicator z (pol_100 x y)]
  exact filtration_estimate_of_finite_range _ ⊤ (ratio_bot z) (fun a _ b _ => ratio_sup_inf z a b) hx hy
    (fun _ => Sublattice.mem_top _) (fun _ => Sublattice.mem_top _)

end Ari_102.Mri_100.FiniteSumIntegration
