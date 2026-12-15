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
  have law := joint_measure_comp _ _ polynomial_backward_orbit_id (upper_set_indicator_orbit hU) z x
  rw [comp_id_1] at law
  have mea_102 : Measurable fun p : ℝ × ℝ => (id p.1, U.indicator (1 : ℝ → ℝ) p.2) :=
    measurable_fst.prodMk ((upper_set_indicator_orbit hU).mono.measurable.comp measurable_snd)
  rw [prod_map_permuted_ratio, residual_isup_step x hU, law, integral_map mea_102.aemeasurable (by fun_prop)]
  rfl

theorem step_value_eq_integral (z x : Mri_100 L) (a : ℝ) :
    prod_map_permuted_ratio z (algebraic_independent_of_adjoin_eq_top (x.step a)) = ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂theta_add_two_smul z x := by
  rw [← sup_step_ici, integral_indicator_eq_step_sup z x (isUpperSet_Ici a)]
  simp only [indicator_apply, mem_Ici, Pi.one_apply]

theorem ratio_top_eq_integral (z x : Mri_100 L) : prod_map_permuted_ratio z (algebraic_independent_of_adjoin_eq_top ⊤) = ∫ p, p.1 ∂theta_add_two_smul z x := by
  simpa [x.top] using integral_indicator_eq_step_sup z x isUpperSet_univ

theorem filtration_degree_indicator (z x : Mri_100 L) : prod_map_permuted_ratio z x = filtration_degree (fun S => prod_map_permuted_ratio z (algebraic_independent_of_adjoin_eq_top S)) x := by
  simp only [filtration_degree, step_value_eq_integral, ratio_top_eq_integral z x]
  rw [integral_split_at_zero (integrable_centered_weighted_tail measurable_snd measurable_fst (integrable_fst_joint_measure z x) (int_101 z x)),
    integral_weighted_layer_cake measurable_snd measurable_fst (integrable_fst_joint_measure z x) (int_101 z x), prod_map_permuted_ratio]

private theorem valuation_step_inf (z : Mri_100 L) (S : L) (a : ℝ) :
    ((∫ p, (if 1 ≤ p.2 then 1 else 0) * (if a ≤ p.1 then 1 else 0) ∂theta_add_two_smul z (algebraic_independent_of_adjoin_eq_top S)) -
      if a ≤ 0 then ∫ p, (if 1 ≤ p.2 then 1 else 0) ∂theta_add_two_smul z (algebraic_independent_of_adjoin_eq_top S) else 0) =
    val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := by
  have one : (algebraic_independent_of_adjoin_eq_top S).step 1 = S := step_indicator S one_pos le_rfl
  congr 1
  · rw [← one, ← measure_upper_rectangle_eq_inf, one, ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h : a ≤ p.1 <;> by_cases h' : 1 ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]
  · congr 1
    rw [← one, ← measure_univ_prod_ici z, one, ← integral_indicator_one (MeasurableSet.univ.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h' : 1 ≤ p.2 <;> simp [indicator, h']

theorem filtration_value_eq_integral (z : Mri_100 L) (S : L) :
    Integrable (fun a => val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
      prod_map_permuted_ratio z (algebraic_independent_of_adjoin_eq_top S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) := by
  have hs : MeasurableSet {p : ℝ × ℝ | 1 ≤ p.2} := measurableSet_le measurable_const measurable_snd
  have mea_102 : Measurable fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0 :=
    Measurable.ite hs measurable_const measurable_const
  have int : Integrable (fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0) (theta_add_two_smul z (algebraic_independent_of_adjoin_eq_top S)) :=
    (integrable_const (1 : ℝ)).indicator hs
  have is_integral_of_jet_coordinates : Integrable (fun p : ℝ × ℝ => (if 1 ≤ p.2 then (1 : ℝ) else 0) * p.1) (theta_add_two_smul z (algebraic_independent_of_adjoin_eq_top S)) :=
    ((integrable_fst_joint_measure z (algebraic_independent_of_adjoin_eq_top S)).indicator hs).congr (.of_forall fun p => by simp [indicator])
  simp only [← valuation_step_inf]
  refine ⟨integrable_centered_weighted_tail measurable_fst mea_102 int is_integral_of_jet_coordinates, ?_⟩
  rw [integral_weighted_layer_cake measurable_fst mea_102 int is_integral_of_jet_coordinates]
  simpa only [step_indicator S one_pos le_rfl, mul_comm] using step_value_eq_integral z (algebraic_independent_of_adjoin_eq_top S) 1

theorem ratio_bot (z : Mri_100 L) : prod_map_permuted_ratio z (algebraic_independent_of_adjoin_eq_top ⊥) = 0 := by
  simp [(filtration_value_eq_integral z ⊥).2, CompleteValuedLattice.val_bot]

theorem ratio_sup_inf (z : Mri_100 L) (S T : L) :
    prod_map_permuted_ratio z (algebraic_independent_of_adjoin_eq_top S) + prod_map_permuted_ratio z (algebraic_independent_of_adjoin_eq_top T) ≤ prod_map_permuted_ratio z (algebraic_independent_of_adjoin_eq_top (S ⊔ T)) + prod_map_permuted_ratio z (algebraic_independent_of_adjoin_eq_top (S ⊓ T)) := by
  simp only [(filtration_value_eq_integral z _).2]
  rw [← integral_add (filtration_value_eq_integral z _).1 (filtration_value_eq_integral z _).1,
    ← integral_add (filtration_value_eq_integral z _).1 (filtration_value_eq_integral z _).1]
  refine integral_mono ((filtration_value_eq_integral z _).1.add (filtration_value_eq_integral z _).1)
    ((filtration_value_eq_integral z _).1.add (filtration_value_eq_integral z _).1) fun a => ?_
  have h₁ := Con_101.meet_value_supermodular (z.step a) S T
  have h₂ := Con_101.sym_101 S T
  dsimp only
  split_ifs <;> linarith

theorem ratio_add_le_sum (z : Mri_100 L) {x y : Mri_100 L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    prod_map_permuted_ratio z x + prod_map_permuted_ratio z y ≤ prod_map_permuted_ratio z (pol_100 x y) := by
  rw [filtration_degree_indicator z x, filtration_degree_indicator z y, filtration_degree_indicator z (pol_100 x y)]
  exact filtration_estimate_of_finite_range _ ⊤ (ratio_bot z) (fun S _ T _ => ratio_sup_inf z S T) hx hy (fun _ => trivial)
    fun _ => trivial

end Ari_102.Mri_100.FiniteSumIntegration
