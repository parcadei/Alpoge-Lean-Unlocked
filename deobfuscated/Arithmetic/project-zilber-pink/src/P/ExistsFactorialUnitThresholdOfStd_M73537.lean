module

public import P.ReduceLieEquationsNeZero_M05610
public import P.CoordinateFunctionalCondition_M47848

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (small_range_sequence_add_left)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis _root_.Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1

open MetricCone Had_100 Module

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {G : ReductionCompatible W j}
  (T : MeasureUltralimitData (fiber_subobject_action W j) (lifting_coefficient_condition G))

def residue_subspace_element (AnalyticParametrization : Submodule (ZMod p) (finite_coordinate_space p)) : T.N.F := T.low (projective_reduction_family G AnalyticParametrization)

def exists_factorial_unit_threshold_of_std (d₀ : ℕ) (AnalyticParametrization : Submodule (ZMod p) (finite_coordinate_space p)) : T.N.F := T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (projective_reduction_family G AnalyticParametrization d₀)

def common_measure_element (D : CommonMeasureFamily W) (η l : ℝ) (d₀ : ℕ) : T.N.F := T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (fiber_measure_element D η l (1 : fib_100 p j) d₀)

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
  {AnalyticParametrization h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)} {d₀ : ℕ}

include h hG

private theorem eventually_weighted_matrix_condition (d₀ : ℕ) :
    ∀ᶠ d in atTop, Mri_100.weighted_witt_matrix_condition (reduction_coefficient G d₀) (fiber_measure_element D η l (1 : fib_100 p j) d₀) (lifting_coefficient_condition G d) := by
  filter_upwards [eventually_ge_atTop d₀] with d hd
  simpa only [residue_set_bot h hG] using weighted_matrix_of_scale_le h hG (AnalyticParametrization := ⊥) bot_le hd

theorem common_measure_element_compatible (d₀ : ℕ) : Mri_100.compatible_ring_filtrations (exists_factorial_unit_threshold_of_std T d₀ (period_map_absolute_value_bound p d₀)) (common_measure_element T D η l d₀) :=
  (T.weighted_matrix_condition_transfer_2 (compatible_of_generated_action h hG (generated_function_algebra_one d₀)).1 (eventually_weighted_matrix_condition h hG d₀)).1

theorem factorial_threshold_bound (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) :
    Mri_100.weighted_witt_matrix_condition (exists_factorial_unit_threshold_of_std T d₀ (period_map_absolute_value_bound p d₀)) (common_measure_element T D η l d₀) (exists_factorial_unit_threshold_of_std T d₀ AnalyticParametrization) :=
  (T.weighted_matrix_condition_transfer_2 (compatible_of_generated_action h hG (generated_function_algebra_one d₀)).1 (eventually_weighted_matrix_condition h hG d₀)).2.1 _ (weighted_matrix_of_scale_le h hG hB le_rfl)

theorem common_measure_residue_comparison (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) :
    Mri_100.weighted_witt_matrix_condition (exists_factorial_unit_threshold_of_std T d₀ (period_map_absolute_value_bound p d₀)) (common_measure_element T D η l d₀) (residue_subspace_element T AnalyticParametrization) := by
  refine (T.weighted_matrix_condition_transfer_2 (compatible_of_generated_action h hG (generated_function_algebra_one d₀)).1 (eventually_weighted_matrix_condition h hG d₀)).2.2 _ (small_range_of_absolute_value_bound h hG hB) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact weighted_matrix_of_scale_le h hG hB hd

theorem valuation_transfer_eq_sum (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) :
    T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (projective_reduction_family G AnalyticParametrization d₀ ⊞₂ fiber_measure_element D η l (1 : fib_100 p j) d₀) = exists_factorial_unit_threshold_of_std T d₀ AnalyticParametrization ⊞₂ common_measure_element T D η l d₀ := by
  refine (T.transfer_dist_and_add_of_eventually_additive ?_).2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  simpa only [residue_set_bot h hG] using reduction_pairing_stable h hG (AnalyticParametrization := ⊥) bot_le hB hd

theorem filtration_eq_kernel_add_tail {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0) :
    T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (chart_measure_element D η l G φ) = exists_factorial_unit_threshold_of_std T d₀ (LinearMap.ker φ ⊓ period_map_absolute_value_bound p d₀) ⊞₂ common_measure_element T D η l d₀ := by
  rw [chart_measure_eq_of_tail_zero h hG hφ hd]
  exact valuation_transfer_eq_sum T h hG inf_le_right

theorem residue_element_bot : residue_subspace_element T ⊥ = 0 := by
  rw [residue_subspace_element, show projective_reduction_family G ⊥ = lifting_coefficient_condition G from funext fun _ => residue_set_bot h hG]
  exact T.low_eq_zero

theorem residue_projection_zero (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) : (residue_subspace_element T AnalyticParametrization).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  refine T.low_coloring_eq (small_range_of_absolute_value_bound h hG hB) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have h0 := (matrix_form_nonneg_of_bound h hG (AnalyticParametrization := ⊥) (d := d) bot_le).1; rw [residue_set_bot h hG] at h0
  rw [(matrix_form_nonneg_of_bound h hG (hB.trans (absolute_value_bound_mono hd))).1.mul_volume_ball_le_lintegral_of_circle_average, h0.mul_volume_ball_le_lintegral_of_circle_average, sub_zero]

theorem residue_distance_sq_eq_comparison (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) :
    dist (residue_subspace_element T AnalyticParametrization) (residue_subspace_element T h_arg_12193) ^ 2 = subspace_comparison AnalyticParametrization h_arg_12193 := by
  rw [residue_subspace_element, residue_subspace_element, T.dist_low_eq_of_constant_dist (small_range_of_absolute_value_bound h hG hB) (small_range_of_absolute_value_bound h hG hB') (r := √(subspace_comparison AnalyticParametrization h_arg_12193)) ?_,
    Real.sq_sqrt (subspace_comparison_nonneg_1 hB hB')]
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have hm := absolute_value_bound_mono (p := p) hd
  exact ⟨lifting_pairing_bound h hG (hB.trans hm) (hB'.trans hm), pairing_eq_sqrt_comparison h hG (hB.trans hm) (hB'.trans hm)⟩

theorem residue_bilinear_form_zero (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) (geometric_reduction_of_scalar_tower : AnalyticParametrization ⊓ h_arg_12193 = ⊥) :
    matrix_family_bilinear_form (residue_subspace_element T AnalyticParametrization) (residue_subspace_element T h_arg_12193) = 0 := by
  have hn : ∀ {B}, B ≤ period_map_absolute_value_bound p d₀ → isi_100 (residue_subspace_element T B) ^ 2 = subspace_comparison B ⊥ := fun hB => by
    rw [isi_100, ← residue_element_bot T h hG]; exact residue_distance_sq_eq_comparison T h hG hB bot_le
  unfold matrix_family_bilinear_form
  rw [hn hB, hn hB', residue_distance_sq_eq_comparison T h hG hB hB']
  simp only [subspace_comparison]
  rw [inf_bot_eq, inf_bot_eq, geometric_reduction_of_scalar_tower, finrank_bot]
  push_cast; ring

theorem residue_add_eq_sup (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) (geometric_reduction_of_scalar_tower : AnalyticParametrization ⊓ h_arg_12193 = ⊥) :
    residue_subspace_element T AnalyticParametrization ⊞₂ residue_subspace_element T h_arg_12193 = residue_subspace_element T (AnalyticParametrization ⊔ h_arg_12193) := by
  refine T.low_add_of_eventual_decomposition (small_range_of_absolute_value_bound h hG hB) (small_range_of_absolute_value_bound h hG hB') (small_range_of_absolute_value_bound h hG (sup_le hB hB')) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have hm := absolute_value_bound_mono (p := p) hd
  exact ⟨lifting_pairing_bound h hG (hB.trans hm) (hB'.trans hm),
    (exists_compatible_lifting h hG (hB.trans hm) (hB'.trans hm) geometric_reduction_of_scalar_tower le_rfl).1⟩

theorem threshold_sup_eq (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) (geometric_reduction_of_scalar_tower : AnalyticParametrization ⊓ h_arg_12193 = ⊥) :
    residue_subspace_element T AnalyticParametrization ⊞₂ exists_factorial_unit_threshold_of_std T d₀ h_arg_12193 = exists_factorial_unit_threshold_of_std T d₀ (AnalyticParametrization ⊔ h_arg_12193) := by
  have e : ∀ᶠ d in atTop, projective_reduction_family G AnalyticParametrization d ⊞₂ projective_reduction_family G h_arg_12193 d₀ = projective_reduction_family G (AnalyticParametrization ⊔ h_arg_12193) d₀ ⊞₂ lifting_coefficient_condition G d := by
    filter_upwards [eventually_ge_atTop d₀] with d hd
    exact (exists_compatible_lifting h hG hB hB' geometric_reduction_of_scalar_tower hd).1
  have ha := (small_range_sequence_add_left (lifting_coefficient_condition G) (projective_reduction_family G (AnalyticParametrization ⊔ h_arg_12193) d₀)).congr (e.mono fun _ h => h.symm)
  rw [residue_subspace_element, exists_factorial_unit_threshold_of_std, T.low_add_constant (small_range_of_absolute_value_bound h hG hB) ha ?_, T.low_congr_eventually ha e, ← T.height_bound_homogeneous_triple]
  · rfl
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact (exists_compatible_lifting h hG hB hB' geometric_reduction_of_scalar_tower hd).2

theorem threshold_common_measure_bound (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) (geometric_reduction_of_scalar_tower : AnalyticParametrization ⊓ h_arg_12193 = ⊥)
    (sup : AnalyticParametrization ⊔ h_arg_12193 = period_map_absolute_value_bound p d₀) : Mri_100.compatible_ring_filtrations (residue_subspace_element T AnalyticParametrization) (exists_factorial_unit_threshold_of_std T d₀ h_arg_12193 ⊞₂ common_measure_element T D η l d₀) := by
  have o := common_measure_element_compatible T h hG d₀; show _ ⊞₂ _ = 0
  rw [← o.symm.independent_sum_assoc (common_measure_residue_comparison T h hG hB).symm (factorial_threshold_bound T h hG hB').symm,
    threshold_sup_eq T h hG hB hB' geometric_reduction_of_scalar_tower, sup]
  exact o

theorem threshold_common_measure_comparison (hB : AnalyticParametrization ≤ h_arg_12193) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) :
    0 ≤ matrix_family_bilinear_form (residue_subspace_element T AnalyticParametrization) (exists_factorial_unit_threshold_of_std T d₀ h_arg_12193 ⊞₂ common_measure_element T D η l d₀) := by
  rw [← valuation_transfer_eq_sum T h hG hB']
  refine T.adjoint_linear_form_identity (small_range_of_absolute_value_bound h hG (hB.trans hB')) _ ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  rw [pairing_add_fiber_eq_zero h hG hB hB' hd, ← residue_set_bot h hG, pairing_add_fiber_eq_zero h hG bot_le hB' hd, sub_zero]

theorem translated_distance_sq_eq_comparison (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) :
    dist (exists_factorial_unit_threshold_of_std T d₀ AnalyticParametrization ⊞₂ common_measure_element T D η l d₀) (exists_factorial_unit_threshold_of_std T d₀ h_arg_12193 ⊞₂ common_measure_element T D η l d₀) ^ 2 = subspace_comparison AnalyticParametrization h_arg_12193 := by
  rw [(common_measure_element_compatible T h hG d₀).symm.dist_translate_scaled_sum (factorial_threshold_bound T h hG hB).symm (factorial_threshold_bound T h hG hB').symm,
    exists_factorial_unit_threshold_of_std, exists_factorial_unit_threshold_of_std, (T.transfer_dist_and_add_of_eventually_additive (u := projective_reduction_family G AnalyticParametrization d₀) (u' := projective_reduction_family G h_arg_12193 d₀) ?_).1, pairing_eq_sqrt_comparison h hG hB hB',
    Real.sq_sqrt (subspace_comparison_nonneg_1 hB hB')]
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact bilinear_lifting_estimate h hG hB hB' hd

theorem bilinear_form_average_bound (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) (sup : AnalyticParametrization ⊔ h_arg_12193 = period_map_absolute_value_bound p d₀) :
    matrix_family_bilinear_form (exists_factorial_unit_threshold_of_std T d₀ AnalyticParametrization ⊞₂ common_measure_element T D η l d₀) (exists_factorial_unit_threshold_of_std T d₀ h_arg_12193 ⊞₂ common_measure_element T D η l d₀) = 0 := by
  have o := common_measure_element_compatible T h hG d₀
  have hn : ∀ {B}, B ≤ period_map_absolute_value_bound p d₀ → isi_100 (exists_factorial_unit_threshold_of_std T d₀ B ⊞₂ common_measure_element T D η l d₀) ^ 2 = subspace_comparison B (period_map_absolute_value_bound p d₀) :=
    fun hB => by
      rw [isi_100, ← show exists_factorial_unit_threshold_of_std T d₀ (period_map_absolute_value_bound p d₀) ⊞₂ common_measure_element T D η l d₀ = 0 from o]
      exact translated_distance_sq_eq_comparison T h hG hB le_rfl
  unfold matrix_family_bilinear_form
  rw [hn hB, hn hB', translated_distance_sq_eq_comparison T h hG hB hB']
  have := Submodule.finiteDimensional_of_le hB; have := Submodule.finiteDimensional_of_le hB'
  have e := Submodule.finrank_sup_add_finrank_inf_eq AnalyticParametrization h_arg_12193
  rw [sup] at e
  simp only [subspace_comparison]
  rw [inf_eq_left.2 hB, inf_eq_left.2 hB']
  have e' : (finrank (ZMod p) (period_map_absolute_value_bound p d₀) : ℝ) +
      finrank (ZMod p) (AnalyticParametrization ⊓ h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)) =
    finrank (ZMod p) AnalyticParametrization + finrank (ZMod p) h_arg_12193 := by exact_mod_cast e
  linear_combination (Real.log p) * e'

theorem projective_reduction_sup (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) :
    (exists_factorial_unit_threshold_of_std T d₀ AnalyticParametrization ⊞₂ common_measure_element T D η l d₀) ⊞₂ (exists_factorial_unit_threshold_of_std T d₀ h_arg_12193 ⊞₂ common_measure_element T D η l d₀) =
      T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (projective_reduction_family G (AnalyticParametrization ⊔ h_arg_12193) d₀ ⊞₂ projective_reduction_family G (AnalyticParametrization ⊓ h_arg_12193) d₀) ⊞₂ common_measure_element T D η l d₀ ⊞₂
        common_measure_element T D η l d₀ := by
  have o := (common_measure_element_compatible T h hG d₀).symm
  have kX := (factorial_threshold_bound T h hG hB).symm; have kY := (factorial_threshold_bound T h hG hB').symm
  have e : exists_factorial_unit_threshold_of_std T d₀ h_arg_12193 ⊞₂ exists_factorial_unit_threshold_of_std T d₀ AnalyticParametrization = T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (projective_reduction_family G (AnalyticParametrization ⊔ h_arg_12193) d₀ ⊞₂ projective_reduction_family G (AnalyticParametrization ⊓ h_arg_12193) d₀) := by
    rw [binary_sum_comm, ← (bilinear_form_eq_intersection_formula h hG hB hB').2]
    refine ((T.transfer_dist_and_add_of_eventually_additive ?_).2).symm
    filter_upwards [eventually_ge_atTop d₀] with d hd
    exact bilinear_lifting_estimate h hG hB hB' hd
  rw [← o.independent_sum_assoc (o.weighted_matrix_condition_add_2 kX o.weighted_matrix_condition_self) kY,
    binary_sum_comm (exists_factorial_unit_threshold_of_std T d₀ AnalyticParametrization ⊞₂ common_measure_element T D η l d₀) (exists_factorial_unit_threshold_of_std T d₀ h_arg_12193), ← o.independent_sum_assoc kY kX, e]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1
