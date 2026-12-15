module

public import P.ReduceLieEquationsNeZero_M08678
public import P.CoordinateFunctionalCondition_M47848

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1
open MetricCone Had_100 Module
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {G : ReductionCompatible W j} (T : MeasureUltralimitData (fiber_subobject_action W j) (lifting_coefficient_condition G))

def residue_subspace_element (AnalyticParametrization : Submodule (ZMod p) (finite_coordinate_space p)) : T.N.F := T.low (projective_reduction_family G AnalyticParametrization)
def exists_factorial_unit_threshold_of_std (d₀ : ℕ) (AnalyticParametrization : Submodule (ZMod p) (finite_coordinate_space p)) : T.N.F := T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (projective_reduction_family G AnalyticParametrization d₀)
def common_measure_element (D : CommonMeasureFamily W) (η l : ℝ) (d₀ : ℕ) : T.N.F := T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (fiber_measure_element D η l (1 : fib_100 p j) d₀)

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
  {AnalyticParametrization h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)} {d₀ : ℕ}
include h hG

private theorem common_measure_factorial_bound (d₀ : ℕ) : Mri_100.compatible_ring_filtrations (exists_factorial_unit_threshold_of_std T d₀ (period_map_absolute_value_bound p d₀)) (common_measure_element T D η l d₀) ∧
    (∀ u, Mri_100.weighted_witt_matrix_condition (reduction_coefficient G d₀) (fiber_measure_element D η l (1 : fib_100 p j) d₀) u →
      Mri_100.weighted_witt_matrix_condition (exists_factorial_unit_threshold_of_std T d₀ (period_map_absolute_value_bound p d₀)) (common_measure_element T D η l d₀) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u)) ∧
    ∀ x, SmallRangeSequence (lifting_coefficient_condition G) x → (∀ᶠ d in atTop, Mri_100.weighted_witt_matrix_condition (reduction_coefficient G d₀) (fiber_measure_element D η l (1 : fib_100 p j) d₀) (x d)) →
      Mri_100.weighted_witt_matrix_condition (exists_factorial_unit_threshold_of_std T d₀ (period_map_absolute_value_bound p d₀)) (common_measure_element T D η l d₀) (T.low x) :=
  T.weighted_matrix_condition_transfer_2 (compatible_of_generated_action h hG (generated_function_algebra_one d₀)).1 ((eventually_ge_atTop d₀).mono fun _ hd =>
    residue_set_bot h hG ▸ weighted_matrix_of_scale_le h hG bot_le hd)
theorem common_measure_element_compatible (d₀ : ℕ) : Mri_100.compatible_ring_filtrations (exists_factorial_unit_threshold_of_std T d₀ (period_map_absolute_value_bound p d₀)) (common_measure_element T D η l d₀) := (common_measure_factorial_bound T h hG d₀).1
theorem factorial_threshold_bound (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) : Mri_100.weighted_witt_matrix_condition (exists_factorial_unit_threshold_of_std T d₀ (period_map_absolute_value_bound p d₀)) (common_measure_element T D η l d₀) (exists_factorial_unit_threshold_of_std T d₀ AnalyticParametrization) :=
  (common_measure_factorial_bound T h hG d₀).2.1 _ (weighted_matrix_of_scale_le h hG hB le_rfl)
theorem common_measure_residue_comparison (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) : Mri_100.weighted_witt_matrix_condition (exists_factorial_unit_threshold_of_std T d₀ (period_map_absolute_value_bound p d₀)) (common_measure_element T D η l d₀) (residue_subspace_element T AnalyticParametrization) :=
  (common_measure_factorial_bound T h hG d₀).2.2 _ (small_range_of_absolute_value_bound h hG hB) ((eventually_ge_atTop d₀).mono fun _ hd => weighted_matrix_of_scale_le h hG hB hd)
private theorem compatible_pair_of_eval_ne_zero (d₀ : ℕ) : common_measure_element T D η l d₀ ⊞₂ exists_factorial_unit_threshold_of_std T d₀ (period_map_absolute_value_bound p d₀) = 0 := (binary_sum_comm _ _).trans (common_measure_element_compatible T h hG d₀)
private theorem homogeneous_elimination_of_weighted_matrix {x : T.N.F} (k : Mri_100.weighted_witt_matrix_condition (exists_factorial_unit_threshold_of_std T d₀ (period_map_absolute_value_bound p d₀)) (common_measure_element T D η l d₀) x) :
    MetricCone.HomogeneousEliminationData (common_measure_element T D η l d₀) (exists_factorial_unit_threshold_of_std T d₀ (period_map_absolute_value_bound p d₀)) x := MetricCone.HomogeneousEliminationData.symm (((common_measure_element_compatible T h hG d₀).filtration_split_iff _).1 k)

theorem valuation_transfer_eq_sum (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) :
    T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (projective_reduction_family G AnalyticParametrization d₀ ⊞₂ fiber_measure_element D η l (1 : fib_100 p j) d₀) = exists_factorial_unit_threshold_of_std T d₀ AnalyticParametrization ⊞₂ common_measure_element T D η l d₀ :=
  (T.transfer_dist_and_add_of_eventually_additive ((eventually_ge_atTop d₀).mono fun _ hd => residue_set_bot h hG ▸ reduction_pairing_stable h hG bot_le hB hd)).2
theorem filtration_eq_kernel_add_tail {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0) :
    T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (chart_measure_element D η l G φ) = exists_factorial_unit_threshold_of_std T d₀ (LinearMap.ker φ ⊓ period_map_absolute_value_bound p d₀) ⊞₂ common_measure_element T D η l d₀ := by
  rw [chart_measure_eq_of_tail_zero h hG hφ hd, chart_reduction_value, valuation_transfer_eq_sum T h hG inf_le_right]

theorem residue_element_bot : residue_subspace_element T ⊥ = 0 := by
  rw [residue_subspace_element, show projective_reduction_family G ⊥ = lifting_coefficient_condition G from funext fun _ => residue_set_bot h hG, T.low_eq_zero]
theorem residue_projection_zero (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) : (residue_subspace_element T AnalyticParametrization).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
  T.low_coloring_eq (small_range_of_absolute_value_bound h hG hB) ((eventually_ge_atTop d₀).mono fun d hd => by
    rw [← residue_set_bot h hG, (matrix_form_nonneg_of_bound h hG (hB.trans (absolute_value_bound_mono hd))).1.mul_volume_ball_le_lintegral_of_circle_average, (matrix_form_nonneg_of_bound h hG bot_le).1.mul_volume_ball_le_lintegral_of_circle_average, sub_zero])
theorem residue_distance_sq_eq_comparison (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) : dist (residue_subspace_element T AnalyticParametrization) (residue_subspace_element T h_arg_12193) ^ 2 = subspace_comparison AnalyticParametrization h_arg_12193 := by
  rw [residue_subspace_element, residue_subspace_element, T.dist_low_eq_of_constant_dist (small_range_of_absolute_value_bound h hG hB) (small_range_of_absolute_value_bound h hG hB') ((eventually_ge_atTop d₀).mono fun d hd =>
    ⟨lifting_pairing_bound h hG (hB.trans (absolute_value_bound_mono hd)) (hB'.trans (absolute_value_bound_mono hd)),
      pairing_eq_sqrt_comparison h hG (hB.trans (absolute_value_bound_mono hd)) (hB'.trans (absolute_value_bound_mono hd))⟩), Real.sq_sqrt (subspace_comparison_nonneg_1 hB hB')]
theorem residue_bilinear_form_zero (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) (geometric_reduction_of_scalar_tower : AnalyticParametrization ⊓ h_arg_12193 = ⊥) : matrix_family_bilinear_form (residue_subspace_element T AnalyticParametrization) (residue_subspace_element T h_arg_12193) = 0 := by
  rw [matrix_family_bilinear_form, isi_100, isi_100, ← residue_element_bot T h hG, residue_distance_sq_eq_comparison T h hG hB bot_le, residue_distance_sq_eq_comparison T h hG hB' bot_le, residue_distance_sq_eq_comparison T h hG hB hB']
  rw [subspace_comparison, subspace_comparison, subspace_comparison, geometric_reduction_of_scalar_tower, inf_bot_eq, inf_bot_eq, finrank_bot]
  ring
theorem residue_add_eq_sup (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) (geometric_reduction_of_scalar_tower : AnalyticParametrization ⊓ h_arg_12193 = ⊥) :
    residue_subspace_element T AnalyticParametrization ⊞₂ residue_subspace_element T h_arg_12193 = residue_subspace_element T (AnalyticParametrization ⊔ h_arg_12193) :=
  T.low_add_of_eventual_decomposition (small_range_of_absolute_value_bound h hG hB) (small_range_of_absolute_value_bound h hG hB') (small_range_of_absolute_value_bound h hG (sup_le hB hB'))
    ((eventually_ge_atTop d₀).mono fun d hd => ⟨lifting_pairing_bound h hG (hB.trans (absolute_value_bound_mono hd)) (hB'.trans (absolute_value_bound_mono hd)), by
      rw [(bilinear_form_eq_intersection_formula h hG (hB.trans (absolute_value_bound_mono hd)) (hB'.trans (absolute_value_bound_mono hd))).2, geometric_reduction_of_scalar_tower, residue_set_bot h hG]⟩)

theorem threshold_sup_eq (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) (geometric_reduction_of_scalar_tower : AnalyticParametrization ⊓ h_arg_12193 = ⊥) :
    residue_subspace_element T AnalyticParametrization ⊞₂ exists_factorial_unit_threshold_of_std T d₀ h_arg_12193 = exists_factorial_unit_threshold_of_std T d₀ (AnalyticParametrization ⊔ h_arg_12193) := by
  have ev := (eventually_ge_atTop d₀).mono fun d hd => exists_compatible_lifting h hG hB hB' geometric_reduction_of_scalar_tower hd
  have e := ev.mono fun _ hd => hd.1.symm
  rw [residue_subspace_element, exists_factorial_unit_threshold_of_std, T.low_add_constant (small_range_of_absolute_value_bound h hG hB) ((small_range_sequence_add_left _ _).congr e) (ev.mono fun _ hd => hd.2), exists_factorial_unit_threshold_of_std, T.height_bound_homogeneous_triple,
    T.low_congr_eventually (small_range_sequence_add_left _ _) e]
theorem threshold_common_measure_bound (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) (geometric_reduction_of_scalar_tower : AnalyticParametrization ⊓ h_arg_12193 = ⊥) (sup : AnalyticParametrization ⊔ h_arg_12193 = period_map_absolute_value_bound p d₀) :
    Mri_100.compatible_ring_filtrations (residue_subspace_element T AnalyticParametrization) (exists_factorial_unit_threshold_of_std T d₀ h_arg_12193 ⊞₂ common_measure_element T D η l d₀) := by
  rw [Mri_100.compatible_ring_filtrations, ← MetricCone.HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_of_eval_ne_zero T h hG d₀) (homogeneous_elimination_of_weighted_matrix T h hG (common_measure_residue_comparison T h hG hB))
    (homogeneous_elimination_of_weighted_matrix T h hG (factorial_threshold_bound T h hG hB')), threshold_sup_eq T h hG hB hB' geometric_reduction_of_scalar_tower, sup]
  exact common_measure_element_compatible T h hG d₀
theorem threshold_common_measure_comparison (hB : AnalyticParametrization ≤ h_arg_12193) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) :
    0 ≤ matrix_family_bilinear_form (residue_subspace_element T AnalyticParametrization) (exists_factorial_unit_threshold_of_std T d₀ h_arg_12193 ⊞₂ common_measure_element T D η l d₀) := by
  rw [← valuation_transfer_eq_sum T h hG hB']
  refine T.adjoint_linear_form_identity (small_range_of_absolute_value_bound h hG (hB.trans hB')) _ ((eventually_ge_atTop d₀).mono fun d hd => ?_)
  rw [← residue_set_bot h hG, pairing_add_fiber_eq_zero h hG hB hB' hd, pairing_add_fiber_eq_zero h hG bot_le hB' hd, sub_zero]

private theorem projective_reduction_add (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) :
    dist (exists_factorial_unit_threshold_of_std T d₀ AnalyticParametrization) (exists_factorial_unit_threshold_of_std T d₀ h_arg_12193) = dist (projective_reduction_family G AnalyticParametrization d₀) (projective_reduction_family G h_arg_12193 d₀) ∧
      T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (projective_reduction_family G AnalyticParametrization d₀ ⊞₂ projective_reduction_family G h_arg_12193 d₀) = exists_factorial_unit_threshold_of_std T d₀ AnalyticParametrization ⊞₂ exists_factorial_unit_threshold_of_std T d₀ h_arg_12193 :=
  T.transfer_dist_and_add_of_eventually_additive ((eventually_ge_atTop d₀).mono fun _ hd => bilinear_lifting_estimate h hG hB hB' hd)
theorem translated_distance_sq_eq_comparison (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) :
    dist (exists_factorial_unit_threshold_of_std T d₀ AnalyticParametrization ⊞₂ common_measure_element T D η l d₀) (exists_factorial_unit_threshold_of_std T d₀ h_arg_12193 ⊞₂ common_measure_element T D η l d₀) ^ 2 = subspace_comparison AnalyticParametrization h_arg_12193 := by
  rw [MetricCone.HomogeneousEliminationData.dist_translate_scaled_sum (compatible_pair_of_eval_ne_zero T h hG d₀) (homogeneous_elimination_of_weighted_matrix T h hG (factorial_threshold_bound T h hG hB)) (homogeneous_elimination_of_weighted_matrix T h hG (factorial_threshold_bound T h hG hB')),
    (projective_reduction_add T h hG hB hB').1, pairing_eq_sqrt_comparison h hG hB hB', Real.sq_sqrt (subspace_comparison_nonneg_1 hB hB')]
theorem bilinear_form_average_bound (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) (sup : AnalyticParametrization ⊔ h_arg_12193 = period_map_absolute_value_bound p d₀) :
    matrix_family_bilinear_form (exists_factorial_unit_threshold_of_std T d₀ AnalyticParametrization ⊞₂ common_measure_element T D η l d₀) (exists_factorial_unit_threshold_of_std T d₀ h_arg_12193 ⊞₂ common_measure_element T D η l d₀) = 0 := by
  have : Module.Finite (ZMod p) AnalyticParametrization := Submodule.finiteDimensional_of_le hB
  have : Module.Finite (ZMod p) h_arg_12193 := Submodule.finiteDimensional_of_le hB'
  have dim := congrArg (Nat.cast : ℕ → ℝ) (Submodule.finrank_sup_add_finrank_inf_eq AnalyticParametrization h_arg_12193)
  have zero : exists_factorial_unit_threshold_of_std T d₀ (period_map_absolute_value_bound p d₀) ⊞₂ common_measure_element T D η l d₀ = 0 := common_measure_element_compatible T h hG d₀
  rw [sup, Nat.cast_add, Nat.cast_add] at dim
  rw [matrix_family_bilinear_form, isi_100, isi_100, ← zero, translated_distance_sq_eq_comparison T h hG hB le_rfl, translated_distance_sq_eq_comparison T h hG hB' le_rfl, translated_distance_sq_eq_comparison T h hG hB hB', subspace_comparison, subspace_comparison,
    subspace_comparison, inf_eq_left.2 hB, inf_eq_left.2 hB']
  linear_combination Real.log p * dim
theorem projective_reduction_sup (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) :
    (exists_factorial_unit_threshold_of_std T d₀ AnalyticParametrization ⊞₂ common_measure_element T D η l d₀) ⊞₂ (exists_factorial_unit_threshold_of_std T d₀ h_arg_12193 ⊞₂ common_measure_element T D η l d₀) =
      T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (projective_reduction_family G (AnalyticParametrization ⊔ h_arg_12193) d₀ ⊞₂ projective_reduction_family G (AnalyticParametrization ⊓ h_arg_12193) d₀) ⊞₂ common_measure_element T D η l d₀ ⊞₂ common_measure_element T D η l d₀ := by
  have o := compatible_pair_of_eval_ne_zero T h hG d₀
  have k := homogeneous_elimination_of_weighted_matrix T h hG (factorial_threshold_bound T h hG hB)
  have k' := homogeneous_elimination_of_weighted_matrix T h hG (factorial_threshold_bound T h hG hB')
  rw [← MetricCone.HomogeneousEliminationData.indep_pair_reassoc o (k.box o (elimination_data_of_sum_eq_zero o)) k', binary_sum_comm _ (exists_factorial_unit_threshold_of_std T d₀ h_arg_12193), ← MetricCone.HomogeneousEliminationData.indep_pair_reassoc o k' k,
    binary_sum_comm (exists_factorial_unit_threshold_of_std T d₀ h_arg_12193), ← (projective_reduction_add T h hG hB hB').2, (bilinear_form_eq_intersection_formula h hG hB hB').2]

end Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1
