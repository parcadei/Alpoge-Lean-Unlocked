module
public import P.ExistsIterateCloseToConstant_M26719
import all P.ExistsIterateCloseToConstant_M26719
import P.LiftedFiltrationMono_M80197
import P.BilinearFormConvexLifts_M49388

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.ScaledFiltrationCompatibility
open MetricCone Had_100 PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p}

open weighted_witt_coordinate_set_inclusion in
theorem exists_prime_rich_interval [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (T : FiltrationBreakpoints D η l) (n : ℕ) :
    ∃ T' : SubobjectIntervalQuotient D n η l, ∀ j, T'.G j = (T.G j).up n := by
  choose O hG' hq mab_100 using T.step
  have hG := T.good
  have hf := fun j => (O j).unit_lift h (hG j)
  exact ⟨{
    G j := (T.G j).up n
    f j := (reduction_compatible_succ (T.G j)).up n
    q j := (T.q j).up n
    residue_sum_zero_index E := by rw [T.zero]
    equivariant_filtration_of_le j hj := equivariant_filtration_assignment_up hj (hG j).equivariant_filtration_assignment_of_approx
    congr_mod_prime_pow j hj E E' := lift_eq_of_congruent hj _
    unit_mul_invariant j hj β E := lift_unit_invariant hj (hG j).unit β
    g_mono_of_inseparable_residue_comparison j j' := T.lifted_filtration_mono h
    le_smul_of_weight_le j hj := lift_le_valuation_condition hj (hG j).equivariant_filtration_assignment_of_approx.eqv ((hG j).indicator_transform_le_smul h)
    pairing_eq_index_mul j hj E hE := ⟨((hG j).lifted_filtration_properties h hj).2.2.2.2.1 E hE, (hG j).norm_sq_eq_step_sum h (uniform_reduce_prime_power hj hE)⟩
    square_corner_bounds_of_inseparable j hj := ((hG j).lifted_filtration_properties h hj).2.2.2.2.2
    uniformization_compatibility j hj L L' hL := by simpa only [one_smul] using exponential_coordinate_bound h (hG j) hj (hG' j) hL
    filtration_assignment_equivariant j hj := equivariant_filtration_assignment_up hj (hf j).equivariant_filtration_assignment_of_approx
    measure_le_matrix_condition j hj := lift_le_valuation_condition hj (hf j).equivariant_filtration_assignment_of_approx.eqv ((hG j).measure_le_matrix_condition h)
    measure_identity j hj E hE := ((hG j).reduction_log_scale_identity h (uniform_reduce_prime_power hj hE)).2
    f_eq_of_congr_pow j hj E E' := lift_eq_of_congruent hj _
    le_refl_2 j hj := weighted_witt_coordinate_set_inclusion.lifted_filtration_mono hj ((hG j).le_refl_2 h)
    add_prime_mul_boxplus_up j hj L L' hL := by simpa only [one_smul] using exponential_coordinate_bound h (hG j) hj (hf j) hL
    succ_le_f j hj := weighted_witt_coordinate_set_inclusion.lifted_filtration_mono hj ((hG' j).mono h (hG j) (hf j) le_rfl fun μ _ =>
      Set.indicator_le_self' (fun _ _ => zero_le_one) μ)
    transfer_eq j hj := equivariant_filtration_assignment_up hj (hq j).equivariant_filtration_assignment_of_approx
    q_eq_of_congr_pow j hj E E' := lift_eq_of_congruent hj _
    is_unit_mk_of_eval_ne_zero j hj β E := lift_unit_invariant hj (fun β _ => (hq j).exists_adjoin_coeffs_of_valuation_cover h (hG j) β) β
    q_le_self j hj := weighted_witt_coordinate_set_inclusion.lifted_filtration_mono hj ((hq j).mono h (hG j) (hq j) le_rfl fun _ _ => le_rfl)
    conjugate_diagonal_quadratic_le j hj := up_le_scaled_valuation hj (hq j).equivariant_filtration_assignment_of_approx.eqv (hq j).le
    prime_measure_identity j hj E hE := uniformization_norm_le h (hG j) (hq j) hj.le (uniform_reduce_prime_power hj hE)
    uniform_trace_compat j hj L L' := exponential_coordinate_bound h (hG j) hj (hq j)
    equivariant_intermediate_filtration j hj α := equivariant_intermediate_filtration h (hG j) hj (hG' j)
    bilinear_form_iterates j hj α hα α' hα' E := bilinear_form_iterates h (hG j) hj (hG' j) hα hα'
    sum_eq_of_add_prime_smul j hj α hα L L' := sum_eq_of_add_prime_smul h (hG j) hj (hG' j) hα
    integrable_character_sum j hj α hα E E' := integrable_character_sum h (hG j) hj (hG' j) (hq j) hα
    lift_comparison j hj x hx E₁ E₂ := lift_comparison h (hG j) hj (hG' j) (hq j) hx
    equivariant_assignment_of_dist_bound j hj ρ hρ := equivariant_assignment_of_dist_bound h (hG j) hj (hq j) hρ (mab_100 j ρ hρ)
    trace_comparison j hj c ϱ h_loc_1054 E E' := filtration_map_perturbation h (hG j) hj h_loc_1054
    estimate_of_card_lower_bound j hj α hα C E₁ E₂ s := estimate_of_card_lower_bound h (hG j) hj (hG' j) hα C s
    projective_set_estimate j hj C E₁ E₂ s := projective_set_estimate h (hG j) hj (hq j) C s }, fun _ => rfl⟩

end Ari_102.Pri_101.ScaledFiltrationCompatibility
