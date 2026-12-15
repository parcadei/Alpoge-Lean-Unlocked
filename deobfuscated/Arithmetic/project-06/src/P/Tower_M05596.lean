module

public import P.ExistsRelationWithNonzeroConstant_M12603
import P.ExistsNeZeroNeOne_M40200
import P.GeodesicFunctionalEstimate_M76112

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone

private def tower_1 {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} {n : ℕ} {η l : ℝ}
    (T : SubobjectIntervalQuotient D n η l) (h : HomogeneousEliminationData p η l) : Tow_100 W n l η where
  G := T.G
  q := T.q
  f := T.f
  residue_sum_zero_index E _ := T.residue_sum_zero_index E
  equivariant_filtration_of_le := T.equivariant_filtration_of_le
  le_refl_1 j hj := T.g_mono_of_inseparable_residue_comparison j j le_rfl hj
  neg_invariant j hj E hE := by simpa using T.unit_mul_invariant j hj (-1) E hE
  congr_mod_prime_pow j hj E E' _ _ := T.congr_mod_prime_pow j hj E E'
  g_mono_of_inseparable_residue_comparison := T.le_smul_of_weight_le
  norm_sq_and_integrability j hj E hE := ⟨(T.pairing_eq_index_mul j hj E hE).2, ScaledFiltrationCompatibility.filtration_integrable_of_uniformization T (by linarith [h.meromorphic_data]) hj hE⟩
  equivariant_intermediate_filtration j hj α hα := by
    simpa only [ScaledFiltrationCompatibility.interpolate_apply_1 _ _ hα.1] using (T.equivariant_intermediate_filtration j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  weighted_le_smul_uniform j hj α hα := by
    simpa only [ScaledFiltrationCompatibility.interpolate_apply_1 _ _ hα.1] using (T.equivariant_intermediate_filtration j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  interpolation_sq_bound _ hj _ hα _ hE := ScaledFiltrationCompatibility.interpolation_sq_bound T hj h hα hE
  transfer_eq := T.transfer_eq
  conjugate_diagonal_quadratic_le := T.conjugate_diagonal_quadratic_le
  prime_measure_identity := T.prime_measure_identity
  filtration_assignment_equivariant := T.filtration_assignment_equivariant
  valuation_eval_le_one := T.measure_le_matrix_condition
  measure_identity := T.measure_identity
  integrable_weighted_sum j hj E₁ E₂ hE := (T.integrable_character_sum j hj 1 le_rfl E₁ E₂ hE).2.2.2
  congruence_of_prime_dvd_sub j hj _ _ _ _ hE hs := ScaledFiltrationCompatibility.reduction_relation.gluing_sum_independent (y := ReductionCompatible.mul (RationalSymplecticTransport η l) (T.G j)) (T.uniform_trace_compat j hj) hE hs
  reduction_comparison_of_cases _ hj _ hr _ _ hE := ScaledFiltrationCompatibility.reduction_comparison_of_cases T hj hE h.meromorphic_data hr
  scaled_mem_polar_cone j hj ρ hρ E hE := ⟨(T.equivariant_assignment_of_dist_bound j hj ρ hρ).1.preserved_under_nonneg_shift E hE, (T.equivariant_assignment_of_dist_bound j hj ρ hρ).2 E hE⟩
  uniform_scale_estimate_1 j hj ϱ h_loc_1054 E E' hE := by
    have line : homogeneous_gluing_base_change E E' p = fun ω => E ω + p * E' ω := funext fun ω => by rw [homogeneous_gluing_base_change, Int.cast_natCast]
    exact line ▸ T.trace_comparison j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 h_loc_1054) E E' hE
  homogeneous_elimination_estimate_2 _ hj _ _ s _ _ _ hk hc hα hα₁ hE := ScaledFiltrationCompatibility.homogeneous_elimination_estimate_2 T hj hE hk hc h hα hα₁ s
  dist_interpolate_le_2 _ hj _ _ s _ _ hk hc hE := ScaledFiltrationCompatibility.dist_interpolate_le_2 T hj hE hk hc s

end Ari_102.PrimeLocalAnalysis
