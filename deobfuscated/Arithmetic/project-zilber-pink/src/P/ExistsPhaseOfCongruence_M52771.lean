module
public import P.SiegelValueLeOfPolynomialMap_M74204

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
namespace PolynomialIntegration_1
variable {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ} (D : Data_1 M k) (Λ : ThresholdIndexedPath K)
variable {nd : Fin k → OnePoint K}

theorem exists_phase_of_congruence {v : Fin k} {s : OnePoint K} (h : D.polynomial_expression_bound_map_of_monomials v (field_range_le_of_ratios_generate s) = 0) : ∃ c : K, D.g v 0 = c • projective_point_matrix s 0 :=
  by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨D.g v 0 1, funext fun i => ?_⟩
    simp [Data_1.polynomial_expression_bound_map_of_monomials, field_range_le_of_ratios_generate] at h
    fin_cases i <;> simp [projective_point_matrix, h]
  | coe a =>
    refine ⟨D.g v 0 0, funext fun i => ?_⟩
    simp [Data_1.polynomial_expression_bound_map_of_monomials, field_range_le_of_ratios_generate] at h
    fin_cases i <;> simp [projective_point_matrix]
    linear_combination h

theorem injective_of_coordinate_vanishing (hg : ∀ v, D.polynomial_expression_bound_map_of_monomials v (field_range_le_of_ratios_generate (nd v)) = 0) : Function.Injective nd := by
  intro v w hvw
  by_contra eva_108
  obtain ⟨c, hc⟩ := exists_phase_of_congruence D (hg v)
  obtain ⟨c', hc'⟩ := exists_phase_of_congruence D (hg w)
  apply D.exists_uniform_weight_relation eva_108
  rw [hc, hc', hvw]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem frobenius_projective_matrix_apply (s : OnePoint K) (a : Fin 2) : projective_point_matrix (Λ.up 1 s) 0 a = Λ.φ (projective_point_matrix s 0 a) := by
  induction s using OnePoint.rec <;> fin_cases a <;> simp [ThresholdIndexedPath.up, projective_point_matrix]

def backward_orbit_data (inj : Function.Injective nd) (f : ℕ) : Data_1 M k :=
  tra_117 ((specialization_injective_1 Λ f).comp inj) (fun v => Λ.Q f • D.z v) (fun v => Λ.q ^ f * D.R v)
    fun v => (D.int v).smul (Λ.q ^ f)

variable [Infinite K] (inj : Function.Injective nd) (hg : ∀ v, D.polynomial_expression_bound_map_of_monomials v (field_range_le_of_ratios_generate (nd v)) = 0)

include hg in
theorem finite_fiber_parameter_relation (f : ℕ) (s : OnePoint K) :
    (backward_orbit_data D Λ inj f).exi_107.exi_113 (field_range_le_of_ratios_generate (Λ.coordinate_derivative_of_simple_root f s)) = Λ.Q f • D.exi_107.exi_113 (field_range_le_of_ratios_generate s) := by
  induction f generalizing s with
  | zero =>
    have e := data_reindex_shift (backward_orbit_data D Λ inj 0) D (Function.Embedding.refl _) 0
      (fun v => by simpa [backward_orbit_data, tra_117] using exists_phase_of_congruence D (hg v))
      (fun v => by simp [backward_orbit_data, tra_117, valuation_condition_zero]) (fun w hw => (hw ⟨w, rfl⟩).elim) (field_range_le_of_ratios_generate s) 1 one_ne_zero
    simp only [one_smul, Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, Mri_100.scalar_action_zero] at e
    simp [e, valuation_condition_zero]
  | succ f ih =>
    rw [finite_fiber_lattice_pair Λ (backward_orbit_data D Λ inj f) (backward_orbit_data D Λ inj (f + 1))
      (fun v a => by simp [backward_orbit_data, tra_117, ← frobenius_projective_matrix_apply, ThresholdIndexedPath.specialization_succ_compatibility])
      (fun v => by simp [backward_orbit_data, tra_117, orbit_scale_recurrence, mul_smul]) _ (one_point_factor_ne_zero _),
      ← ThresholdIndexedPath.frobenius_projective_coordinates, ThresholdIndexedPath.specialization_succ_compatibility, ih, orbit_scale_recurrence, mul_smul]

include hg in
theorem backward_parameter_eq_smul (f : ℕ) : (backward_orbit_data D Λ inj f).exi_107.backward_orbit_parameter Λ f = Λ.Q f • D.exi_107.backward_orbit_parameter Λ 0 :=
  TranscendentalParameter.ext_of_fiber_eq _ _ fun s => by
  rw [FixedPairDecomposition.specialization_field_range, finite_fiber_parameter_relation D Λ inj hg, TranscendentalParameter.polynomial_criterion_smul, FixedPairDecomposition.specialization_field_range, ThresholdIndexedPath.specialization_zero_identity]

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F} (hN : FinsetEnumeration N nd) (hz : ∀ v, D.z v = z (nd v))
include hN hz

theorem orbit_coefficient_quotient (f : ℕ) (c : FixedPairDecomposition M) : orbit_pair_weight Λ N z f c = (backward_orbit_data D Λ hN.inj f).PolynomialGrowthFiltration c / Λ.Q f := by
  rw [orbit_pair_weight, Data_1.PolynomialGrowthFiltration, hN.trace_dual_embedding_orthogonality, sub_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [FixedPairDecomposition.depth_weight_eq_scaled_quotient, ← hz]
  congr 1
  exact FixedPairDecomposition.estimate_eq_of_bounded_filtration ((backward_orbit_data D Λ hN.inj f).det v) c ((backward_orbit_data D Λ hN.inj f).int v)

include hg

theorem orbit_parameter_zero_relation (f : ℕ) (c : FixedPairDecomposition M) : orbit_pair_weight Λ N z f c ≤ matrix_family_bilinear_form (c.backward_orbit_parameter Λ f) (D.exi_107.backward_orbit_parameter Λ 0) := by
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.re_quadratic_form_pos f
  rw [orbit_coefficient_quotient D Λ hN hz, div_le_iff₀ hQ]
  calc _ ≤ c.polynomial_measure_constant (backward_orbit_data D Λ hN.inj f).exi_107 := Data_1.finite_conjugates_of_integral_tuple _ c
    _ = _ := by
      rw [← FixedPairDecomposition.orbit_parameter_distance c _ f (Λ := Λ), backward_parameter_eq_smul D Λ hN.inj hg, matrix_family_bilinear_form_smul_right, mul_comm]

theorem pairing_backward_orbit_zero {ξ : TranscendentalParameter Λ M} (h : ξ.transcendental_parameter_condition) : TranscendentalParameter.PolynomialGrowthFiltration N z ξ ≤ matrix_family_bilinear_form ξ (D.exi_107.backward_orbit_parameter Λ 0) := by
  obtain ⟨f, c, low, hc, hei_109, hle⟩ := exists_orbit_growth_sequence N z h
  have hcont : Continuous fun x : TranscendentalParameter Λ M => matrix_family_bilinear_form x (D.exi_107.backward_orbit_parameter Λ 0) :=
    continuous_bilinear_form_1.comp (continuous_id.prodMk continuous_const)
  exact le_of_tendsto_of_tendsto' hei_109 ((hcont.tendsto ξ).comp hc)
    fun n => (hle n).trans (orbit_parameter_zero_relation D Λ hg hN hz _ _)

theorem orbit_zero_filtration : isi_100 (D.exi_107.backward_orbit_parameter Λ 0) ^ 2 ≤ TranscendentalParameter.PolynomialGrowthFiltration N z (D.exi_107.backward_orbit_parameter Λ 0) := by
  have h0 := backward_parameter_eq_smul D Λ hN.inj hg 0
  rw [valuation_condition_zero, one_smul] at h0
  have e := orbit_bound_le_growth_filtration N z 0 (backward_orbit_data D Λ hN.inj 0).exi_107 (Λ := Λ)
  rw [orbit_coefficient_quotient D Λ hN hz, valuation_condition_zero, NNReal.coe_one, div_one, Data_1.measure_constant_eq,
    ← FixedPairDecomposition.orbit_parameter_distance _ _ 0 (Λ := Λ), h0, pairing_self_eq_norm_sq] at e
  exact e

end PolynomialIntegration_1
end weighted_atlas_transform
end Ari_102
