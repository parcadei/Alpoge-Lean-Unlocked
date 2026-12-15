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

theorem exists_phase_of_congruence {v : Fin k} {s : OnePoint K} (h : D.polynomial_expression_bound_map_of_monomials v (field_range_le_of_ratios_generate s) = 0) : ∃ c : K, D.g v 0 = c • projective_point_matrix s 0 := by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨D.g v 0 1, funext fun j => ?_⟩
    fin_cases j
    · simpa [Data_1.polynomial_expression_bound_map_of_monomials, field_range_le_of_ratios_generate, projective_point_matrix] using h
    · simp [projective_point_matrix]
  | coe a =>
    refine ⟨D.g v 0 0, funext fun j => ?_⟩
    fin_cases j
    · simp [projective_point_matrix]
    · simpa [Data_1.polynomial_expression_bound_map_of_monomials, field_range_le_of_ratios_generate, projective_point_matrix, eq_neg_iff_add_eq_zero, add_comm] using h

theorem injective_of_coordinate_vanishing (hg : ∀ v, D.polynomial_expression_bound_map_of_monomials v (field_range_le_of_ratios_generate (nd v)) = 0) : Function.Injective nd := fun v w e => by
  by_contra ne
  obtain ⟨c, hc⟩ := exists_phase_of_congruence D (hg v)
  obtain ⟨c', hc'⟩ := exists_phase_of_congruence D (hg w)
  refine D.exists_uniform_weight_relation ne ?_
  rw [hc, hc', e]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem frobenius_projective_matrix_apply (s : OnePoint K) (a : Fin 2) : projective_point_matrix (Λ.up 1 s) 0 a = Λ.φ (projective_point_matrix s 0 a) := by
  induction s using OnePoint.rec <;> fin_cases a <;> simp [projective_point_matrix, ThresholdIndexedPath.up]

def backward_orbit_data (inj : Function.Injective nd) (f : ℕ) : Data_1 M k :=
  tra_117 ((specialization_injective_1 Λ f).comp inj) (fun v => Λ.Q f • D.z v) (fun v => Λ.q ^ f * D.R v)
    fun v => (D.int v).smul (Λ.q ^ f)

variable [Infinite K] (inj : Function.Injective nd) (hg : ∀ v, D.polynomial_expression_bound_map_of_monomials v (field_range_le_of_ratios_generate (nd v)) = 0)

include hg in
theorem finite_fiber_parameter_relation (f : ℕ) (s : OnePoint K) :
    (backward_orbit_data D Λ inj f).exi_107.exi_113 (field_range_le_of_ratios_generate (Λ.coordinate_derivative_of_simple_root f s)) = Λ.Q f • D.exi_107.exi_113 (field_range_le_of_ratios_generate s) := by
  induction f with
  | zero =>
    have := data_reindex_shift (backward_orbit_data D Λ inj 0) D (Function.Embedding.refl _) 0
      (fun v => by simpa [backward_orbit_data, tra_117] using exists_phase_of_congruence D (hg v))
      (fun v => by simp [backward_orbit_data, tra_117, valuation_condition_zero]) (fun w hw => absurd ⟨w, rfl⟩ hw) (field_range_le_of_ratios_generate s) 1 one_ne_zero
    simpa [valuation_condition_zero] using this.symm
  | succ f ih =>
    rw [finite_fiber_lattice_pair Λ (backward_orbit_data D Λ inj f) (backward_orbit_data D Λ inj (f + 1))
      (fun v a => (congrArg (projective_point_matrix · 0 a) (Λ.specialization_succ_compatibility f (nd v)).symm).trans (frobenius_projective_matrix_apply Λ _ a))
      (fun v => (congrArg (· • D.z v) (orbit_scale_recurrence Λ f)).trans (mul_smul _ _ _)) _ (one_point_factor_ne_zero _),
      ← Λ.frobenius_projective_coordinates, Λ.specialization_succ_compatibility, ih, orbit_scale_recurrence, mul_smul]

include hg in
theorem backward_parameter_eq_smul (f : ℕ) : (backward_orbit_data D Λ inj f).exi_107.backward_orbit_parameter Λ f = Λ.Q f • D.exi_107.backward_orbit_parameter Λ 0 :=
  TranscendentalParameter.ext_of_fiber_eq _ _ fun s => by
    rw [FixedPairDecomposition.specialization_field_range, finite_fiber_parameter_relation D Λ inj hg, TranscendentalParameter.polynomial_criterion_smul, FixedPairDecomposition.specialization_field_range, Λ.specialization_zero_identity]

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F} (hN : FinsetEnumeration N nd) (hz : ∀ v, D.z v = z (nd v))
include hN hz

theorem orbit_coefficient_quotient (f : ℕ) (c : FixedPairDecomposition M) : orbit_pair_weight Λ N z f c = (backward_orbit_data D Λ hN.inj f).PolynomialGrowthFiltration c / Λ.Q f := by
  rw [orbit_pair_weight, hN.trace_dual_embedding_orthogonality, Data_1.PolynomialGrowthFiltration, sub_div, Finset.sum_div]
  refine congrArg (· - _) (Finset.sum_congr rfl fun v _ => ?_)
  rw [FixedPairDecomposition.depth_weight_eq_scaled_quotient, ← hz, ← c.estimate_eq_of_bounded_filtration ((backward_orbit_data D Λ hN.inj f).det v) ((backward_orbit_data D Λ hN.inj f).int v)]
  rfl

include hg

theorem orbit_parameter_zero_relation (f : ℕ) (c : FixedPairDecomposition M) : orbit_pair_weight Λ N z f c ≤ matrix_family_bilinear_form (c.backward_orbit_parameter Λ f) (D.exi_107.backward_orbit_parameter Λ 0) := by
  rw [orbit_coefficient_quotient D Λ hN hz, div_le_iff₀' (NNReal.coe_pos.2 (Λ.re_quadratic_form_pos f)), ← matrix_family_bilinear_form_smul_right,
    ← backward_parameter_eq_smul D Λ hN.inj hg, FixedPairDecomposition.orbit_parameter_distance]
  exact Data_1.finite_conjugates_of_integral_tuple _ c

theorem pairing_backward_orbit_zero {ξ : TranscendentalParameter Λ M} (h : ξ.transcendental_parameter_condition) : TranscendentalParameter.PolynomialGrowthFiltration N z ξ ≤ matrix_family_bilinear_form ξ (D.exi_107.backward_orbit_parameter Λ 0) := by
  obtain ⟨f, c, low, lim, hei_109, le⟩ := exists_orbit_growth_sequence N z h
  exact le_of_tendsto_of_tendsto' hei_109 ((continuous_bilinear_form_1.tendsto (ξ, _)).comp (lim.prodMk_nhds tendsto_const_nhds))
    fun n => (le n).trans (orbit_parameter_zero_relation D Λ hg hN hz _ _)

theorem orbit_zero_filtration : isi_100 (D.exi_107.backward_orbit_parameter Λ 0) ^ 2 ≤ TranscendentalParameter.PolynomialGrowthFiltration N z (D.exi_107.backward_orbit_parameter Λ 0) := by
  have e : D.exi_107.backward_orbit_parameter Λ 0 = (backward_orbit_data D Λ hN.inj 0).exi_107.backward_orbit_parameter Λ 0 := by
    rw [backward_parameter_eq_smul D Λ hN.inj hg, valuation_condition_zero, one_smul]
  rw [e, ← pairing_self_eq_norm_sq, FixedPairDecomposition.orbit_parameter_distance, ← Data_1.measure_constant_eq]
  simpa [orbit_coefficient_quotient D Λ hN hz, valuation_condition_zero] using orbit_bound_le_growth_filtration (Λ := Λ) N z 0 (backward_orbit_data D Λ hN.inj 0).exi_107

end PolynomialIntegration_1
end weighted_atlas_transform
end Ari_102
