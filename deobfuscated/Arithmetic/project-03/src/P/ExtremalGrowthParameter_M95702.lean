module

public import P.EstimateAddLimitLeTranslate_M77331
public import P.Core_M98024
import P.ExistsPhaseOfCongruence_M52771

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

namespace TranscendentalParameter
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : TranscendentalParameter Λ M}
theorem ideal_tuple_subadditive (ξ η : TranscendentalParameter Λ M) : ideal_tuple_condition (ξ ⊞₂ η) ≤ ξ.ideal_tuple_condition + η.ideal_tuple_condition := by
  by_cases h : ξ.ideal_tuple_condition + η.ideal_tuple_condition = ∞
  · exact h ▸ le_top
  obtain ⟨hξ, hη⟩ := ENNReal.add_ne_top.1 h
  obtain ⟨fin, le⟩ := PolynomialIntegration_1.growth_superadditive_of_sum ∅ (fun _ => 0) hξ hη
  simp only [PolynomialGrowthFiltration, coefficient_bound_of_algebraic_independence, Finset.sum_empty, zero_sub] at le
  rw [← ENNReal.toReal_le_toReal fin h, ENNReal.toReal_add hξ hη]
  linarith
theorem transcendental_parameter_condition.box (h : ξ.transcendental_parameter_condition) (h' : η.transcendental_parameter_condition) : transcendental_parameter_condition (ξ ⊞₂ η) :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (ideal_tuple_subadditive ξ η)
theorem transcendental_parameter_condition.smul (h : ξ.transcendental_parameter_condition) (a : ℝ≥0) : transcendental_parameter_condition (a • ξ) :=
  (differential_operator_smul ξ a).trans_ne (ENNReal.mul_ne_top ENNReal.coe_ne_top h)
theorem growth_superadditive_of_sum (h : ξ.transcendental_parameter_condition) (h' : η.transcendental_parameter_condition) : PolynomialGrowthFiltration N z ξ + PolynomialGrowthFiltration N z η ≤ PolynomialGrowthFiltration N z (ξ ⊞₂ η) :=
  (PolynomialIntegration_1.growth_superadditive_of_sum N z h h').2
theorem polynomial_growth_smul (a : ℝ≥0) (ξ : TranscendentalParameter Λ M) : PolynomialGrowthFiltration N z (a • ξ) = a * PolynomialGrowthFiltration N z ξ := by
  simp only [PolynomialGrowthFiltration, coefficient_bound_of_algebraic_independence, single_depth_weight_smul, differential_operator_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_sub, Finset.mul_sum]
theorem pairing_eq_sum_local_pairings (y : M.F) : PolynomialGrowthFiltration N z (algebraic_relation_of_cofinite_specializations Λ y) = ∑ v ∈ N, matrix_family_bilinear_form (z v) y := by
  simp only [PolynomialGrowthFiltration, coefficient_bound_of_algebraic_independence, single_depth_eq_pairing, specialization_relation_vanishes, ENNReal.toReal_zero, sub_zero]
theorem measure_preserving_coordinate_transport {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') (h : ξ.transcendental_parameter_condition) :
    (ξ.siegel_value_le_of_polynomial_map d).transcendental_parameter_condition ∧ PolynomialGrowthFiltration N z ξ ≤ PolynomialGrowthFiltration N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) (ξ.siegel_value_le_of_polynomial_map d) := PolynomialIntegration_1.measure_preserving_coordinate_transport N z d h
structure ExtremalGrowthParameter (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (h : TranscendentalParameter Λ M) : Prop where
  fin : h.transcendental_parameter_condition
  le : ∀ ξ : TranscendentalParameter Λ M, ξ.transcendental_parameter_condition → PolynomialGrowthFiltration N z ξ ≤ matrix_family_bilinear_form ξ h
  eq : PolynomialGrowthFiltration N z h = isi_100 h ^ 2
variable {N z} {h h' : TranscendentalParameter Λ M}
theorem ExtremalGrowthParameter.growth_sub_sq_le_sub_dist_sq (H : ExtremalGrowthParameter N z h) (hξ : ξ.transcendental_parameter_condition) : 2 * PolynomialGrowthFiltration N z ξ - isi_100 ξ ^ 2 ≤ isi_100 h ^ 2 - dist ξ h ^ 2 := by
  linarith [H.le ξ hξ, dist_sq_eq_symm_integral ξ h]
theorem ExtremalGrowthParameter.eq_of_le_of_coatom (H : ExtremalGrowthParameter N z h) (hξ : ξ.transcendental_parameter_condition) (h₁ : isi_100 h ^ 2 ≤ 2 * PolynomialGrowthFiltration N z ξ - isi_100 ξ ^ 2) : ξ = h :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [H.growth_sub_sq_le_sub_dist_sq hξ]) (sq_nonneg _)))
theorem ExtremalGrowthParameter.extremal_bilinear_bound (H : ExtremalGrowthParameter N z h) {x : IterateGrowthBounds Λ M} (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) :
    ∑ v ∈ N, IterateGrowthBounds.estimate_of_single_depth_weight v (z v) x - x.coefficient_bound_of_algebraic_independence.toReal ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top x) h :=
  (PolynomialIntegration_1.growth_filtration_eq_rate N z hx).ge.trans (H.le _ (PolynomialIntegration_1.power_class_sum_eq hx).frobenius_scaling_of_admissible)
private theorem growth_filtration_mixed_difference_le (N : Finset (OnePoint K)) (z z' : OnePoint K → M.F) (ξ η : TranscendentalParameter Λ M) :
    (PolynomialGrowthFiltration N z ξ - PolynomialGrowthFiltration N z' ξ) - (PolynomialGrowthFiltration N z η - PolynomialGrowthFiltration N z' η) ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist ξ η := by
  have := Finset.sum_le_sum fun v (_ : v ∈ N) => single_depth_weight_lipschitz ξ η v (z v) (z' v)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at this
  simp only [PolynomialGrowthFiltration]
  linarith
theorem ExtremalGrowthParameter.dist_le_of_approx_minimizers {z' : OnePoint K → M.F} (H : ExtremalGrowthParameter N z h) (H' : ExtremalGrowthParameter N z' h') :
    dist h h' ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have sq : dist h h' * dist h h' ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist h h' := by
    linarith [growth_filtration_mixed_difference_le N z z' h h', H.eq, H'.eq, H.le h' H'.fin, H'.le h H.fin, dist_sq_eq_symm_integral h h', matrix_family_pairing_comm h h']
  rcases (dist_nonneg (x := h) (y := h')).eq_or_lt with e | pos
  · exact e ▸ Finset.sum_nonneg fun _ _ => dist_nonneg
  · exact le_of_mul_le_mul_right sq pos
theorem ExtremalGrowthParameter.quadratic_growth_remainder_bounds {z' : OnePoint K → M.F} (H : ExtremalGrowthParameter N z h) (H' : ExtremalGrowthParameter N z' h') :
    0 ≤ isi_100 h' ^ 2 - isi_100 h ^ 2 - 2 * (PolynomialGrowthFiltration N z' h - PolynomialGrowthFiltration N z h) ∧
      isi_100 h' ^ 2 - isi_100 h ^ 2 - 2 * (PolynomialGrowthFiltration N z' h - PolynomialGrowthFiltration N z h) ≤ 2 * (∑ v ∈ N, dist (z v) (z' v)) ^ 2 := by
  refine ⟨by linarith [H'.growth_sub_sq_le_sub_dist_sq H.fin, H.eq, sq_nonneg (dist h h')], ?_⟩
  linarith [growth_filtration_mixed_difference_le N z z' h h', H.eq, H'.eq, H.le h' H'.fin, dist_sq_eq_symm_integral h h', matrix_family_pairing_comm h h',
    sq_nonneg (∑ v ∈ N, dist (z v) (z' v) - dist h h'), sq_nonneg (∑ v ∈ N, dist (z v) (z' v))]
end TranscendentalParameter
theorem Data_1.constant_coordinate_relation {k : ℕ} (D : Data_1 M k) (Λ : ThresholdIndexedPath K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.polynomial_expression_bound_map_of_monomials v (field_range_le_of_ratios_generate (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) : TranscendentalParameter.ExtremalGrowthParameter N z (D.exi_107.backward_orbit_parameter Λ 0) := by
  have enum : PolynomialIntegration_1.FinsetEnumeration N nd := ⟨PolynomialIntegration_1.injective_of_coordinate_vanishing D hg, hN⟩
  have fin : (D.exi_107.backward_orbit_parameter Λ 0).transcendental_parameter_condition := (D.exi_107.orbit_coefficient_bound_le_div 0).1
  exact ⟨fin, fun _ => PolynomialIntegration_1.pairing_backward_orbit_zero D Λ hg enum hz,
    ((PolynomialIntegration_1.pairing_backward_orbit_zero D Λ hg enum hz fin).trans_eq (pairing_self_eq_norm_sq _)).antisymm (PolynomialIntegration_1.orbit_zero_filtration D Λ hg enum hz)⟩
end weighted_atlas_transform
end Ari_102
