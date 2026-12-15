module
public import P.IntegralityInvariantUnderModification_M41177
import P.EstimateZero_M41269

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

namespace TranscendentalParameter
variable (ξ η : TranscendentalParameter Λ M) (s : OnePoint K) (z z' : M.F)
theorem single_depth_eq_pairing : estimate_of_single_depth_weight s z (algebraic_relation_of_cofinite_specializations Λ z') = matrix_family_bilinear_form z z' := by
  rw [estimate_of_single_depth_weight, algebraic_relation_of_cofinite_specializations, Mri_100.filtration_degree_pullback, matrix_family_pairing_comm, Mri_100.bilinear_filtration_degree]
  exact congrArg (Mri_100.filtration_degree · z') (funext fun S => IterateGrowthBounds.single_depth_eq_pairing s z S)
theorem estimate_zero : estimate_of_single_depth_weight s (0 : M.F) ξ = 0 := PolynomialMeasures.estimate_zero ξ s
theorem depth_weight_zero_1 : estimate_of_single_depth_weight s z (0 : TranscendentalParameter Λ M) = 0 := Mri_100.filtration_degree_zero (PolynomialMeasures.single_depth_weight_bot s z)
theorem single_depth_weight_smul (a : ℝ≥0) : estimate_of_single_depth_weight s z (a • ξ) = a * estimate_of_single_depth_weight s z ξ := PolynomialMeasures.single_depth_weight_smul s z a ξ
theorem differential_operator_smul (a : ℝ≥0) : ideal_tuple_condition (a • ξ) = a * ξ.ideal_tuple_condition :=
  Mri_100.lintegral_step_smul (by rw [← IterateGrowthBounds.relation_bot_eq_bot]; exact IterateGrowthBounds.coefficient_bound_eq_zero _)
    (by rw [← IterateGrowthBounds.map_top_unit]; exact IterateGrowthBounds.coefficient_bound_eq_zero _) a ξ
theorem depth_weight_lipschitz_bound : estimate_of_single_depth_weight s z ξ - estimate_of_single_depth_weight s z η ≤ isi_100 z * dist ξ η := PolynomialMeasures.depth_weight_lipschitz_bound ξ η s z
theorem estimate_add_limit_le_translate : estimate_of_single_depth_weight s z ξ + matrix_family_bilinear_form (algebraic_relation_of_cofinite_specializations Λ z') ξ ≤ estimate_of_single_depth_weight s (z ⊞₂ z') ξ :=
  PolynomialMeasures.le_of_backward_orbit_bounds (F := fun ξ => estimate_of_single_depth_weight s z ξ + matrix_family_bilinear_form (algebraic_relation_of_cofinite_specializations Λ z') ξ) (G := estimate_of_single_depth_weight s (z ⊞₂ z'))
    (by unfold matrix_family_bilinear_form isi_100; fun_prop) (by fun_prop) (fun f c => PolynomialMeasures.estimate_add_pairing_le c f s z z') ξ
theorem depth_weight_le_pairing : estimate_of_single_depth_weight s z ξ ≤ matrix_family_bilinear_form z (ξ.exi_113 s) :=
  PolynomialMeasures.le_of_backward_orbit_bounds (F := estimate_of_single_depth_weight s z) (G := fun ξ => matrix_family_bilinear_form z (ξ.exi_113 s)) (by fun_prop)
    (continuous_bilinear_form_1.comp (continuous_const.prodMk (PolynomialMeasures.continuous_fiber_evaluation s)))
    (fun f c => PolynomialMeasures.backward_orbit_pairing_bound c f s z) ξ
theorem single_depth_weight_lipschitz : (estimate_of_single_depth_weight s z ξ - estimate_of_single_depth_weight s z' ξ) - (estimate_of_single_depth_weight s z η - estimate_of_single_depth_weight s z' η) ≤ dist z z' * dist ξ η :=
  PolynomialMeasures.continuous_pair_orbit_approximation (F := fun ξ η => (estimate_of_single_depth_weight s z ξ - estimate_of_single_depth_weight s z' ξ) - (estimate_of_single_depth_weight s z η - estimate_of_single_depth_weight s z' η))
    (G := fun ξ η => dist z z' * dist ξ η) (by fun_prop) (by fun_prop)
    (fun f c c' => PolynomialMeasures.estimate_difference_le_dist_mul_dist c c' f s z z') ξ η
theorem weight_sub_le_dist_mul_sqrt : estimate_of_single_depth_weight s z ξ - estimate_of_single_depth_weight s z' ξ ≤ dist z z' * isi_100 ξ :=
  PolynomialMeasures.le_of_backward_orbit_bounds (F := fun ξ => estimate_of_single_depth_weight s z ξ - estimate_of_single_depth_weight s z' ξ) (G := fun ξ => dist z z' * isi_100 ξ)
    (by fun_prop) (by unfold isi_100; fun_prop) (fun f c => PolynomialMeasures.orbit_parameter_lipschitz c f s z z') ξ
theorem depth_weight_measure_condition : real_function_measure_condition fun z => estimate_of_single_depth_weight s z ξ := by
  intro x y t ht
  exact PolynomialMeasures.le_of_backward_orbit_bounds (F := fun ξ => (1 - t) * estimate_of_single_depth_weight s x ξ + t * estimate_of_single_depth_weight s y ξ) (G := estimate_of_single_depth_weight s (exists_iterate_stable_prime_subset x y t))
    (by fun_prop) (by fun_prop) (fun f c => PolynomialMeasures.orbit_measure_condition c f s x y t ht) ξ
theorem single_depth_weight_difference_ge : matrix_family_bilinear_form ξ η - √(dist z z' ^ 2 + isi_100 ξ ^ 2 - 2 * (estimate_of_single_depth_weight s z' ξ - estimate_of_single_depth_weight s z ξ)) * isi_100 η ≤
    estimate_of_single_depth_weight s z' η - estimate_of_single_depth_weight s z η :=
  PolynomialMeasures.continuous_pair_orbit_approximation
    (F := fun ξ η => matrix_family_bilinear_form ξ η - √(dist z z' ^ 2 + isi_100 ξ ^ 2 - 2 * (estimate_of_single_depth_weight s z' ξ - estimate_of_single_depth_weight s z ξ)) * isi_100 η)
    (G := fun _ η => estimate_of_single_depth_weight s z' η - estimate_of_single_depth_weight s z η) (by unfold matrix_family_bilinear_form isi_100; fun_prop) (by fun_prop)
    (fun f c c' => PolynomialMeasures.orbit_pairing_lower_bound c c' f s z z') ξ η
theorem recursive_weight_estimate (h : dist z z' * isi_100 ξ ≤ estimate_of_single_depth_weight s z' ξ - estimate_of_single_depth_weight s z ξ) :
    dist z z' * matrix_family_bilinear_form ξ η ≤ isi_100 ξ * (estimate_of_single_depth_weight s z' η - estimate_of_single_depth_weight s z η) := by
  rcases (matrix_norm_nonneg ξ).eq_or_lt with h0 | h0
  · obtain rfl := gauge_eq_zero_iff.1 h0.symm; simp
  have e := single_depth_weight_difference_ge ((dist z z' / isi_100 ξ).toNNReal • ξ) η s z z'
  have hΔ : estimate_of_single_depth_weight s z' ξ - estimate_of_single_depth_weight s z ξ = dist z z' * isi_100 ξ := le_antisymm (by simpa [dist_comm] using weight_sub_le_dist_mul_sqrt ξ s z' z) h
  rw [bilinear_form_smul_left, gauss_valuation_smul, single_depth_weight_smul, single_depth_weight_smul, ← mul_sub, hΔ, Real.coe_toNNReal _ (div_nonneg dist_nonneg h0.le),
    div_mul_cancel₀ _ h0.ne', div_mul_eq_mul_div] at e
  rw [show dist z z' ^ 2 + dist z z' ^ 2 - 2 * (dist z z' / isi_100 ξ * (dist z z' * isi_100 ξ)) = 0 by field_simp; ring,
    Real.sqrt_zero, zero_mul, sub_zero, div_le_iff₀ h0] at e
  linarith
section
variable {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
  (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A)
theorem hom_apply_fiber : (ξ.hom φ hφ).exi_113 s = Fin_101.map_mem_cone_of_maps_generators φ hφ (ξ.exi_113 s) := rfl
theorem depth_weight_map : estimate_of_single_depth_weight s (Fin_101.map_mem_cone_of_maps_generators φ hφ z) (ξ.hom φ hφ) = estimate_of_single_depth_weight s z ξ := by
  rw [estimate_of_single_depth_weight, estimate_of_single_depth_weight, hom, Mri_100.filtration_degree_pullback]; exact congrArg (Mri_100.filtration_degree · ξ) (funext (IterateGrowthBounds.depth_weight_map φ hφ s z))
end
theorem finite_fiber_matrix_action [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.exists_polynomial_mobius_transform γ).exi_113 s = ξ.exi_113 (γ • s) := rfl
theorem depth_weight_transform [DecidableEq K] (γ : GL (Fin 2) K) : matrix_family_bilinear_form (ξ.exists_polynomial_mobius_transform γ) (η.exists_polynomial_mobius_transform γ) = matrix_family_bilinear_form ξ η ∧ (ξ.exists_polynomial_mobius_transform γ).ideal_tuple_condition = ξ.ideal_tuple_condition ∧
    estimate_of_single_depth_weight s z (ξ.exists_polynomial_mobius_transform γ) = estimate_of_single_depth_weight (γ • s) z ξ := by
  refine ⟨Mri_100.bilinear_form_transfer _ _ _ (fun a b => (IterateGrowthBounds.exists_polynomial_mobius_transform γ).map_inf a b) ξ η,
    lintegral_congr fun a => IterateGrowthBounds.mobius_preserves_coefficient_bound_1 γ _, ?_⟩
  exact (Mri_100.filtration_degree_pullback _ _ _ _ ξ).trans (congrArg (Mri_100.filtration_degree · ξ) (funext (IterateGrowthBounds.depth_weight_mobius_action γ s z)))
theorem finite_fiber_shift_eq : ξ.frobenius_scaling_of_pow_mem_subring.exi_113 s = ξ.exi_113 (Λ.up 1 s) := Mri_100.ext (funext fun _ => IterateGrowthBounds.frobenius_scaling_apply _ s)
theorem depth_weight_frobenius_scaling : matrix_family_bilinear_form ξ.frobenius_scaling_of_pow_mem_subring η.frobenius_scaling_of_pow_mem_subring = matrix_family_bilinear_form ξ η ∧ ξ.frobenius_scaling_of_pow_mem_subring.ideal_tuple_condition = Λ.q * ξ.ideal_tuple_condition ∧
    estimate_of_single_depth_weight s ((Λ.q : ℝ≥0) • z) ξ.frobenius_scaling_of_pow_mem_subring = Λ.q * estimate_of_single_depth_weight (Λ.up 1 s) z ξ := by
  refine ⟨Mri_100.bilinear_form_transfer _ _ _ (fun a b => IterateGrowthBounds.frobenius_scaling_of_pow_mem_subring.map_inf a b) ξ η, ?_, ?_⟩
  · rw [ideal_tuple_condition, ideal_tuple_condition, ← lintegral_const_mul' _ _ (by simp)]; exact lintegral_congr fun a => IterateGrowthBounds.frobenius_coefficient_bound _
  · exact (Mri_100.filtration_degree_pullback _ _ _ _ ξ).trans
      ((congrArg (Mri_100.filtration_degree · ξ) (funext (IterateGrowthBounds.frobenius_depth_weight s z))).trans (Mri_100.filtration_degree_const_mul _ _ ξ))
theorem integral_test_invariant {N : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M N) :
    matrix_family_bilinear_form ξ η ≤ matrix_family_bilinear_form (ξ.siegel_value_le_of_polynomial_map d) (η.siegel_value_le_of_polynomial_map d) ∧ isi_100 (ξ.siegel_value_le_of_polynomial_map d) = isi_100 ξ :=
  Mri_100.pairing_le_and_norm_eq (IterateGrowthBounds.siegel_value_le_of_polynomial_map d) (IterateGrowthBounds.val_siegel_value d) (IterateGrowthBounds.siegel_map_top d) ξ η
end TranscendentalParameter
end weighted_atlas_transform
end Ari_102
