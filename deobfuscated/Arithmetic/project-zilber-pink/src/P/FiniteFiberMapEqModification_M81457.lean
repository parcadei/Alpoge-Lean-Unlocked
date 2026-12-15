module
public import P.ExtremalGrowthParameter_M95702
public import P.PrimePowPos_M23016
import P.ContDiffAtComplexLinearApply_M25508

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev scalar_extension_condition_1 (M : Fin_101.{0} K) := TranscendentalParameter (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) M
def linear_relation_space (N : Finset (OnePoint K)) (z : OnePoint K → BoundedLieFiltration M) : scalar_extension_condition_1 p M :=
  haveI : Nonempty (scalar_extension_condition_1 p M) := ⟨0⟩
  limUnder atTop fun f => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q f)⁻¹ • (backward_orbit_data (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) N z f).exi_107.backward_orbit_parameter (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → BoundedLieFiltration M)
theorem frobenius_parameters_converge : Tendsto (fun f => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q f)⁻¹ •
    (backward_orbit_data (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) N z f).exi_107.backward_orbit_parameter (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f) atTop (𝓝 (linear_relation_space p N z)) :=
  (Ari_102.weighted_atlas_transform.PolynomialMeasures_2.cauchy_of_extremal_pointwise_limit (fun f => PolynomialMeasures_2.extremal_growth_scaled_pair_sum _ N z f)
    fun v _ => PolynomialMeasures_2.scaled_pair_sum_tendsto _ (Fact.out : p.Prime).one_lt (z v)).tendsto_limUnder
theorem finite_fiber_map_eq_modification (s : OnePoint K) : (linear_relation_space p N z).exi_113 s = finite_point_modification p N z s := by
  have hf : LipschitzWith 1 (fun ξ : scalar_extension_condition_1 p M => ξ.exi_113 s) := LipschitzWith.mk_one fun ξ η => TranscendentalParameter.controlled_differential_dist_le ξ η s
  exact tendsto_nhds_unique (((hf.continuous.tendsto _).comp (frobenius_parameters_converge p N z)).congr
    fun f => PolynomialMeasures_2.fiber_weight_eq_backward_orbit _ N z f s) (tendsto_finite_point_modification_1 p N z s)
theorem transcendental_submodule_condition : TranscendentalParameter.ExtremalGrowthParameter N z (linear_relation_space p N z) :=
  Ari_102.weighted_atlas_transform.PolynomialMeasures_2.extremal_of_tendsto (fun f => PolynomialMeasures_2.extremal_growth_scaled_pair_sum _ N z f)
    (fun v _ => PolynomialMeasures_2.scaled_pair_sum_tendsto _ (Fact.out : p.Prime).one_lt (z v)) (frobenius_parameters_converge p N z)
theorem finite_modification_invariant (s : OnePoint K) : isi_100 (linear_relation_space p N z) = isi_100 (finite_point_modification p N z s) := by
  rw [← finite_fiber_map_eq_modification p N z s, TranscendentalParameter.integrality_invariant_under_modification_1]
theorem relation_space_pair [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) :
    linear_relation_space p {a, b} z = TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (z a ⊞₂ z b) :=
  TranscendentalParameter.ext_of_fiber_eq _ _ fun s => by rw [finite_fiber_map_eq_modification, finite_modification_pair p z s h, TranscendentalParameter.recover_lattice_coordinate]
theorem marked_fiber_dichotomy_of_val_le_two {a b : OnePoint K} (h : a ≠ b) (x y : BoundedLieFiltration M) {ξ : scalar_extension_condition_1 p M} (hξ : ξ.transcendental_parameter_condition) :
    TranscendentalParameter.estimate_of_single_depth_weight a x ξ + TranscendentalParameter.estimate_of_single_depth_weight b y ξ - ξ.coefficient_bound_of_algebraic_independence ≤ matrix_family_bilinear_form ξ (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (x ⊞₂ y)) := by
  classical
  have H := (transcendental_submodule_condition p {a, b} fun v => if v = a then x else y).le ξ hξ
  rw [relation_space_pair p _ h] at H
  simpa [TranscendentalParameter.PolynomialGrowthFiltration, Finset.sum_pair h, h.symm] using H
theorem measure_hom_scalar_extension {M' : Fin_101.{0} K} (φ : M.toint_102.Hom M'.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := M') (φ.app Unit A) = Fin_101.eta_100 A) :
    linear_relation_space p N (fun v => Fin_101.map_mem_cone_of_maps_generators φ hφ (z v)) = (linear_relation_space p N z).hom φ hφ :=
  TranscendentalParameter.ext_of_fiber_eq _ _ fun s => by rw [finite_fiber_map_eq_modification, measure_hom_of_singleton_bounds, TranscendentalParameter.hom_apply_fiber, finite_fiber_map_eq_modification]
theorem specialization_smul_sum {n n' : BoundedLieFiltration M} (hn : Mri_100.compatible_ring_filtrations n n') (hk : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (z v)) (a : OnePoint K → ℝ≥0) :
    linear_relation_space p N (fun v => z v ⊞₂ a v • n) = linear_relation_space p N z ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ ((∑ v ∈ N, a v) • n) := by
  have height_linear_forms_le : ∑ v ∈ N, matrix_family_bilinear_form (z v) n ≤ matrix_family_bilinear_form (linear_relation_space p N z) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ n) := by
    rw [matrix_family_pairing_comm, ← TranscendentalParameter.pairing_eq_sum_local_pairings]; exact (transcendental_submodule_condition p N z).le _ (by simp [TranscendentalParameter.transcendental_parameter_condition, TranscendentalParameter.specialization_relation_vanishes])
  refine TranscendentalParameter.ext_of_fiber_eq _ _ fun s => ?_
  rw [TranscendentalParameter.fiber_add _ _ s ?_, finite_fiber_map_eq_modification, finite_fiber_map_eq_modification, TranscendentalParameter.recover_lattice_coordinate, finite_modification_add_smul p N z s hn hk a]
  rw [TranscendentalParameter.recover_lattice_coordinate, finite_fiber_map_eq_modification, TranscendentalParameter.filtration_transform_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ height_linear_forms_le) (NNReal.coe_nonneg _)
  have h0 := Finset.sum_add_distrib.symm.trans (Finset.sum_eq_zero fun v wed_100 => (Mri_100.compatible_ring_filtrations.weighted_condition_iff_elimination hn).1 (hk v wed_100))
  linarith [sum_pairing_le_modified_pairing p N z s n', Mri_100.compatible_ring_filtrations.bilinear_le_adjoint_transform hn (finite_point_modification p N z s)]

theorem single_depth_scaled_estimate (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (ξ : ℝ≥0) (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (η : scalar_extension_condition_1 p M) : matrix_family_bilinear_form (linear_relation_space p N z) η / ξ ≤ TranscendentalParameter.estimate_of_single_depth_weight s (ξ⁻¹ • finite_point_modification p N z s) η :=
  PolynomialMeasures_2.orbit_weight_limit_bound _ N z (frobenius_parameters_converge p N z) h2 hs (tendsto_finite_point_modification_1 p N z s) hξ h0 η
theorem relation_space_dist_bound {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') :
    dist ((linear_relation_space p N z).siegel_value_le_of_polynomial_map d) (linear_relation_space p N fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) ^ 2 ≤
      isi_100 (linear_relation_space p N fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) ^ 2 - isi_100 (linear_relation_space p N z) ^ 2 := by
  have H := transcendental_submodule_condition p N z
  obtain ⟨hfin, exists_weighted_homogeneous_monic_relation⟩ := TranscendentalParameter.measure_preserving_coordinate_transport N z d H.fin
  have hs := (transcendental_submodule_condition p N fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)).growth_sub_sq_le_sub_dist_sq hfin
  rw [(TranscendentalParameter.integral_test_invariant (linear_relation_space p N z) (linear_relation_space p N z) d).2] at hs
  linarith [H.eq]
private theorem linear_relation_space_difference {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') (h3 : 3 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) : isi_100 (linear_relation_space p N z) ^ 2 - (N.card - 2) * (isi_100 (linear_relation_space p N z) *
      (isi_100 (linear_relation_space p N fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) - isi_100 (linear_relation_space p N z))) ≤
        matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (finite_point_modification p N z s)) (((linear_relation_space p N z).siegel_value_le_of_polynomial_map d).exi_113 s) := by
  classical
  set c : ℝ≥0 := ((N.card - 2 : ℕ) : ℝ≥0)
  have hcR : (c : ℝ) = N.card - 2 := by
    simp only [c, NNReal.coe_natCast, Nat.cast_sub (by omega : 2 ≤ N.card), Nat.cast_ofNat]
  have hcpos : (0 : ℝ) < c := by simp [c]; omega
  have matrix_reduction_of_auxiliary_bounds := single_depth_scaled_estimate p N z (by omega) hs c hcR.ge (NNReal.coe_pos.1 hcpos).ne' (linear_relation_space p N z)
  rw [pairing_self_eq_norm_sq, div_le_iff₀ hcpos] at matrix_reduction_of_auxiliary_bounds
  have e : ∀ v ∈ N, Function.update z s (c⁻¹ • finite_point_modification p N z s) v = z v := fun v wed_100 =>
    Function.update_of_ne (by rintro rfl; exact hs wed_100) _ _
  have H := transcendental_submodule_condition p N z
  have D1 := Ari_102.weighted_atlas_transform.PolynomialMeasures_2.growth_filtration_insert hs e (linear_relation_space p N z)
  obtain ⟨hfin, exists_weighted_homogeneous_monic_relation⟩ := TranscendentalParameter.measure_preserving_coordinate_transport (insert s N) (Function.update z s (c⁻¹ • finite_point_modification p N z s)) d H.fin
  have D2 := Ari_102.weighted_atlas_transform.PolynomialMeasures_2.growth_filtration_insert hs (fun v wed_100 => congrArg d.adjoint_sub_eq_smul_imaginary_unit (e v wed_100)) ((linear_relation_space p N z).siegel_value_le_of_polynomial_map d)
  simp only [Function.update_self] at D1 D2
  have cf := TranscendentalParameter.depth_weight_le_pairing (ξ := (linear_relation_space p N z).siegel_value_le_of_polynomial_map d) (s := s) (z := d.adjoint_sub_eq_smul_imaginary_unit (c⁻¹ • finite_point_modification p N z s))
  rw [d.action_smul, bilinear_form_smul_left, NNReal.coe_inv, le_inv_mul_iff₀ hcpos] at cf
  have hle := (transcendental_submodule_condition p N fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)).le _ hfin
  have hcs := (le_abs_self _).trans (abs_bilinear_form_le_1 ((linear_relation_space p N z).siegel_value_le_of_polynomial_map d) (linear_relation_space p N fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)))
  rw [(TranscendentalParameter.integral_test_invariant (linear_relation_space p N z) (linear_relation_space p N z) d).2] at hcs
  rw [d.action_smul] at D2
  rw [← hcR]
  nlinarith [H.eq, hcpos.le]
theorem relation_space_insert_bound {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) :
    let S := isi_100 (finite_point_modification p N z s)
    let S' := isi_100 (finite_point_modification p N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) s)
    dist (d.adjoint_sub_eq_smul_imaginary_unit (finite_point_modification p N z s)) (finite_point_modification p N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) s) ≤
      √(2 * (N.card - 2) * (S * (S' - S))) + √(S' ^ 2 - S ^ 2) := by
  intro S S'
  have hip := linear_relation_space_difference p N z d h3 hs
  have h2 := relation_space_dist_bound p N z d
  rw [finite_modification_invariant p N z s, finite_modification_invariant p N _ s] at hip h2
  have h1 : dist (d.adjoint_sub_eq_smul_imaginary_unit (finite_point_modification p N z s)) (((linear_relation_space p N z).siegel_value_le_of_polynomial_map d).exi_113 s) ^ 2 ≤ 2 * (N.card - 2) * (S * (S' - S)) := by
    rw [dist_sq_eq_symm_integral, d.integral_test_invariant_2, TranscendentalParameter.integrality_invariant_under_modification_1, (TranscendentalParameter.integral_test_invariant (linear_relation_space p N z) (linear_relation_space p N z) d).2, finite_modification_invariant p N z s]
    linarith
  refine (dist_triangle _ _ _).trans (add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt h1)) ?_)
  rw [← finite_fiber_map_eq_modification]
  exact (TranscendentalParameter.controlled_differential_dist_le _ _ s).trans ((le_abs_self _).trans (Real.abs_le_sqrt h2))
theorem adjoint_finite_point_modification {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N)
    (h : isi_100 (finite_point_modification p N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) s) ≤ isi_100 (finite_point_modification p N z s)) :
    d.adjoint_sub_eq_smul_imaginary_unit (finite_point_modification p N z s) = finite_point_modification p N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) s := by
  have he : isi_100 (finite_point_modification p N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) s) = isi_100 (finite_point_modification p N z s) := le_antisymm h (finite_modification_integrality p N z s d s)
  simpa [he] using relation_space_insert_bound p N z d h3 hs
end Ari_102.PrimeLocalAnalysis
