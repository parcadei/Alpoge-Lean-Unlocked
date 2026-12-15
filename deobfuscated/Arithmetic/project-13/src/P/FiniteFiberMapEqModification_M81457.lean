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
omit [Infinite K] in
private theorem scaled_pair_sum_tendsto (v : OnePoint K) : Tendsto (PolynomialMeasures_2.scaled_pair_sum (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) · (z v)) atTop (𝓝 (z v)) :=
  PolynomialMeasures_2.scaled_pair_sum_tendsto _ (Fact.out : p.Prime).one_lt _
theorem frobenius_parameters_converge : Tendsto (fun f => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q f)⁻¹ •
    (backward_orbit_data (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) N z f).exi_107.backward_orbit_parameter (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f) atTop (𝓝 (linear_relation_space p N z)) :=
  haveI := Mri_100.exists_field_model_of_saturation (L := IterateGrowthBounds (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) M)
  haveI : Nonempty (scalar_extension_condition_1 p M) := ⟨0⟩
  (weighted_atlas_transform.PolynomialMeasures_2.cauchy_of_extremal_pointwise_limit (PolynomialMeasures_2.extremal_growth_scaled_pair_sum _ N z) fun v _ => scaled_pair_sum_tendsto p z v).tendsto_limUnder
theorem finite_fiber_map_eq_modification (s : OnePoint K) : (linear_relation_space p N z).exi_113 s = finite_point_modification p N z s := by
  have exists_eval_growth_lipschitz := Mri_100.lipschitz_with_one_pullback (IterateGrowthBounds.ev (Λ := ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (M := M) s) (IterateGrowthBounds.eval_aeval_eq s) (IterateGrowthBounds.top_filtration_apply s)
  exact tendsto_nhds_unique (((exists_eval_growth_lipschitz.continuous.tendsto _).comp (frobenius_parameters_converge p N z)).congr fun f =>
    PolynomialMeasures_2.fiber_weight_eq_backward_orbit _ N z f s) (tendsto_finite_point_modification_1 p N z s)
theorem transcendental_submodule_condition : TranscendentalParameter.ExtremalGrowthParameter N z (linear_relation_space p N z) :=
  weighted_atlas_transform.PolynomialMeasures_2.extremal_of_tendsto (PolynomialMeasures_2.extremal_growth_scaled_pair_sum _ N z) (fun v _ => scaled_pair_sum_tendsto p z v) (frobenius_parameters_converge p N z)
theorem finite_modification_invariant (s : OnePoint K) : isi_100 (linear_relation_space p N z) = isi_100 (finite_point_modification p N z s) := by rw [← finite_fiber_map_eq_modification, TranscendentalParameter.integrality_invariant_under_modification_1]
theorem relation_space_pair [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) :
    linear_relation_space p {a, b} z = TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (z a ⊞₂ z b) :=
  TranscendentalParameter.ext_of_fiber_eq _ _ fun s => by rw [finite_fiber_map_eq_modification, finite_modification_pair p z s h, TranscendentalParameter.recover_lattice_coordinate]
theorem marked_fiber_dichotomy_of_val_le_two {a b : OnePoint K} (h : a ≠ b) (x y : BoundedLieFiltration M) {ξ : scalar_extension_condition_1 p M} (hξ : ξ.transcendental_parameter_condition) :
    TranscendentalParameter.estimate_of_single_depth_weight a x ξ + TranscendentalParameter.estimate_of_single_depth_weight b y ξ - ξ.coefficient_bound_of_algebraic_independence ≤ matrix_family_bilinear_form ξ (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (x ⊞₂ y)) := by
  classical
  have := (transcendental_submodule_condition p {a, b} fun v => if v = a then x else y).le ξ hξ
  rw [relation_space_pair p _ h, TranscendentalParameter.PolynomialGrowthFiltration, Finset.sum_pair h] at this
  simpa only [ite_true, h.symm, ite_false] using this
theorem measure_hom_scalar_extension {M' : Fin_101.{0} K} (φ : M.toint_102.Hom M'.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := M') (φ.app Unit A) = Fin_101.eta_100 A) :
    linear_relation_space p N (fun v => Fin_101.map_mem_cone_of_maps_generators φ hφ (z v)) = (linear_relation_space p N z).hom φ hφ :=
  TranscendentalParameter.ext_of_fiber_eq _ _ fun s => by rw [finite_fiber_map_eq_modification, measure_hom_of_singleton_bounds, TranscendentalParameter.hom_apply_fiber, finite_fiber_map_eq_modification]
theorem specialization_smul_sum {n n' : BoundedLieFiltration M} (hn : Mri_100.compatible_ring_filtrations n n') (hk : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (z v)) (a : OnePoint K → ℝ≥0) :
    linear_relation_space p N (fun v => z v ⊞₂ a v • n) = linear_relation_space p N z ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ ((∑ v ∈ N, a v) • n) := by
  set m := (∑ v ∈ N, a v) • n
  have const : ∀ s s', matrix_family_bilinear_form (finite_point_modification p N z s) m = matrix_family_bilinear_form (finite_point_modification p N z s') m := fun s s' => by
    have sum := finite_modification_basepoint_independent p N (fun v => z v ⊞₂ a v • n) s s'
    rw [finite_modification_add_smul p N z s hn hk, finite_modification_add_smul p N z s' hn hk] at sum
    have := norm_add_sq_1 (finite_point_modification p N z s) m
    rw [sum, norm_add_sq_1, finite_modification_basepoint_independent p N z s s'] at this
    linarith
  refine TranscendentalParameter.ext_of_fiber_eq _ _ fun s => ?_
  have tangent_finrank_eq_trdeg_of_adjoin_eq_top := (linear_relation_space p N z).tendsto_specialized_pairing (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ m)
  simp only [finite_fiber_map_eq_modification, TranscendentalParameter.recover_lattice_coordinate, const _ s] at tangent_finrank_eq_trdeg_of_adjoin_eq_top
  rw [TranscendentalParameter.fiber_add, finite_fiber_map_eq_modification, finite_fiber_map_eq_modification, TranscendentalParameter.recover_lattice_coordinate, finite_modification_add_smul p N z s hn hk]
  rw [finite_fiber_map_eq_modification, TranscendentalParameter.recover_lattice_coordinate]
  exact (tendsto_nhds_unique tendsto_const_nhds tangent_finrank_eq_trdeg_of_adjoin_eq_top).le

theorem single_depth_scaled_estimate (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (ξ : ℝ≥0) (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (η : scalar_extension_condition_1 p M) : matrix_family_bilinear_form (linear_relation_space p N z) η / ξ ≤ TranscendentalParameter.estimate_of_single_depth_weight s (ξ⁻¹ • finite_point_modification p N z s) η :=
  PolynomialMeasures_2.orbit_weight_limit_bound _ N z (frobenius_parameters_converge p N z) h2 hs (tendsto_finite_point_modification_1 p N z s) hξ h0 η
private theorem normalized_modification_bound (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (η : scalar_extension_condition_1 p M) :
    matrix_family_bilinear_form (linear_relation_space p N z) η / ((N.card - 2 : ℕ) : ℝ≥0) ≤ TranscendentalParameter.estimate_of_single_depth_weight s (((N.card - 2 : ℕ) : ℝ≥0)⁻¹ • finite_point_modification p N z s) η :=
  single_depth_scaled_estimate p N z (by omega) hs _ (by rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_two])
    (Nat.cast_ne_zero.2 (by omega)) η
theorem relation_space_dist_bound {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') :
    dist ((linear_relation_space p N z).siegel_value_le_of_polynomial_map d) (linear_relation_space p N fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) ^ 2 ≤
      isi_100 (linear_relation_space p N fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) ^ 2 - isi_100 (linear_relation_space p N z) ^ 2 := by
  have H := transcendental_submodule_condition p N z
  obtain ⟨fin, deg⟩ := TranscendentalParameter.measure_preserving_coordinate_transport N z d H.fin
  have growth_sub_sq_le_sub_dist_sq := (transcendental_submodule_condition p N fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)).growth_sub_sq_le_sub_dist_sq fin
  rw [(TranscendentalParameter.integral_test_invariant _ (linear_relation_space p N z) d).2] at growth_sub_sq_le_sub_dist_sq
  linarith [H.eq]
private theorem linear_relation_difference_bound {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') (h3 : 3 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) : isi_100 (linear_relation_space p N z) ^ 2 - (N.card - 2) * (isi_100 (linear_relation_space p N z) *
      (isi_100 (linear_relation_space p N fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) - isi_100 (linear_relation_space p N z))) ≤
        matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (finite_point_modification p N z s)) (((linear_relation_space p N z).siegel_value_le_of_polynomial_map d).exi_113 s) := by
  classical
  have H := transcendental_submodule_condition p N z
  have matrix_reduction_of_auxiliary_bounds := normalized_modification_bound p N z h3 hs (linear_relation_space p N z)
  set κ : ℝ≥0 := ((N.card - 2 : ℕ) : ℝ≥0)
  have hκ : (κ : ℝ) = N.card - 2 := by rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_two]
  have pos : (0 : ℝ) < κ := NNReal.coe_pos.2 (Nat.cast_pos.2 (by omega))
  obtain ⟨fin, deg⟩ := TranscendentalParameter.measure_preserving_coordinate_transport (insert s N) (Function.update z s (κ⁻¹ • finite_point_modification p N z s)) d H.fin
  have off : ∀ v ∈ N, Function.update z s (κ⁻¹ • finite_point_modification p N z s) v = z v := fun v wed_100 =>
    Function.update_of_ne (ne_of_mem_of_not_mem wed_100 hs) _ _
  rw [weighted_atlas_transform.PolynomialMeasures_2.growth_filtration_insert hs off, weighted_atlas_transform.PolynomialMeasures_2.growth_filtration_insert hs fun v wed_100 => congrArg d.adjoint_sub_eq_smul_imaginary_unit (off v wed_100), Function.update_self,
    H.eq] at deg
  have le := ((transcendental_submodule_condition p N fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)).le _ fin).trans ((le_abs_self _).trans (abs_bilinear_form_le_1 ..))
  have fib := ((linear_relation_space p N z).siegel_value_le_of_polynomial_map d).depth_weight_le_pairing s (d.adjoint_sub_eq_smul_imaginary_unit (κ⁻¹ • finite_point_modification p N z s))
  rw [(TranscendentalParameter.integral_test_invariant _ (linear_relation_space p N z) d).2] at le
  rw [d.action_smul, bilinear_form_smul_left, NNReal.coe_inv, ← div_eq_inv_mul, ← d.action_smul] at fib
  rw [pairing_self_eq_norm_sq] at matrix_reduction_of_auxiliary_bounds
  rw [← hκ, ← div_le_div_iff_of_pos_right pos, sub_div, mul_div_cancel_left₀ _ pos.ne']
  linarith
theorem relation_space_insert_bound {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) :
    let S := isi_100 (finite_point_modification p N z s)
    let S' := isi_100 (finite_point_modification p N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) s)
    dist (d.adjoint_sub_eq_smul_imaginary_unit (finite_point_modification p N z s)) (finite_point_modification p N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) s) ≤
      √(2 * (N.card - 2) * (S * (S' - S))) + √(S' ^ 2 - S ^ 2) := by
  intro S S'
  have key := linear_relation_difference_bound p N z d h3 hs
  have has_100 := relation_space_dist_bound p N z d
  rw [finite_modification_invariant p N z s, finite_modification_invariant p N _ s] at key has_100
  refine (dist_triangle _ (((linear_relation_space p N z).siegel_value_le_of_polynomial_map d).exi_113 s) _).trans
    (add_le_add (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_))
  · rw [dist_sq_eq_symm_integral, d.integral_test_invariant_2, TranscendentalParameter.integrality_invariant_under_modification_1, (TranscendentalParameter.integral_test_invariant _ (linear_relation_space p N z) d).2, finite_modification_invariant p N z s]
    linarith
  · rw [← finite_fiber_map_eq_modification]
    exact (pow_le_pow_left₀ dist_nonneg (TranscendentalParameter.controlled_differential_dist_le ..) 2).trans has_100
theorem adjoint_finite_point_modification {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N)
    (h : isi_100 (finite_point_modification p N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) s) ≤ isi_100 (finite_point_modification p N z s)) :
    d.adjoint_sub_eq_smul_imaginary_unit (finite_point_modification p N z s) = finite_point_modification p N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) s := by
  have h₁ := relation_space_insert_bound p N z d h3 hs
  have h₂ := le_antisymm h (finite_modification_integrality p N z s d s)
  simp only [h₂, sub_self, mul_zero, Real.sqrt_zero, add_zero] at h₁
  exact dist_le_zero.1 h₁
end Ari_102.PrimeLocalAnalysis
