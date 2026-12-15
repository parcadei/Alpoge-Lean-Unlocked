module

public import P.Core_M53727
public import P.Core_M09732
public import P.PlaneMeasureUpperRectangle_M00392
import P.ContinuousAtMatrixScale_M47454
import P.IntegrableMulOnFundamentalInterval_M03214
import P.MulVolumeBallLeLintegralOfCircleAverag_M13674

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace Ari_102.GaussSumFactorizationData
open MetricCone
universe u

theorem plane_measure_first_marginal (p q r : ℝ) : (plane_measure p q r).map Prod.fst = (gaussianReal 0 1).map fun z => p * z := by
  have fst := Measure.map_fst_prod (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
  rw [measure_univ, one_smul] at fst
  rw [plane_measure, Measure.map_map measurable_fst (by fun_prop), ← fst, Measure.map_map (by fun_prop) measurable_fst,
    fst]
  rfl

theorem binary_weight_eq_parameter {K : Type} [Field K] {M : Fin_101.{u} K} (hm : M.paired_integrals_eq_diagonal = 1) (y : M.F) {y' : M.F}
    (h0 : y'.mul_volume_ball_le_lintegral_of_circle_average = 0) (ϑ : ℝ) :
    differentiable_at_jacobian_det (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂Mri_100.theta_add_two_smul y y' := by
  have snd := Mri_100.integrable_snd_1 y y'
  have lift_invariant_family : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (Mri_100.theta_add_two_smul y y') := snd.add (integrable_const ϑ)
  have exists_large_parameter_threshold : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (Mri_100.theta_add_two_smul y y') :=
    ContinuousAverages.int_107 ((Mri_100.integrable_fst_joint_measure y y').sub snd) ϑ
  have split : ∀ p : ℝ × ℝ, max p.1 (p.2 + ϑ) = (p.2 + ϑ) + max (p.1 - p.2 - ϑ) 0 := fun p => by
    rw [← max_add_add_left]
    congr 1 <;> ring
  simp only [integral_max_shift_eq hm, split]
  rw [integral_add lift_invariant_family exists_large_parameter_threshold, integral_add snd (integrable_const ϑ), ← Mri_100.integral_snd_eq, h0, integral_const,
    Mri_100.pair_measure_univ, Fin_101.weight_integral_eq_double_sum, hm, one_smul, zero_add]

variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {K : Type} [Field K] {M : Fin_101.{u} K} {Q : configuration_space N → Prop}
  {F : configuration_space N → M.F} (h : configuration_function_condition Q F) {I : Finset N} {x x' : configuration_space N}
include h

theorem exists_planar_distance_coordinates (hx : Q x) (hx' : Q x') (hc : configuration_space.agree_on_finset I x x') :
    ∃ q r, Mri_100.theta_add_two_smul (F x) (F x') = plane_measure x.norm q r ∧ configuration_space.configuration_dist I x x' ^ 2 = (x.norm - q) ^ 2 + r ^ 2 := by
  have cs := configuration_space.pairing_cauchy_schwarz hc.1 hc.2.1
  rw [← hc.1.norm_sq_eq_self_pairing, ← hc.2.1.norm_sq_eq_self_pairing] at cs
  obtain ⟨-, h₂, h₃⟩ := MatrixMeasure.sqrt_gram_decomposition (sq_nonneg _) (sq_nonneg _) cs
  rw [Real.sqrt_sq x.place_norm_nonneg] at h₂ h₃
  refine ⟨_, _, Mri_100.joint_measure_eq_of_upper_rectangles _ _ fun a b => (plane_measure_upper_rectangle _ _ _ a b).trans
    (h I x x' hx hx' hc _ _ _ hc.1.norm_sq_eq_self_pairing h₂ (h₃.trans hc.2.1.norm_sq_eq_self_pairing) a b).symm, ?_⟩
  rw [configuration_space.dist_sq_eq_pairing_1 hc.1 hc.2.1, ← hc.1.norm_sq_eq_self_pairing, ← hc.2.1.norm_sq_eq_self_pairing]
  linear_combination 2 * h₂ - h₃

theorem galois_family_estimate (hx : Q x) (hx' : Q x') (hc : configuration_space.agree_on_finset I x x') :
    dist (F x) (F x') = configuration_space.configuration_dist I x x' := by
  obtain ⟨q, r, law, sq⟩ := exists_planar_distance_coordinates h hx hx' hc
  refine (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 ?_
  rw [Mri_100.frame_dist_sq_eq_integral, law, plane_measure_variance_difference, ← sq, configuration_space.configuration_dist]

theorem law_eq_scaled_gaussian (hx : Q x) (hI : x.FiniteLeftContinuousFiltration I) : (F x).exists_computable_theta_level = (gaussianReal 0 1).map fun z => x.norm * z := by
  have self := hI.weighted_evaluation_set_inclusion one_pos one_pos
  rw [configuration_space.weighted_scale_one] at self
  obtain ⟨q, r, law, -⟩ := exists_planar_distance_coordinates h hx hx self
  rw [Mri_100.exists_computable_theta_level, law, plane_measure_first_marginal]

theorem projection_coloring_eq (hx : Q x) (hI : x.FiniteLeftContinuousFiltration I) : (F x).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  rw [Mri_100.mul_volume_ball_le_lintegral_of_circle_average, law_eq_scaled_gaussian h hx hI, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]

theorem witt_matrix_residue_comparison (hx : Q x) (hI : x.FiniteLeftContinuousFiltration I) : isi_100 (F x) = x.norm := by
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  refine (sq_eq_sq₀ (matrix_norm_nonneg _) x.place_norm_nonneg).1 ?_
  rw [Mri_100.norm_sq_eq_integral_sq, law_eq_scaled_gaussian h hx hI, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, second, mul_one]

theorem eventually_bounded_matrix_ratio (hx : Q x) (hI : x.FiniteLeftContinuousFiltration I) (b : ℝ) : Fin_101.eta_100 ((F x).step b) = matrix_scale_bound x.norm b := by
  rw [← Fin_101.val_eq_ratio_multiplier, ← Mri_100.measure_ici_eq_step, law_eq_scaled_gaussian h hx hI, is_admissible_residue_matrix.gaussian_scale_tail]

theorem map_eq_zero_of_condition (h₀ : Q configuration_space.exists_bounded_local_ideal_expansion) : F configuration_space.exists_bounded_local_ideal_expansion = 0 :=
  gauge_eq_zero_iff.1 ((witt_matrix_residue_comparison h h₀ (configuration_space.empty_configuration_filtration (I := ∅))).trans configuration_space.base_configuration_norm_zero)

theorem independent_sum_matrix_estimate (hx : Q x) (hx' : Q x') (hc : configuration_space.agree_on_finset I x x') : matrix_family_bilinear_form (F x) (F x') = configuration_space.pairing_eq_weighted_sum I x x' := by
  rw [matrix_family_bilinear_form, witt_matrix_residue_comparison h hx hc.1, witt_matrix_residue_comparison h hx' hc.2.1, galois_family_estimate h hx hx' hc, configuration_space.dist_sq_eq_pairing_1 hc.1 hc.2.1, hc.1.norm_sq_eq_self_pairing,
    hc.2.1.norm_sq_eq_self_pairing]
  ring

theorem weighted_scale_eval (hQ : ConfigurationCone Q) (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.eval_weighted_homogeneous_scale ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have chain := hI.weighted_evaluation_set_inclusion pos one_pos
  have exists_uniform_weight_relation := hI.dist_scaled_eq_abs_sub_mul_norm pos one_pos
  rw [configuration_space.weighted_scale_one] at chain exists_uniform_weight_relation
  refine is_admissible_residue_matrix.eq_smul_of_norm_dist ?_ ?_
  · rw [witt_matrix_residue_comparison h (hQ.scale hx pos) (hI.eval_weighted_homogeneous_scale pos), witt_matrix_residue_comparison h hx hI, (hQ.plus hx).norm_scale_1 pos]
  · rw [galois_family_estimate h (hQ.scale hx pos) hx chain, exists_uniform_weight_relation, witt_matrix_residue_comparison h hx hI]

theorem configuration_threshold_eq_add (hm : M.paired_integrals_eq_diagonal = 1) (hx : Q x) (hx' : Q x') (hc : configuration_space.agree_on_finset I x x') (ϑ : ℝ) :
    configuration_measure F (DerivationEmbeddingInvariance.exi_114 x x' ϑ) = ϑ + scale_threshold_1 (configuration_space.configuration_dist I x x') ϑ := by
  obtain ⟨q, r, law, sq⟩ := exists_planar_distance_coordinates h hx hx' hc
  rw [← plane_integral_eq_threshold sq, ← law, ← binary_weight_eq_parameter hm _ (projection_coloring_eq h hx' hc.2.1), theta_functional_eq]
  simp only [DerivationEmbeddingInvariance.exi_114, apply_ite F]

theorem lift_pairing_eq_smul {w y z : configuration_space N} (hw : Q w) (hy : Q y) (hz : Q z) (coordinate_exponent_2 : configuration_space.agree_on_finset I w y)
    (wz : configuration_space.agree_on_finset I w z) (yz : configuration_space.agree_on_finset I y z) {ϱ : ℝ≥0}
    (add : ∀ u, u.FiniteLeftContinuousFiltration I → configuration_space.pairing_eq_weighted_sum I w u = ϱ * configuration_space.pairing_eq_weighted_sum I z u + configuration_space.pairing_eq_weighted_sum I y u) :
    F w = (ϱ • F z) ⊞₂ F y := by
  have ww := add w coordinate_exponent_2.1
  have specialize_coefficients := add y coordinate_exponent_2.2.1
  have specialize_integer_variables := add z wz.2.1
  rw [configuration_space.weighted_pairing_comm_1 I z w, configuration_space.weighted_pairing_comm_1 I y w] at ww
  rw [configuration_space.weighted_pairing_comm_1 I y z] at specialize_integer_variables
  have box : isi_100 ((ϱ • F z) ⊞₂ F y) ^ 2 = configuration_space.pairing_eq_weighted_sum I w w := by
    rw [norm_add_sq_1, gauss_valuation_smul, mul_pow, bilinear_form_smul_left, witt_matrix_residue_comparison h hz yz.2.1, witt_matrix_residue_comparison h hy yz.1, independent_sum_matrix_estimate h hz hy yz.symm,
      yz.1.norm_sq_eq_self_pairing, yz.2.1.norm_sq_eq_self_pairing, ww, specialize_coefficients, specialize_integer_variables]
    ring
  refine add_of_eventual_residue_model (le_of_eq ((sq_eq_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 ?_)) (le_of_eq ?_)
  · rw [box, witt_matrix_residue_comparison h hw coordinate_exponent_2.1, coordinate_exponent_2.1.norm_sq_eq_self_pairing]
  · rw [box, matrix_family_bilinear_form_smul_right, independent_sum_matrix_estimate h hw hz wz, independent_sum_matrix_estimate h hw hy coordinate_exponent_2, ww]

end Ari_102.GaussSumFactorizationData
