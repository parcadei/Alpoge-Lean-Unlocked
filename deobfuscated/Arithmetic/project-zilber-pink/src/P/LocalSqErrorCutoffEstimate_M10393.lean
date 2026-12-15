import Mathlib
import P.TwistedRealPartCosineBound_M52711

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1.K

open Metric Set Module

noncomputable section

namespace continuous_derivative_bound_3

open mutual_dependence_and_separation_1

theorem local_sq_error_cutoff_estimate (h0 : complex_block_matrix) (hd : smooth_map_condition_1) (a : ℝ) :
    ∃ D, projections_preserve_neg_eigenspace D ∧ {z : ℂ | |z.re - a| ≤ 1 / 8 ∧ 20 ≤ z.im} ⊆ D.U := by
  set c0 := Complex.exp (complex_normalization_constant * a / 3) with hc0
  let O : Set ℂ := {z | |z.re - a| < 1 ∧ 12 < z.im}
  let K : Set ℂ := {z | |z.re - a| ≤ 1 ∧ 12 ≤ z.im}
  let h : ℂ → ℝ := fun z => (prod_ratio_le_of_pointwise_le z * c0).re - 2 * Real.exp (8 * Real.pi)
  let nn : ℂ → ℝ := fun z => (prod_ratio_le_of_pointwise_le z).re * (prod_ratio_le_of_pointwise_le z).re + (prod_ratio_le_of_pointwise_le z).im * (prod_ratio_le_of_pointwise_le z).im
  have h_cont_46 : Continuous fun z : ℂ => |z.re - a| :=
    continuous_abs.comp (Complex.continuous_re.sub continuous_const)
  have hO : IsOpen O := (isOpen_lt h_cont_46 continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hK : IsClosed K :=
    (isClosed_le h_cont_46 continuous_const).inter (isClosed_le continuous_const Complex.continuous_im)
  have PolynomialBranchConditions : O ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have differential_valuation_family_bound : ∀ z ∈ K, z ∈ EllipticFunctionArithmetic.matrix_point_compatibility := fun z hz => show 0 < z.im by linarith [hz.2]
  have cg : ContinuousOn prod_ratio_le_of_pointwise_le K :=
    fun z hz => ((h0.1 z (differential_valuation_family_bound z hz)).2.2.2.2.2.1).continuousAt.continuousWithinAt
  have ch : ContinuousOn h K :=
    (Complex.continuous_re.comp_continuousOn (cg.mul continuousOn_const)).sub continuousOn_const
  have cn : ContinuousOn nn K := by
    have a1 := Complex.continuous_re.comp_continuousOn cg
    have evr_100 := Complex.continuous_im.comp_continuousOn cg
    exact (a1.mul a1).add (evr_100.mul evr_100)
  let U : Set ℂ := {z | z ∈ O ∧ 0 < h z}
  have hU : IsOpen U := exists_finite_valuation_neighborhood hO (ch.mono PolynomialBranchConditions)
  have h_subset_97 : U ⊆ EllipticFunctionArithmetic.matrix_point_compatibility := fun z hz => differential_valuation_family_bound z (PolynomialBranchConditions hz.1)
  have hinj : InjOn prod_ratio_le_of_pointwise_le U := fun z hz w hw e => continuous_derivative_bound_3.inj h0 hz.1.2 hw.1.2 (by
    have shifted_commutator_sandwich_eq_zero := abs_lt.1 hz.1.1
    have mul_106 := abs_lt.1 hw.1.1
    rw [abs_lt]
    constructor <;> linarith) e
  have power_growth_estimate_of_le_pow : ∀ z ∈ U, prod_ratio_le_of_pointwise_le z ≠ 0 := fun z hz => (hom_100 h0 hz.1.2.le).2.2.1
  have polynomial_bound_by_sixth_power : ∀ z ∈ U, lift_compatibility_of_intertwining z ≠ 0 := by
    intro z hz
    obtain ⟨-, -, a3, -⟩ := pairing_bound_of_geometric_decay h0 hz.1.2.le
    have s0 := (hom_100 h0 hz.1.2.le).1
    have q := elliptic_product_pow_bound hz.1.2.le
    have k := one_sub_le_norm_1 a3
    have tendsto_inv_pow_at_top_zero : projection_relations_vanish z ≠ 0 := norm_pos_iff.1 (by linarith)
    exact div_ne_zero tendsto_inv_pow_at_top_zero (pow_ne_zero 3 s0)
  have pre := fermionic_vacuum_relations_of_nonvanishing h0 hd hU h_subset_97 hinj power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power
  have closed_of_homogeneous_reparametrization : (differential_family_on U).G ⊆ ((differential_family_on U).exists_spanning_families_of_power_bound dou_100).G :=
    fun g hg => mem_insert_of_mem _ (mem_insert_of_mem _ hg)
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, GeneratedDegreeBound (differential_family_on U) d f → GeneratedDegreeBound ((differential_family_on U).exists_spanning_families_of_power_bound dou_100) d f :=
    fun hf => mutual_dependence_and_separation_1.up (C := differential_family_on U) (D := (differential_family_on U).exists_spanning_families_of_power_bound dou_100) subset_rfl closed_of_homogeneous_reparametrization hf
  have p2' : differential_order_condition_1 ((differential_family_on U).exists_spanning_families_of_power_bound dou_100) 1 prod_ratio_le_of_pointwise_le := fun l => u (ana_101 U l)
  have h_loc_4351 : differential_order_condition_1 ((differential_family_on U).exists_spanning_families_of_power_bound dou_100) 1 lift_compatibility_of_intertwining := fun l => u (projection_eq_of_bracket_eq_zero U l)
  have dependent_pair_germ_bound : differential_order_condition_1 ((differential_family_on U).exists_spanning_families_of_power_bound dou_100) 1 dou_100 :=
    differential_order_iff_re_im.2 ⟨GeneratedDegreeBound.gen (mem_insert _ _), GeneratedDegreeBound.gen (mem_insert_of_mem _ (mem_insert _ _))⟩
  obtain ⟨transfer_invariant_valuation_predicate, gi⟩ := differential_order_iff_re_im.1 p2'
  obtain ⟨projective_line_zero_count, sum_imaginary_smul_eq⟩ := differential_order_iff_re_im.1 dependent_pair_germ_bound
  obtain ⟨hr, -⟩ := differential_order_iff_re_im.1 (phi_algebra_map_mul p2' (differential_order_const 0 c0))
  have h_loc_10426 : GeneratedDegreeBound ((differential_family_on U).exists_spanning_families_of_power_bound dou_100) 2 h := fg_adjoin_and_is_transcendence_basis (hr.mono (by norm_num)) (algebraic_relation_of_cofinite_specializations 2 _)
  have exists_factorial_unit_bound : GeneratedDegreeBound ((differential_family_on U).exists_spanning_families_of_power_bound dou_100) 2 nn := (transfer_invariant_valuation_predicate.mul transfer_invariant_valuation_predicate).add (gi.mul gi)
  have c := exists_finite_valuation_cover_2 (O := O) (K := K) (h := h) (nn := nn) hK PolynomialBranchConditions ch cn
    (fun z hz k => differential_elimination_bound h0 a hz.1 hz.2 k)
    (fun R => (isBounded_closedBall (x := (a : ℂ)) (r := 1 + R)).subset fun z hz => by
      rw [mem_closedBall, dist_eq_norm]
      have shifted_commutator_sandwich_eq_zero : (prod_ratio_le_of_pointwise_le z).re * (prod_ratio_le_of_pointwise_le z).re + (prod_ratio_le_of_pointwise_le z).im * (prod_ratio_le_of_pointwise_le z).im ≤ R := hz.2
      have mul_106 := complex_norm_square_expansion h0 hz.1.2
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := norm_sub_real_le_one_add_im a hz.1.2 hz.1.1
      linarith)
  have matrix_relation_complexity_bound : ∀ z ∈ U, HasDerivAt dou_100 (complex_normalization_constant * complex_transform z * (lift_compatibility_of_intertwining z * dou_100 z * dou_100 z / 3)) z :=
    fun z hz => coordinate_ratio_derivative h0 (h_subset_97 hz) (power_growth_estimate_of_le_pow z hz)
  have ex : determinant_product_equations ((differential_family_on U).exists_spanning_families_of_power_bound dou_100) := by
    refine ⟨fun z => lift_compatibility_of_intertwining z * dou_100 z, fun z => dou_100 z * dou_100 z, fun z => prod_ratio_le_of_pointwise_le z * prod_ratio_le_of_pointwise_le z, (a : ℂ),
      ![fun z => (prod_ratio_le_of_pointwise_le z * (starRingEnd ℂ) (dou_100 z)).re, fun z => (prod_ratio_le_of_pointwise_le z * (starRingEnd ℂ) (dou_100 z)).im,
        fun z => (dou_100 z * (starRingEnd ℂ) (dou_100 z)).re],
      phi_algebra_map_mul h_loc_4351 dependent_pair_germ_bound, phi_algebra_map_mul dependent_pair_germ_bound dependent_pair_germ_bound, phi_algebra_map_mul p2' p2', ?_, ?_, ?_, fun z hz => ?_⟩
    · intro z hz
      exact ((h0.1 z (h_subset_97 hz)).2.2.2.2.2.2.1.differentiableAt.mul
        (matrix_relation_complexity_bound z hz).differentiableAt).differentiableWithinAt
    · intro z hz
      exact ((matrix_relation_complexity_bound z hz).differentiableAt.mul (matrix_relation_complexity_bound z hz).differentiableAt).differentiableWithinAt
    · intro i
      fin_cases i
      · show GeneratedDegreeBound _ 2 (fun z => (prod_ratio_le_of_pointwise_le z * (starRingEnd ℂ) (dou_100 z)).re)
        exact map_sub_sum_zsmul (fun z => by simp [Complex.mul_re]) ((transfer_invariant_valuation_predicate.mul projective_line_zero_count).add (gi.mul sum_imaginary_smul_eq))
      · show GeneratedDegreeBound _ 2 (fun z => (prod_ratio_le_of_pointwise_le z * (starRingEnd ℂ) (dou_100 z)).im)
        exact map_sub_sum_zsmul (fun z => by simp [Complex.mul_im]; try ring) (fg_adjoin_and_is_transcendence_basis (gi.mul projective_line_zero_count) (transfer_invariant_valuation_predicate.mul sum_imaginary_smul_eq))
      · show GeneratedDegreeBound _ 2 (fun z => (dou_100 z * (starRingEnd ℂ) (dou_100 z)).re)
        exact map_sub_sum_zsmul (fun z => by simp [Complex.mul_re]) ((projective_line_zero_count.mul projective_line_zero_count).add (sum_imaginary_smul_eq.mul sum_imaginary_smul_eq))
    have h1 : 12 ≤ z.im := hz.1.2.le
    have h2 : |z.re - a| ≤ 1 := hz.1.1.le
    obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := cond_1 h0 a h1 h2
    obtain ⟨-, -, symmetric_shear_conjugation, hc, -⟩ := hom_100 h0 h1
    obtain ⟨-, -, -, -, -, n1, -⟩ := cusp_norm_bounds h0 h1
    have h_loc_20871 : ‖prod_ratio_le_of_pointwise_le z * (starRingEnd ℂ) (dou_100 z)‖ = 1 := by
      rw [norm_mul, Complex.norm_conj, ← norm_mul, hc, norm_one]
    refine ⟨by linear_combination (prod_ratio_le_of_pointwise_le z * dou_100 z + 1) * hc, c1, ?_, c2, fun e => ?_⟩
    · intro i
      fin_cases i
      · exact (Complex.abs_re_le_norm _).trans h_loc_20871.le
      · exact (Complex.abs_im_le_norm _).trans h_loc_20871.le
      · show |(dou_100 z * (starRingEnd ℂ) (dou_100 z)).re| ≤ 1
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj, ← sq]
        exact n1
    beta_reduce
    refine (curve_point_vanishing_of_fiber_hypotheses e).trans ?_
    have hg := (h0.1 z (h_subset_97 hz)).2.2.2.2.2.1
    have hzt : HasDerivAt dou_100 (-((complex_normalization_constant * complex_transform z * (-lift_compatibility_of_intertwining z / 3)) * dou_100 z ^ 2)) z :=
      (matrix_relation_complexity_bound z hz).congr_deriv (by ring)
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [fderiv_re_mul_conj hg hzt, fderiv_im_mul_conj hg hzt, fderiv_re_mul_conj hzt hzt, real_part_inverse_variation]
    have exists_parity_witness := abs_parts_inverse_variation_bound (d := complex_normalization_constant * complex_transform z * (-lift_compatibility_of_intertwining z / 3)) (e := e) hc
    have k : |-2 * ‖dou_100 z‖ ^ 2 * (complex_normalization_constant * complex_transform z * (-lift_compatibility_of_intertwining z / 3) * e * dou_100 z).re| =
        2 * ‖dou_100 z‖ ^ 2 * |(complex_normalization_constant * complex_transform z * (-lift_compatibility_of_intertwining z / 3) * e * dou_100 z).re| := by
      rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖dou_100 z‖ ^ 2)]
    rw [k]
    linarith
  obtain ⟨D', hD', lie_derivation_defects⟩ := differential_family_estimate h0 hd pre (by norm_num) h_loc_10426 exists_factorial_unit_bound (fun z hz => hz.2)
    (fun z => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) c ex
  refine ⟨D', hD', fun z hz => ?_⟩
  rw [lie_derivation_defects]
  exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, exp_real_part_lower_estimate h0 a hz.1 hz.2⟩

end continuous_derivative_bound_3

open continuous_derivative_bound_3 in
theorem derivative_bound_of_block_matrix : complex_block_matrix → coordinate_field → smooth_map_condition_1 → continuous_derivative_bound_3 := fun h0 _ hd a => local_sq_error_cutoff_estimate h0 hd a

end

end ContinuousDifferentiability_1.K
