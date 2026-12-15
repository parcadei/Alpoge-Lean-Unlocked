import Mathlib
import P.PairingBoundOfGeometricDecay_M77943

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1.K

open Metric Set Module

noncomputable section

namespace continuous_derivative_bound_3

open mutual_dependence_and_separation_1

theorem normalized_ratio_ne_zero_of_im_ge (h0 : complex_block_matrix) {z : ℂ} (h : 12 ≤ z.im) : normalized_coordinate_ratio z ≠ 0 := by
  intro e
  have := coordinate_ratio_close_to_one h0 h
  rw [e, zero_sub, norm_neg, norm_one] at this
  norm_num at this

theorem inj (h0 : complex_block_matrix) {z w : ℂ} (hz : 12 < z.im) (hw : 12 < w.im) (hr : |z.re - w.re| < 2)
    (e : prod_ratio_le_of_pointwise_le z = prod_ratio_le_of_pointwise_le w) : z = w := by
  have cS : Convex ℝ {c : ℂ | 12 < c.im} := convex_halfSpace_im_gt 12
  have exists_lt_degree_of_shifted_relation : ‖normalized_coordinate_ratio w - normalized_coordinate_ratio z‖ ≤ 1 / 10 ^ 20 * ‖w - z‖ :=
    cS.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun c => complex_normalization_constant / 3 * EllipticFunctionArithmetic.eval_product_coeff_relation (c / 6) ^ 2 * (prod_ratio_le_of_pointwise_le c - complex_transform c * lift_compatibility_of_intertwining c))
      (fun c hc => (complex_transform_product_relation h0 (show 0 < c.im by have : 12 < c.im := hc; linarith)).hasDerivWithinAt)
      (fun c hc => complex_transform_error_bound h0 (le_of_lt hc)) hz hw
  have dependent_pair_germ_bound := coordinate_ratio_close_to_one h0 hz.le
  have exists_uniform_valuation_bound_of_is_algebraic := coordinate_ratio_close_to_one h0 hw.le
  have h_loc_8036 := normalized_ratio_ne_zero_of_im_ge h0 hz.le
  have span_power_zero_eq_one := normalized_ratio_ne_zero_of_im_ge h0 hw.le
  have symmetric_shear_conjugation : prod_ratio_le_of_pointwise_le z ≠ 0 := by
    intro k
    apply h_loc_8036
    simp [normalized_coordinate_ratio, k]
  have x1 : ∀ c, EllipticFunctionArithmetic.eval_product_coeff_relation (c / 6) ^ 2 = Complex.exp (complex_normalization_constant * c / 3) := fun c => by
    show Complex.exp (2 * Real.pi * Complex.I * (c / 6)) ^ 2 = Complex.exp (complex_normalization_constant * c / 3)
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [complex_normalization_constant]
    push_cast
    ring
  have key : Complex.exp (complex_normalization_constant * (w - z) / 3) = normalized_coordinate_ratio w / normalized_coordinate_ratio z := by
    rw [show complex_normalization_constant * (w - z) / 3 = complex_normalization_constant * w / 3 - complex_normalization_constant * z / 3 by ring, Complex.exp_sub, ← x1, ← x1]
    simp only [normalized_coordinate_ratio]
    rw [← e, mul_div_mul_left _ _ symmetric_shear_conjugation]
  have h_loc_3666 : (99 / 100 : ℝ) ≤ ‖normalized_coordinate_ratio z‖ := by linarith [one_sub_le_norm_1 dependent_pair_germ_bound]
  set η := normalized_coordinate_ratio w / normalized_coordinate_ratio z - 1 with hη
  have h_loc_16493 : η = (normalized_coordinate_ratio w - normalized_coordinate_ratio z) / normalized_coordinate_ratio z := by rw [hη]; field_simp
  have h_le_2666 : ‖η‖ ≤ 1 / 2 := by
    rw [h_loc_16493, norm_div, div_le_iff₀ (by linarith)]
    have := norm_sub_le (normalized_coordinate_ratio w - 1) (normalized_coordinate_ratio z - 1)
    rw [show normalized_coordinate_ratio w - 1 - (normalized_coordinate_ratio z - 1) = normalized_coordinate_ratio w - normalized_coordinate_ratio z by ring] at this
    linarith
  have h_le_4011 : ‖η‖ ≤ 2 / 10 ^ 20 * ‖w - z‖ := by
    rw [h_loc_16493, norm_div, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (w - z)]
  have wed_100 : ‖Complex.log (1 + η)‖ ≤ 3 / 2 * ‖η‖ := Complex.norm_log_one_add_half_le_self h_le_2666
  have ev : Complex.exp (Complex.log (1 + η)) = 1 + η := Complex.exp_log (by
    rw [hη, add_sub_cancel]; exact div_ne_zero span_power_zero_eq_one h_loc_8036)
  have map_partial_sum : Complex.exp (complex_normalization_constant * (w - z) / 3) = Complex.exp (Complex.log (1 + η)) := by
    rw [key, ev, hη]; ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 map_partial_sum
  set v := Complex.log (1 + η)
  have im_star_dot_mul_vec : (complex_normalization_constant * (w - z) / 3).im = 2 * Real.pi * (w.re - z.re) / 3 := by
    simp [complex_normalization_constant]
    try ring
  have h_loc_24361 : (v + n * (2 * Real.pi * Complex.I)).im = v.im + 2 * Real.pi * n := by
    simp
    try ring
  have h1 : 2 * Real.pi * (w.re - z.re) / 3 = v.im + 2 * Real.pi * n := by rw [← im_star_dot_mul_vec, ← h_loc_24361, hn]
  have h_le_6062 : |v.im| ≤ 3 / 4 := (Complex.abs_im_le_norm v).trans (by linarith)
  have projection_eq_of_bracket_eq_zero := Real.pi_gt_three
  have shifted_commutator_sandwich_eq_zero : |(n : ℝ) - (w.re - z.re) / 3| ≤ 1 / 8 := by
    have a : |2 * Real.pi * ((n : ℝ) - (w.re - z.re) / 3)| ≤ 3 / 4 := by
      rw [show 2 * Real.pi * ((n : ℝ) - (w.re - z.re) / 3) = -v.im by linarith, abs_neg]
      exact h_le_6062
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at a
    nlinarith [abs_nonneg ((n : ℝ) - (w.re - z.re) / 3)]
  have a1 := abs_le.1 shifted_commutator_sandwich_eq_zero
  have a2 := abs_lt.1 hr
  have n1 : (n : ℝ) < 1 := by linarith
  have power_growth_estimate_of_le_pow : (-1 : ℝ) < n := by linarith
  have n0 : n = 0 := by
    have : n < 1 := by exact_mod_cast n1
    have : -1 < n := by exact_mod_cast power_growth_estimate_of_le_pow
    omega
  rw [n0, Int.cast_zero, zero_mul, add_zero] at hn
  have u1 : ‖complex_normalization_constant * (w - z) / 3‖ = ‖complex_normalization_constant‖ / 3 * ‖w - z‖ := by
    rw [norm_div, norm_mul]
    simp only [Complex.norm_ofNat]
    ring
  have mem_subfield_of_algebraic_sequence : 2 * ‖w - z‖ ≤ 3 / 10 ^ 20 * ‖w - z‖ := by
    have := six_le_normalization_norm
    have b : ‖complex_normalization_constant * (w - z) / 3‖ ≤ 3 / 10 ^ 20 * ‖w - z‖ := by rw [hn]; linarith
    rw [u1] at b
    nlinarith [norm_nonneg (w - z)]
  have : ‖w - z‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (w - z)]) (norm_nonneg _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

def dou_100 (z : ℂ) : ℂ := (prod_ratio_le_of_pointwise_le z)⁻¹

theorem coordinate_ratio_derivative (h0 : complex_block_matrix) {z : ℂ} (hz : z ∈ EllipticFunctionArithmetic.matrix_point_compatibility) (hn : prod_ratio_le_of_pointwise_le z ≠ 0) :
    HasDerivAt dou_100 (complex_normalization_constant * complex_transform z * (lift_compatibility_of_intertwining z * dou_100 z * dou_100 z / 3)) z := by
  have k := (h0.1 z hz).2.2.2.2.2.1.inv hn
  refine k.congr_deriv ?_
  simp only [dou_100]
  field_simp
  try ring

theorem fermionic_vacuum_relations_of_nonvanishing (h0 : complex_block_matrix) (hd : smooth_map_condition_1) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ EllipticFunctionArithmetic.matrix_point_compatibility) (hi : InjOn prod_ratio_le_of_pointwise_le U)
    (hn2 : ∀ z ∈ U, prod_ratio_le_of_pointwise_le z ≠ 0) (hn3 : ∀ z ∈ U, lift_compatibility_of_intertwining z ≠ 0) : FermionicVacuumRelations ((differential_family_on U).exists_spanning_families_of_power_bound dou_100) 9 := by
  have P := vacuum_relations_of_nonvanishing h0 hd hU hs (Or.inl ⟨hi, hn3⟩)
  have derivation_eq_on_transcendence_basis : ∀ z ∈ U, HasDerivAt dou_100 (complex_normalization_constant * complex_transform z * (lift_compatibility_of_intertwining z * dou_100 z * dou_100 z / 3)) z :=
    fun z hz => coordinate_ratio_derivative h0 (hs hz) (hn2 z hz)
  have h_diff_8 : DifferentiableOn ℂ dou_100 U := fun z hz => (derivation_eq_on_transcendence_basis z hz).differentiableAt.differentiableWithinAt
  have closed_of_homogeneous_reparametrization : (differential_family_on U).G ⊆ ((differential_family_on U).exists_spanning_families_of_power_bound dou_100).G := fun g hg => mem_insert_of_mem _ (mem_insert_of_mem _ hg)
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, GeneratedDegreeBound (differential_family_on U) d f → GeneratedDegreeBound ((differential_family_on U).exists_spanning_families_of_power_bound dou_100) d f :=
    fun hf => mutual_dependence_and_separation_1.up (C := differential_family_on U) (D := (differential_family_on U).exists_spanning_families_of_power_bound dou_100) subset_rfl closed_of_homogeneous_reparametrization hf
  have dependent_pair_germ_bound : differential_order_condition_1 ((differential_family_on U).exists_spanning_families_of_power_bound dou_100) 1 dou_100 := differential_order_iff_re_im.2 ⟨GeneratedDegreeBound.gen (mem_insert _ _),
    GeneratedDegreeBound.gen (mem_insert_of_mem _ (mem_insert _ _))⟩
  have h_loc_4351 : differential_order_condition_1 ((differential_family_on U).exists_spanning_families_of_power_bound dou_100) 1 lift_compatibility_of_intertwining := fun l => u (projection_eq_of_bracket_eq_zero U l)
  refine ⟨hs, ⟨hU, ?_⟩, ?_, ?_, fun g hg => closed_of_homogeneous_reparametrization hg⟩
  · rintro g (rfl | rfl | hg)
    exacts [cont_diff_on_real_part hU h_diff_8, cont_diff_on_imaginary_part hU h_diff_8, P.smooth.2 g hg]
  · have x1 := differentiable_complex_extension (C := differential_family_on U) (f := prod_ratio_le_of_pointwise_le) (by simp [differential_family_on]) (by simp [differential_family_on])
    exact (hd.2.2 (differential_family_on U) 5 2 P.smooth P.base).2.1 dou_100 (fun p => prod_ratio_le_of_pointwise_le p.1 * p.2 - 1) (cont_diff_on_of_holomorphic hU h_diff_8)
      (differential_order_sub (phi_algebra_map_mul x1 differential_order_snd) (differential_order_const 2 1)) fun z hz => ⟨by simp [dou_100, hn2 z hz], prod_ratio_le_of_pointwise_le z, hn2 z hz,
        ((hasDerivAt_id (dou_100 z)).const_mul (prod_ratio_le_of_pointwise_le z) |>.sub_const 1).congr_deriv (by simp)⟩
  · have a := derivative_components_generated (D := (differential_family_on U).exists_spanning_families_of_power_bound dou_100) (α := 3) (fun z hz => ⟨(h0.1 z (hs hz)).1, derivation_eq_on_transcendence_basis z hz⟩)
      (differential_order_congr (fun z => by ring) (differential_order_mono (le_refl 3) (phi_algebra_map_mul (phi_algebra_map_mul (phi_algebra_map_mul h_loc_4351 dependent_pair_germ_bound) dependent_pair_germ_bound) (differential_order_const 0 (1 / 3)))))
    rintro g (rfl | rfl | hg) e
    exacts [(a e).1, (a e).2, u (P.fr g hg e)]

end continuous_derivative_bound_3

end

end ContinuousDifferentiability_1.K
