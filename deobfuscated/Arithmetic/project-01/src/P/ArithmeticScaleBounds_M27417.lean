import Mathlib
import P.SubAddMemLatticeOfWeierstrassEq_M08777
import P.WeierstrassDedekindValuationCondition_M52144

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.J.WeierstrassAnalysis

open UpperHalfPlane ModularForm
open scoped MatrixGroups

noncomputable section

theorem zeta_four_six_identity_and_ne_zero : (60 * (2 * riemannZeta 4)) ^ 3 = 27 * (140 * (2 * riemannZeta 6)) ^ 2 ∧
    140 * (2 * riemannZeta 6) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [riemannZeta_four, residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.riemann_zeta_six_1]
    ring
  · rw [residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.riemann_zeta_six_1]
    have hπ : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) (div_ne_zero (pow_ne_zero 6 hπ) (by norm_num)))

theorem period_pair_modular_identity (τ : ℍ) (h : 0 < ((τ : ℂ) / 1).im) :
    (residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos 1 τ h).g₂ ^ 3 - 27 * (residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos 1 τ h).g₃ ^ 2 ≠ 0 ∧
      EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity (residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos 1 τ h) = EllipticFunctionArithmetic.modular_function τ := by
  obtain ⟨hα, hβ⟩ := zeta_four_six_identity_and_ne_zero
  set α : ℂ := 60 * (2 * riemannZeta 4) with h_loc_7181
  set β : ℂ := 140 * (2 * riemannZeta 6) with h_arg_7427
  have hG := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_zeta_condition_2 (residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos 1 τ h) τ rfl rfl
  have hA : (residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos 1 τ h).g₂ = α * E₄ τ := by
    rw [PeriodPair.g₂, hG.1, h_loc_7181]
    ring
  have hB : (residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos 1 τ h).g₃ = β * E₆ τ := by
    rw [PeriodPair.g₃, hG.2, h_arg_7427]
    ring
  have abv_100 : E₆ τ ^ 2 = E₄ τ ^ 3 - 1728 * discriminant τ := by
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have hΔ := discriminant_ne_zero τ
  have hd : (α * E₄ τ) ^ 3 - 27 * (β * E₆ τ) ^ 2 = 27 * 1728 * β ^ 2 * discriminant τ := by
    linear_combination E₄ τ ^ 3 * hα - 27 * β ^ 2 * abv_100
  have has_matrix_derivative_at_ratio : 27 * 1728 * β ^ 2 * discriminant τ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hβ)) hΔ
  refine ⟨by rw [hA, hB, hd]; exact has_matrix_derivative_at_ratio, ?_⟩
  rw [EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity, hA, hB, hd, EllipticFunctionArithmetic.modular_function, div_eq_div_iff has_matrix_derivative_at_ratio hΔ]
  linear_combination 1728 * E₄ τ ^ 3 * discriminant τ * hα

theorem ari_101 (L L' : PeriodPair) (s : ℂ) (hs : s ≠ 0) (h1 : L'.ω₁ = s * L.ω₁)
    (h2 : L'.ω₂ = s * L.ω₂) :
    L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2 = s⁻¹ ^ 12 * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) ∧
      EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L' = EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L := by
  obtain ⟨e2, spe_100⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_zeta_property L L' s hs h1 h2
  have hu : s⁻¹ ^ 12 ≠ 0 := pow_ne_zero _ (inv_ne_zero hs)
  refine ⟨by rw [e2, spe_100]; ring, ?_⟩
  rw [EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity, EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity, e2, spe_100,
    show 1728 * (s⁻¹ ^ 4 * L.g₂) ^ 3 = s⁻¹ ^ 12 * (1728 * L.g₂ ^ 3) by ring,
    show (s⁻¹ ^ 4 * L.g₂) ^ 3 - 27 * (s⁻¹ ^ 6 * L.g₃) ^ 2 =
      s⁻¹ ^ 12 * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) by ring,
    mul_div_mul_left _ _ hu]

theorem lattice_invariant_eq_period_ratio_factor (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) :
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 ∧ EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L = EllipticFunctionArithmetic.complex_differential_factor (L.ω₂ / L.ω₁) := by
  have h1 := residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.first_period_ne_zero_3 L
  let τ : ℍ := ⟨L.ω₂ / L.ω₁, h⟩
  have hτ : 0 < ((τ : ℂ) / 1).im := by
    rw [div_one]
    exact τ.im_pos
  obtain ⟨hd, hj⟩ := period_pair_modular_identity τ hτ
  obtain ⟨sd, sj⟩ := ari_101 (residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos 1 τ hτ) L L.ω₁ h1
    (show L.ω₁ = L.ω₁ * 1 by ring) (show L.ω₂ = L.ω₁ * (L.ω₂ / L.ω₁) by field_simp)
  refine ⟨by rw [sd]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h1)) hd, ?_⟩
  rw [sj, hj]
  exact (EllipticFunctionArithmetic.complex_restrict_upper_half_plane τ).symm

theorem value_eq_of_range_eq (L L' : PeriodPair) (h : L.lattice = L'.lattice) : L.g₂ = L'.g₂ ∧ L.g₃ = L'.g₃ := by
  refine ⟨?_, ?_⟩
  · rw [PeriodPair.g₂, PeriodPair.g₂, residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_sequence_eq_of_lattice_eq L L' h]
  · rw [PeriodPair.g₃, PeriodPair.g₃, residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_sequence_eq_of_lattice_eq L L' h]

theorem period_discriminant_ne_zero (L : PeriodPair) : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
  obtain ⟨L', hL, hpos⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.exists_positive_period_basis L
  obtain ⟨e2, spe_100⟩ := value_eq_of_range_eq L L' hL.symm
  rw [e2, spe_100]
  exact (lattice_invariant_eq_period_ratio_factor L' hpos).1

theorem period_j_eq_c_four_cubed_div_discriminant (L : PeriodPair) (l : ℂ) (h : residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = residue_matrix_condition_6.f l) :
    EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L = (residue_matrix_condition_6.MarkedLabel l).c₄ ^ 3 / (residue_matrix_condition_6.MarkedLabel l).Δ := by
  rw [← residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_curve_eq_marked_curve L l h]
  have hc : (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l)).c₄ = 12 * L.g₂ := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve]
    ring
  have hD : (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l)).Δ = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve]
    ring
  rw [hc, hD, EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity]
  ring

theorem lattices_homothetic_of_equal_invariants (L L' : PeriodPair) (hj : EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L = EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L') :
    ∃ s : ℂ, s ≠ 0 ∧ (L'.lattice : Set ℂ) = (fun z => s * z) '' (L.lattice : Set ℂ) := by
  obtain ⟨L1, coefficient_norm_4, hpos⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.exists_positive_period_basis L
  obtain ⟨e2, spe_100⟩ := value_eq_of_range_eq L L1 coefficient_norm_4.symm
  have hA := period_discriminant_ne_zero L1
  have ha := period_discriminant_ne_zero L'
  have hr : L1.g₂ ^ 3 * L'.g₃ ^ 2 = L'.g₂ ^ 3 * L1.g₃ ^ 2 := by
    have h0 := hj
    rw [EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity, EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity, e2, spe_100, div_eq_div_iff hA ha] at h0
    linear_combination (-1 / 46656 : ℂ) * h0
  obtain ⟨s, hs, det_eq_weight_two_minor, h_le_7763⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.exists_weighted_scaling _ _ _ _
    (fun h => hA (sub_eq_zero.mpr h)) (fun h => ha (sub_eq_zero.mpr h)) hr
  have hp : 0 < ((s * L1.ω₂) / (s * L1.ω₁)).im := by
    rw [mul_div_mul_left _ _ hs]
    exact hpos
  obtain ⟨f2, map_ring_bifiltration_exp_mul_exp⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_zeta_property L1 (residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos _ _ hp) s hs rfl rfl
  have h_loc_3002 : (residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos _ _ hp).lattice = L'.lattice :=
    EllipticFunctionArithmetic.J.elliptic_differential_identity _ L' (by rw [f2, det_eq_weight_two_minor]) (by rw [map_ring_bifiltration_exp_mul_exp, h_le_7763])
  refine ⟨s, hs, ?_⟩
  rw [← h_loc_3002, ← coefficient_norm_4]
  have is_unit_of_matrix_base_change : (residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos _ _ hp).lattice =
      L1.lattice.map (LinearMap.mulLeft ℤ s) := by
    rw [PeriodPair.lattice, PeriodPair.lattice, Submodule.map_span, Set.image_pair]
    rfl
  rw [is_unit_of_matrix_base_change, Submodule.map_coe]
  rfl

theorem period_relation_trivial (τ : ℍ) {a b : ℤ} (h : (a : ℂ) * (τ : ℂ) + b = 0) : a = 0 ∧ b = 0 := by
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at has_fderiv_at_im_of_has_deriv_at
  have ha : a = 0 := by
    rcases mul_eq_zero.mp has_fderiv_at_im_of_has_deriv_at with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 (ne_of_gt τ.im_pos)
  refine ⟨ha, ?_⟩
  rw [ha] at h
  simpa using h

theorem elliptic_analytic_condition_1 : EllipticFunctionArithmetic.P.analytic_derivative_bound_4 := by
  intro τ τ' hj
  have hτ : 0 < ((τ : ℂ) / 1).im := by
    rw [div_one]
    exact τ.im_pos
  have hτ' : 0 < ((τ' : ℂ) / 1).im := by
    rw [div_one]
    exact τ'.im_pos
  obtain ⟨s, hs, hL⟩ := lattices_homothetic_of_equal_invariants (residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos 1 τ hτ)
    (residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos 1 τ' hτ') (by rw [(period_pair_modular_identity τ hτ).2, (period_pair_modular_identity τ' hτ').2, hj])
  have m1 : (1 : ℂ) ∈ (fun z => s * z) '' ((residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos 1 τ hτ).lattice : Set ℂ) := by
    rw [← hL]
    exact PeriodPair.ω₁_mem_lattice _
  have dot_product_singleton_words : (τ' : ℂ) ∈ (fun z => s * z) '' ((residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos 1 τ hτ).lattice : Set ℂ) := by
    rw [← hL]
    exact PeriodPair.ω₂_mem_lattice _
  have ad_cube_apply_eq_ad_apply : s ∈ ((residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos 1 τ' hτ').lattice : Set ℂ) := by
    rw [hL]
    exact ⟨1, PeriodPair.ω₁_mem_lattice _, mul_one s⟩
  have number_field_polynomial_data_2 : s * (τ : ℂ) ∈ ((residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos 1 τ' hτ').lattice : Set ℂ) := by
    rw [hL]
    exact ⟨τ, PeriodPair.ω₂_mem_lattice _, rfl⟩
  obtain ⟨x1, hx1, e1⟩ := m1
  obtain ⟨deformed_anticommutator, hx2, e2⟩ := dot_product_singleton_words
  obtain ⟨p, q, hpq⟩ := PeriodPair.mem_lattice.mp hx1
  obtain ⟨r, t, exists_log_height_bound_of_monic⟩ := PeriodPair.mem_lattice.mp hx2
  obtain ⟨h_loc_5042, n1, h3⟩ := PeriodPair.mem_lattice.mp ad_cube_apply_eq_ad_apply
  obtain ⟨h_loc_23591, power_growth_estimate_of_le_pow, h4⟩ := PeriodPair.mem_lattice.mp number_field_polynomial_data_2
  change (p : ℂ) * 1 + q * τ = x1 at hpq
  change (r : ℂ) * 1 + t * τ = deformed_anticommutator at exists_log_height_bound_of_monic
  change (h_loc_5042 : ℂ) * 1 + n1 * τ' = s at h3
  change (h_loc_23591 : ℂ) * 1 + power_growth_estimate_of_le_pow * τ' = s * τ at h4
  have decode_assignment : s * ((p : ℂ) + q * τ) = 1 := by rw [← e1, ← hpq, mul_one]
  have E2 : s * ((r : ℂ) + t * τ) = τ' := by rw [← e2, ← exists_log_height_bound_of_monic, mul_one]
  have ist_101 := period_relation_trivial τ' (a := r * n1 + t * power_growth_estimate_of_le_pow - 1) (b := r * h_loc_5042 + t * h_loc_23591) (by
    push_cast
    linear_combination (r : ℂ) * h3 + (t : ℂ) * h4 + E2)
  have ite_101 := period_relation_trivial τ' (a := p * n1 + q * power_growth_estimate_of_le_pow) (b := p * h_loc_5042 + q * h_loc_23591 - 1) (by
    push_cast
    linear_combination (p : ℂ) * h3 + (q : ℂ) * h4 + decode_assignment)
  have dif_105 : (t * p - r * q) * (power_growth_estimate_of_le_pow * h_loc_5042 - h_loc_23591 * n1) = 1 := by
    have ha : r * n1 + t * power_growth_estimate_of_le_pow = 1 := by linarith [ist_101.1]
    have hb : r * h_loc_5042 + t * h_loc_23591 = 0 := ist_101.2
    have hc : p * n1 + q * power_growth_estimate_of_le_pow = 0 := ite_101.1
    have hd : p * h_loc_5042 + q * h_loc_23591 = 1 := by linarith [ite_101.2]
    linear_combination (p * h_loc_5042 + q * h_loc_23591) * ha + hd - (r * h_loc_5042 + t * h_loc_23591) * hc
  have projection_intertwines_matrix : t * p - r * q = 1 ∨ t * p - r * q = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one dif_105
  have key : (τ' : ℂ) * ((p : ℂ) + q * τ) = r + t * τ := by
    linear_combination ((r : ℂ) + t * τ) * decode_assignment - ((p : ℂ) + q * τ) * E2
  have h_loc_12966 := congrArg Complex.re key
  have is_killing_of_trace_condition := congrArg Complex.im key
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, add_zero, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im] at h_loc_12966 is_killing_of_trace_condition
  have hsq : τ'.im * (((p : ℝ) + q * τ.re) ^ 2 + (q * τ.im) ^ 2) = ((t : ℝ) * p - r * q) * τ.im := by
    linear_combination ((p : ℝ) + q * τ.re) * is_killing_of_trace_condition - (q : ℝ) * τ.im * h_loc_12966
  have h_loc_11673 : t * p - r * q = 1 := by
    rcases projection_intertwines_matrix with h | h
    · exact h
    · exfalso
      have hr : ((t : ℝ) * p - r * q) = -1 := by exact_mod_cast h
      rw [hr] at hsq
      have := τ.im_pos
      have := τ'.im_pos
      nlinarith [sq_nonneg ((p : ℝ) + q * τ.re), sq_nonneg ((q : ℝ) * τ.im)]
  have hw : (p : ℂ) + q * τ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at decode_assignment
    exact zero_ne_one decode_assignment
  let γ : SL(2, ℤ) := ⟨!![t, r; q, p], by rw [Matrix.det_fin_two_of]; exact h_loc_11673⟩
  refine ⟨γ, UpperHalfPlane.ext ?_⟩
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [γ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast,
    Complex.ofReal_intCast]
  rw [eq_div_iff (by rw [add_comm]; exact hw)]
  linear_combination key

theorem elliptic_differentiability_condition : EllipticFunctionArithmetic.P.analytic_period_condition_1 :=
  ⟨fun L h => (lattice_invariant_eq_period_ratio_factor L h).2, period_j_eq_c_four_cubed_div_discriminant, lattices_homothetic_of_equal_invariants⟩

end

end EllipticFunctionArithmetic.J.WeierstrassAnalysis

namespace EllipticFunctionArithmetic.J

theorem elliptic_analytic_property : EllipticFunctionArithmetic.P.analytic_period_condition_1 := WeierstrassAnalysis.elliptic_differentiability_condition

theorem elliptic_differential_property : EllipticFunctionArithmetic.P.analytic_derivative_bound_4 := WeierstrassAnalysis.elliptic_analytic_condition_1

theorem elliptic_derivative_bound_1 : EllipticFunctionArithmetic.P.continuous_derivative_bound_3 := ⟨elliptic_differential_identity, elliptic_analytic_property, elliptic_differential_property⟩

end EllipticFunctionArithmetic.J
