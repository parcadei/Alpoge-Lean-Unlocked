import P.MapZetaRatioInvAction_M52904
import P.DetPowMulProdDetEq_M14557
import P.ExistsBoundedRationalWitness_M81721
import P.ExistsThetaMemMulWithSmulIdentity_M78096
import P.OneMatrixAction_M12715

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.AnalyticMatrixFamilies
open Matrix Complex Filter Topology finite_scale_index.analytic_on_complex_ball.P
open finite_scale_index.analytic_on_complex_ball (local_parameter smooth_continuity_condition_2 height_estimate_of_quartic_duplication sum_100)
open finite_scale_index.holds_after_finite_extension.NaturalScalarFamilyCondition (admissible_of_mem_level)
open W (valuative_differential_condition ThetaLevelHypotheses bifiltration_and_deriv_compatibility_of_over)
variable {D : IsHypersurfacePresentation}

theorem filtered_section_one_iff {Γ : Subgroup (matrix_transformation_group D.n)} {k : ℕ} {f : complex_coordinate_condition D.n ℝ → ℂ} : FilteredRationalSection D Γ 1 k f ↔ f ∈ D.affine_pullback_mem ∧
    ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * f y := by
  have : ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over 1) = D.X := Set.sep_eq_self_iff_mem_true.2 fun y _ => (congrArg (· *ᵥ y) L.trace_ratio_one).trans (one_mulVec y)
  simp only [FilteredRationalSection, dist_le_of_observable_family_close, this, mul_one, one_mul, forall_const]
  rfl
theorem eventual_uniform_matrix_condition (cn : smooth_continuity_condition_2) (a : D.CompactDomainData) {ψ : complex_coordinate_condition D.n ℝ → ℂ} {k : ℕ} {S : ℝ} (h : ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) →
    ‖val ψ k x (a.complex_linear_combination_1 fun j => I * t j)‖ ≤ S) : ∀ᶠ n : ℕ in atTop, ∀ y ∈ D.X, ∀ γ, real_matrix_condition D.L D.y₀ γ → arithmeticAction_1 γ y ∈ a.set →
      ‖ψ (arithmeticAction_1 γ y)‖ ≤ n * (1 + ‖y‖) ^ n := by
  obtain ⟨B, b, constantZero_1, hB⟩ := analytic_on_complex_ball.Y.norm_linear_combination_polynomial_bound a cn
  obtain ⟨C₁, C1, h1⟩ := Z.Moc_103.transcendence_under_algebraic_extension a
  obtain ⟨C₂, h2⟩ := Z.PolynomialDifferentials_2.exists_bounded_rational_witness cn D a
  filter_upwards [eventually_ge_atTop (b * k), tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (S * (B * (1 + C₁ + C₁ * |C₂|) ^ b) ^ k)] with n n1 power_growth_estimate_of_le_pow y hy γ g m
  have l := (h2 y hy γ g m).trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity))
  obtain ⟨t, t0, x, hx, tr⟩ := m
  have a1 := analytic_on_complex_ball.Y.product_automorphism_of_coordinates L.zilber_pink_height_bound_holds_2 a fun j => I * t j
  have v := h x hx t t0
  have S0 := (norm_nonneg _).trans v
  rw [val, analytic_on_complex_ball.Y.symplectic_transform_formula L.zilber_pink_height_bound_holds_2 (a.exists_finite_valuation_cover_2.2 hx) a1 tr, norm_div, norm_pow,
    div_le_iff₀ (pow_pos (norm_pos_iff.2 ((cn D).1 _ a1 x (a.exists_finite_valuation_cover_2.2 hx) _ tr).1) k)] at v
  have z : ‖fun j => I * t j‖ ≤ ‖t‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun j => by
    rw [norm_mul, norm_I, one_mul, norm_real]; exact norm_le_pi_norm t j
  have z' : 1 + ‖fun j => I * t j‖ ≤ (1 + C₁ + C₁ * |C₂|) * (1 + ‖y‖) := by
    linarith [(h1 t t0 x hx _ tr).1, mul_le_mul_of_nonneg_left l C1.le, norm_nonneg y, mul_nonneg C1.le (norm_nonneg y)]
  refine (v.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((hB _ x (a.exists_finite_valuation_cover_2.2 hx)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) z' b) constantZero_1)) k) S0)).trans ?_
  rw [mul_pow _ (1 + ‖y‖), ← mul_assoc, mul_pow _ (_ ^ b), ← pow_mul, ← mul_assoc]
  exact mul_le_mul power_growth_estimate_of_le_pow (pow_le_pow_right₀ (one_le_log_norm_discr_sum y) n1) (by positivity) n.cast_nonneg

theorem valuation_bound_of_matrix_estimates (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (finite_matrix_condition_of_reduction : H.finite_matrix_condition_43) : valuation_regularity_condition := fun D Γ Y k k' f g φ s b lv hf hg n0 hφ e => by
  rw [filtered_section_one_iff] at hf hg ⊢
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  have h_loc_2298 := (analytic_matrix_of_canonical_heights cn matrix_reduction_of_auxiliary_bounds L.canonical_heights D).2.2
  have weighted_projectors_mul_inverse : ∀ {γ}, γ ∈ Γ → real_matrix_condition D.L D.y₀ γ := fun h => admissible_of_mem_level (lv.1 h)
  have eval_sum_smul_basis : ∀ {γ}, real_matrix_condition D.L D.y₀ γ → ∀ y ∈ D.X, height_estimate_of_quartic_duplication D γ (k + k') f y = height_estimate_of_quartic_duplication D γ k φ y * height_estimate_of_quartic_duplication D γ k' g y := fun a y hy => by
    rw [height_estimate_of_quartic_duplication, height_estimate_of_quartic_duplication, height_estimate_of_quartic_duplication, e _ (matrix_action_mem_of_maps_le a hy), pow_add, mul_div_mul_comm]
  have l : ∀ γ ∈ Γ, ∀ y ∈ D.X, φ (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * φ y := fun γ m y hy => (automorphy_factor_transformation cn (weighted_projectors_mul_inverse m) hy).1
    (det_pow_mul_prod_det_eq c (analytic_at_transform cn c (weighted_projectors_mul_inverse m) hφ) hφ hg.1.1 (fun y hy => by
      rw [← e y hy, ← (automorphy_factor_transformation cn (weighted_projectors_mul_inverse m) hy).2 (hf.2 γ m y hy), eval_sum_smul_basis (weighted_projectors_mul_inverse m) y hy, (automorphy_factor_transformation cn (weighted_projectors_mul_inverse m) hy).2 (hg.2 γ m y hy)]) n0 y hy)
  refine ⟨⟨hφ, ?_⟩, l⟩
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ u w, (∀ γ ∈ Γ, ∀ y ∈ D.X, u (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ w * u y) → ∀ δ ∈ D.norm_kronecker_eq_mul 3, TupleClosureAxioms (height_estimate_of_quartic_duplication D δ w u) w Y.factorial :=
    fun u w h δ d γ m y hy => by
      have p := (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd lv.2.1.ne' (mul_mem (mul_mem d m) (inv_mem d)) fun m m0 m1 =>
        Nat.dvd_factorial m0 (m1.trans lv.2.2)).1
      rw [bilinear_matrix_update cn (admissible_of_mem_level (pow_mem m _)) hy, ← low_weight_matrix_action cn (weighted_projectors_mul_inverse p) (admissible_of_mem_level d) (h _ p) hy, conj_pow, inv_mul_cancel_right]
  obtain ⟨𝒞, fin, transfer_invariant_valuation_predicate, local_orbit_comparison⟩ := finite_matrix_condition_of_reduction D
  have : Finite (D.norm_kronecker_eq_mul 3 ⧸ Γ.subgroupOf (D.norm_kronecker_eq_mul 3)) := Nat.finite_of_card_ne_zero lv.2.1.ne'
  obtain ⟨n, hn⟩ := (eventually_all.2 fun q : D.norm_kronecker_eq_mul 3 ⧸ Γ.subgroupOf (D.norm_kronecker_eq_mul 3) => (eventually_all_finite fin).2 fun a ha => by
    have d := (q.out⁻¹).2
    have t := admissible_of_mem_level d
    obtain ⟨S, hS⟩ := exists_nilpotent_stabilizer a cn c Y.factorial_pos (analytic_at_transform cn c t hφ) ((h_loc_2298 _ _ f t).1 hf.1) ((h_loc_2298 _ _ g t).1 hg.1) (exists_uniform_valuation_bound_of_is_algebraic φ k l _ d)
      (exists_uniform_valuation_bound_of_is_algebraic f _ hf.2 _ d) (exists_uniform_valuation_bound_of_is_algebraic g _ hg.2 _ d) (eval_sum_smul_basis t) (by
        obtain ⟨y, hy, n⟩ := n0
        obtain ⟨x, hx, rfl⟩ := t.2.ge hy
        exact ⟨x, hx, div_ne_zero n (pow_ne_zero _ (valuation_subring_coordinate_criterion cn t hx).1)⟩) s b (transfer_invariant_valuation_predicate a ha)
    exact eventual_uniform_matrix_condition cn a hS : ∀ᶠ n : ℕ in atTop, ∀ q : D.norm_kronecker_eq_mul 3 ⧸ Γ.subgroupOf (D.norm_kronecker_eq_mul 3), ∀ a ∈ 𝒞, ∀ y ∈ D.X, ∀ γ, real_matrix_condition D.L D.y₀ γ →
      arithmeticAction_1 γ y ∈ a.set → ‖height_estimate_of_quartic_duplication D (q.out⁻¹ : D.norm_kronecker_eq_mul 3) k φ (arithmeticAction_1 γ y)‖ ≤ n * (1 + ‖y‖) ^ n).exists
  obtain ⟨C, r, C0, hC⟩ := automorphy_factor_norm_bound (D := D) cn
  refine ⟨C ^ k * n, r * k + n, fun y hy => ?_⟩
  obtain ⟨γ, m, a, ha, p⟩ := local_orbit_comparison y hy
  obtain ⟨h, common_divisor_coordinates⟩ := QuotientGroup.mk_out_eq_mul (Γ.subgroupOf (D.norm_kronecker_eq_mul 3)) ⟨γ, m⟩
  have v := hn (QuotientGroup.mk ⟨γ, m⟩) a ha y hy γ (admissible_of_mem_level m) p
  have hi : (((⟨γ, m⟩ * h.1)⁻¹ : D.norm_kronecker_eq_mul 3) : matrix_transformation_group D.n) * γ ∈ Γ := by
    rw [Subgroup.coe_inv, Subgroup.coe_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem h.2
  rw [common_divisor_coordinates, bilinear_matrix_update cn (admissible_of_mem_level m) hy, (automorphy_factor_transformation cn (weighted_projectors_mul_inverse hi) hy).2 (l _ hi y hy), norm_mul, norm_pow] at v
  refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (n := k) (hC γ (admissible_of_mem_level m) y hy))).trans ?_
  rw [mul_pow, mul_assoc, pow_add, mul_mul_mul_comm, pow_mul, ← mul_pow C]
  exact mul_le_mul_of_nonneg_left v (by positivity)

end finite_scale_index.polynomial_differentiation_condition_1.AnalyticMatrixFamilies
