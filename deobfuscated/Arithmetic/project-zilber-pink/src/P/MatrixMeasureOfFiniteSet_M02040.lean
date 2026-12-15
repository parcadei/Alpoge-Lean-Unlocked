import P.ExistsBoundedIndexSpanningFamily_M69643
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M44838
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix Complex Filter Topology
open W hiding has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators smooth_continuity_condition_2)
open analytic_on_complex_ball.P (matrix_mul_action_eq_comp_apply matrix_action_mem_of_maps_le valuation_subring_coordinate_criterion local_parameter_mul automorphy_factor_mem exists_bounded_polynomial_coefficients one_le_log_norm_discr_sum one_matrix_action)
open Z.Moc_103 (algebraic_adjoin_of_dimension_gap)
section h_arg_63
variable {D : IsHypersurfacePresentation} {x y z : complex_coordinate_condition D.n ℝ} {c k : ℕ} {γ : matrix_transformation_group D.n} {ι : Type}
theorem matrix_measure_of_finite_set (h : measurable_matrix_condition) : bounded_presentation_induction (h_arg_2719 := (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 17)) (Sₜ := PolynomialMethods.FiniteVariableFamily.BoundedCoefficientFamily.top) hypersurface_growth_condition := fun n => (h n).projective_point_condition_mono fun c a => ⟨a.1, fun D l ι q δ R k s x hx d0 d1 tendsto_inv_pow_at_top_zero dot_product_ad_eq sep nonproportional_of_distinct_unit_residues => by
  classical
  rw [← Finset.sum_image (f := fun y => √(lie_representation_of_adjoint_generation D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, eigenvector_difference_self]))]
  refine a.2 D l δ R k _ x hx d0 d1 tendsto_inv_pow_at_top_zero dot_product_ad_eq fun y m => ?_
  obtain ⟨i, m768693, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, nonproportional_of_distinct_unit_residues i m768693, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
attribute [local irreducible] lie_representation_of_adjoint_generation deriv_div_sub_of_eigenvectors analytic_on_complex_ball.sum_100 IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous
variable (cn : smooth_continuity_condition_2) (norm_le_of_mul_right_le : zilber_pink_height_conjecture)
include cn
include norm_le_of_mul_right_le
end h_arg_63
set_option maxHeartbeats 1000000 in
theorem matrix_measure_of_differential_continuity (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) : eigenvector_summability := fun norm_le_of_mul_right_le nu ta derivative_transformed_section n => by
  classical
  obtain ⟨c₀, p0, nu⟩ := nu n
  obtain ⟨c₂, p2, ta⟩ := matrix_measure_of_finite_set ta n
  obtain ⟨continuous_dbar_norm_sq_sum, derivative_transformed_section⟩ := derivative_transformed_section n
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := ⟨_, rfl⟩
  try have h_loc_15278 := PolynomialMethods.FiniteVariableFamily.EtaleSolution.eq hK
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 16 * 32 ^ 3 * K * (2 ^ (c₀ + 2) * c₂) ^ 4 := ⟨_, rfl⟩
  try have h_loc_15278 := PolynomialMethods.FiniteVariableFamily.EtaleSolution.eq hA
  refine ⟨4 * continuous_dbar_norm_sq_sum + A + K, fun D X hn hs hX Z k y b ℓ exists_rational_intertwiner_of_weight_vanishing hk hb hl => ?_⟩
  have hy : y ∈ D.X := exists_rational_intertwiner_of_weight_vanishing.1
  have N : hypersurface_complexity_condition c₀ D := fun x a y b => let ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, _⟩ := nu D hn x a y b
    ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, ((norm_le_of_mul_right_le D y b).2.2.1 x a).2.2.1, u4⟩
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨W, hW⟩ : ∃ W, W = X + Z + 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = W ^ continuous_dbar_norm_sq_sum := ⟨_, rfl⟩
  rw [← hW] at hk
  have polynomial_differentiation_condition_1 : 2 ≤ W := by omega
  have T1 : 1 ≤ T := hT ▸ Nat.one_le_pow _ _ (by omega)
  have K1 : 1 ≤ K := hK ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have is_admissible_complex_vector : c₀ * c₂ * 2 ≤ K ∧ c₂ ≤ K ∧ c₀ ≤ K := by
    have e : 1 ≤ 2 ^ c₂ := Nat.one_le_two_pow
    refine ⟨?_, ?_, ?_⟩ <;> rw [hK]
    · calc c₀ * c₂ * 2 ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₂ ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₀ ≤ 2 * (1 + c₀) * 1 * 1 := by omega
        _ ≤ 2 * (1 + c₀) * c₂ * 1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p2)
        _ ≤ _ := Nat.mul_le_mul_left _ e
  have exists_subgroup_matrix_decomposition : K ≤ A := hA ▸ le_trans (Nat.le_mul_of_pos_left K (by norm_num : 0 < 16 * 32 ^ 3))
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
  have pow_mul_unit_identity : A * T ^ 4 ≤ k := calc
    A * T ^ 4 ≤ W ^ A * W ^ (4 * continuous_dbar_norm_sq_sum) := Nat.mul_le_mul ((Nat.lt_two_pow_self (n := A)).le.trans (Nat.pow_le_pow_left polynomial_differentiation_condition_1 A))
        (by rw [hT, ← pow_mul, mul_comm])
    _ ≤ W ^ A * W ^ (4 * continuous_dbar_norm_sq_sum) * W ^ K := Nat.le_mul_of_pos_right _ (by positivity)
    _ = W ^ (4 * continuous_dbar_norm_sq_sum + A + K) := by rw [pow_add, pow_add]; ring
    _ ≤ k := hk
  have h_le_4009 : A ≤ A * T ^ 4 := Nat.le_mul_of_pos_right _ (by positivity)
  have h_le_5727 : c₂ ≤ k := by omega
  have h_le_2094 : c₀ * c₂ * 2 ≤ k := by omega
  have h_le_7877 : c₀ ≤ k := by omega
  have shifted_commutator_sandwich_eq_zero : 1 ≤ k := by omega
  have trace_ad_mul_ad_eq_dot_product : 4 * T ≤ k := by
    have : 4 * T ≤ A * T ^ 4 := by
      have : T ≤ T ^ 4 := Nat.le_self_pow (by norm_num) T
      have : 4 ≤ A := by
        have : 4 ≤ 16 * 32 ^ 3 * K := by nlinarith
        exact this.trans (hA ▸ Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
      nlinarith
    omega
  obtain ⟨PeriodUniformization, h_loc_8922⟩ : ∃ PeriodUniformization : ℝ, PeriodUniformization = ((X : ℝ) + Z + 2) ^ continuous_dbar_norm_sq_sum := ⟨_, rfl⟩
  have h_loc_14220 : (T : ℝ) = PeriodUniformization := by rw [h_loc_8922, hT, hW]; push_cast; ring
  have LocalConjugateCompatibility : 0 < PeriodUniformization := h_loc_14220 ▸ (by exact_mod_cast T1 : (0 : ℝ) < T)
  have h_le_4602 : 1 ≤ PeriodUniformization := h_loc_14220 ▸ (by exact_mod_cast T1 : (1 : ℝ) ≤ T)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = PeriodUniformization⁻¹ := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ inv_pos.2 LocalConjugateCompatibility
  have d1 : δ ≤ 1 := hδ ▸ inv_le_one_of_one_le₀ h_le_4602
  have exists_lift_of_polynomial_coeff : (1 : ℝ) ≤ k := by exact_mod_cast shifted_commutator_sandwich_eq_zero
  have mul_ad_eq_zero_of_weights : 1 ≤ (k : ℝ) * δ := by
    have : PeriodUniformization ≤ k := h_loc_14220 ▸ (by exact_mod_cast (show T ≤ k by omega) : (T : ℝ) ≤ k)
    rw [hδ, ← div_eq_mul_inv, le_div_iff₀ LocalConjugateCompatibility, one_mul]; exact this
  have fac : (1 + 1 / (k * δ)) ^ c₂ ≤ (2 : ℝ) ^ c₂ :=
    pow_le_pow_left₀ (by positivity) (by linarith [div_le_one_of_le₀ mul_ad_eq_zero_of_weights (by positivity)]) _
  have block_diag_mem_symplectic_lie : ∀ γ : matrix_transformation_group D.n, γ ∈ D.norm_kronecker_eq_mul 3 → γ ≠ 1 → δ ≤ deriv_div_sub_of_eigenvectors D y (arithmeticAction_1 γ y) := fun γ m ne => by
    have := ((derivative_transformed_section D X hn hs hX 3 Z y exists_rational_intertwiner_of_weight_vanishing).2 γ m ne (dvd_refl 3)).1
    rw [← h_loc_8922] at this
    refine le_of_mul_le_mul_left ?_ LocalConjugateCompatibility
    rw [hδ, mul_inv_cancel₀ LocalConjugateCompatibility.ne']
    exact this
  have pow_series_coeff_zero : ∀ γ γ' : D.norm_kronecker_eq_mul 3, γ ≠ γ' → δ ≤ deriv_div_sub_of_eigenvectors D (arithmeticAction_1 γ.1⁻¹ y) (arithmeticAction_1 γ'.1⁻¹ y) := fun γ γ' ne => by
    rw [← eigenvector_difference_invariant cn (algebraic_adjoin_of_dimension_gap γ.2), ← matrix_mul_action_eq_comp_apply, ← matrix_mul_action_eq_comp_apply, mul_inv_cancel, one_matrix_action]
    exact block_diag_mem_symplectic_lie _ (mul_mem γ.2 (inv_mem γ'.2)) fun e => ne (Subtype.ext (mul_inv_eq_one.1 e))
  have cross_ratios_in_subfield : ∀ (R : ℝ) (k' : ℕ) (s : Finset (D.norm_kronecker_eq_mul 3)) (x : complex_coordinate_condition D.n ℝ), x ∈ D.X → 0 ≤ R → c₂ ≤ k' →
      (∀ γ ∈ s, R ≤ deriv_div_sub_of_eigenvectors D x (arithmeticAction_1 γ.1⁻¹ y)) →
      ∑ γ ∈ s, √(lie_representation_of_adjoint_generation D x (arithmeticAction_1 γ.1⁻¹ y) ^ k') ≤ c₂ * (1 + 1 / (k' * δ)) ^ c₂ / (1 + R / c₂) ^ (k' / 4) :=
    fun R k' s x hx tendsto_inv_pow_at_top_zero dot_product_ad_eq nonproportional_of_distinct_unit_residues => ta D hn (D.norm_kronecker_eq_mul 3) (fun γ => arithmeticAction_1 γ.1⁻¹ y) δ R k' s x hx d0 d1 tendsto_inv_pow_at_top_zero dot_product_ad_eq
      (fun γ => ⟨matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap (inv_mem γ.2)) hy, fun γ' ne => pow_series_coeff_zero γ γ' ne⟩) nonproportional_of_distinct_unit_residues
  have c1 : (1 : ℝ) ≤ c₀ := Nat.one_le_cast.2 p0
  have lb : ∀ x ∈ D.X, ‖ℓ (D.co y x)‖ ≤ c₀ := fun x hx => by
    obtain ⟨-, -, -, -, -, abv_100, -⟩ := nu D hn x hx y hy
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((hl _).trans (abv_100.trans ?_))
    calc (c₀ : ℝ) * min 1 (deriv_div_sub_of_eigenvectors D y x) ≤ c₀ * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ (c₀ : ℝ) ^ 2 := by nlinarith
  let ψ : complex_coordinate_condition D.n ℝ → ℂ := fun x => b + ℓ (D.co y x)
  have h_le_2442 : ∀ x ∈ D.X, ‖ψ x‖ ≤ 1 + c₀ := fun x hx => (norm_add_le _ _).trans (add_le_add hb (lb x hx))
  have hψ : ψ ∈ D.affine_pullback_mem := ⟨((norm_le_of_mul_right_le D y hy).1 ψ).2 ⟨fun v => b + ℓ v,
    (differentiableOn_const b).add ℓ.differentiable.differentiableOn, fun x _ => rfl⟩,
    1 + c₀, 0, fun x hx => by rw [pow_zero, mul_one]; exact h_le_2442 x hx⟩
  have cont_diff_at_smul_fderiv_apply : Summable fun γ : D.norm_kronecker_eq_mul 3 => √(lie_representation_of_adjoint_generation D D.y₀ (arithmeticAction_1 γ.1⁻¹ y) ^ (c₂ * 2)) :=
    summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      cross_ratios_in_subfield 0 (c₂ * 2) s _ exists_bounded_polynomial_coefficients le_rfl (by omega) fun _ _ => deriv_quotient_nonneg exists_bounded_polynomial_coefficients
  have exists_uniform_factorial_threshold : ∀ x ∈ D.X, 0 < √(sum_100 D x ^ k) := fun x hx => Real.sqrt_pos.2 (pow_pos (g x hx).1 _)
  have first_factor_relation_of_product : ∀ x ∈ D.X, ∀ γ : D.norm_kronecker_eq_mul 3, ‖ψ (arithmeticAction_1 γ.1 x) * automorphic_kernel k y γ.1 x‖ * √(sum_100 D x ^ k) ≤
      (1 + c₀) * √(lie_representation_of_adjoint_generation D x (arithmeticAction_1 γ.1⁻¹ y) ^ k) := fun x hx γ => by
    rw [norm_mul, mul_assoc, (arithmetic_action_sqrt_pow_identity cn norm_le_of_mul_right_le γ.2 hx hy).2]
    exact mul_le_mul_of_nonneg_right (h_le_2442 _ (matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap γ.2) hx)) (Real.sqrt_nonneg _)
  have variable_degree_and_coeff_le : ∀ x ∈ D.X, Summable fun γ : D.norm_kronecker_eq_mul 3 => ψ (arithmeticAction_1 γ.1 x) * automorphic_kernel k y γ.1 x := fun x hx =>
    Summable.of_norm_bounded (((summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      cross_ratios_in_subfield 0 k s x hx le_rfl h_le_5727 fun _ _ => deriv_quotient_nonneg hx).mul_left (1 + (c₀ : ℝ))).div_const (√(sum_100 D x ^ k)))
      fun γ => (le_div_iff₀ (exists_uniform_factorial_threshold x hx)).2 (first_factor_relation_of_product x hx γ)
  refine ⟨fun x => ∑' γ : D.norm_kronecker_eq_mul 3, ψ (arithmeticAction_1 γ.1 x) * automorphic_kernel k y γ.1 x,
    summable_sqrt_orbit_coordinates cn norm_le_of_mul_right_le matrix_reduction_of_auxiliary_bounds N p0 le_rfl hy (e := c₂) h_le_2094 cont_diff_at_smul_fderiv_apply hψ h_le_2442, fun x hx => ?_, fun x hc => ?_⟩
  · have hs := (variable_degree_and_coeff_le x hx).hasSum.mul_right (√(sum_100 D x ^ k) : ℂ)
    have := norm_le_of_has_sum hs fun s => (Finset.sum_le_sum fun γ _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact first_factor_relation_of_product x hx γ).trans
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
        (cross_ratios_in_subfield 0 k s x hx le_rfl h_le_5727 fun _ _ => deriv_quotient_nonneg hx) (by positivity)))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
    refine this.trans ?_
    rw [zero_div, add_zero, one_pow, div_one]
    have : ((1 + c₀) * c₂ * 2 ^ c₂ : ℝ) ≤ (4 * continuous_dbar_norm_sq_sum + A + K : ℕ) := by
      have : (1 + c₀) * c₂ * 2 ^ c₂ ≤ 4 * continuous_dbar_norm_sq_sum + A + K := by rw [hK]; nlinarith [Nat.one_le_two_pow (n := c₂)]
      exact_mod_cast this
    calc (1 + c₀) * (c₂ * (1 + 1 / (k * δ)) ^ c₂) ≤ (1 + c₀) * (c₂ * 2 ^ c₂ : ℝ) := by gcongr
      _ ≤ _ := by linarith
  · obtain ⟨hx, hd⟩ := hc
    have h_le_7350 : deriv_div_sub_of_eigenvectors D y x ≤ 1 / k ^ 2 := difference_eq_quadratic_form.trans_le (hd.trans_eq (by rw [div_pow, one_pow]))
    have transfer_of_algebraic_independent_images : (1 : ℝ) / k ^ 2 ≤ δ / 4 := by
      have scaled_product_le_scaled_sq : 4 * PeriodUniformization ≤ (k : ℝ) := by rw [← h_loc_14220]; exact_mod_cast trace_ad_mul_ad_eq_dot_product
      rw [hδ, show PeriodUniformization⁻¹ / 4 = 1 / (4 * PeriodUniformization) by field_simp]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h_le_7937 : deriv_div_sub_of_eigenvectors D y x ≤ 1 := h_le_7350.trans (transfer_of_algebraic_independent_images.trans (by linarith))
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = δ / 2 ^ (c₀ + 2) := ⟨_, rfl⟩
    have local_pair_relation : 0 ≤ R := hR ▸ by positivity
    have nonproportional_of_distinct_unit_residues : ∀ γ : D.norm_kronecker_eq_mul 3, γ ≠ 1 → R ≤ deriv_div_sub_of_eigenvectors D x (arithmeticAction_1 γ.1⁻¹ y) := fun γ ne => by
      have a := block_diag_mem_symplectic_lie _ (inv_mem γ.2) fun e => ne (Subtype.ext (inv_eq_one.1 e))
      have t : deriv_div_sub_of_eigenvectors D y (arithmeticAction_1 γ.1⁻¹ y) ≤ 2 * deriv_div_sub_of_eigenvectors D y x + 2 * (2 ^ c₀ * deriv_div_sub_of_eigenvectors D x (arithmeticAction_1 γ.1⁻¹ y)) := N.pairing_submodule_inclusion hy hx h_le_7937
      have p : (2 : ℝ) ^ (c₀ + 2) = 2 ^ c₀ * 4 := by rw [pow_add]; norm_num
      rw [hR, p, div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨G, hG⟩ : ∃ G : ℂ, G = D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x ^ k / (√(sum_100 D y ^ k) : ℂ) := ⟨_, rfl⟩
    have complex_block_matrix := ((norm_le_of_mul_right_le D y hy).2.2.1 x hx).2.1
    have s0 : (√(sum_100 D y ^ k) : ℂ) ≠ 0 := ofReal_ne_zero.2 (exists_uniform_factorial_threshold y hy).ne'
    have h1 : automorphic_kernel k y 1 x * G = 1 := by
      rw [hG, automorphic_kernel, show local_parameter D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, mul_one]
      field_simp
    have adjoin_image_eq_top_of_base_change : ‖G‖ * √(lie_representation_of_adjoint_generation D x y ^ k) = √(sum_100 D x ^ k) := by
      have t1 := (arithmetic_action_sqrt_pow_identity (k := k) cn norm_le_of_mul_right_le (one_mem (D.norm_kronecker_eq_mul 3)) hx hy).2
      rw [inv_one, analytic_on_complex_ball.P.one_matrix_action] at t1
      rw [← t1, ← mul_assoc, mul_comm ‖G‖, ← norm_mul, h1, norm_one, one_mul]
    have rk : 1 / 3 ≤ lie_representation_of_adjoint_generation D x y ^ k := by
      have e := (N x hx y hy).2.2.1
      have bracket_quadratic_form_le : 0 ≤ deriv_div_sub_of_eigenvectors D y x := deriv_quotient_nonneg hy
      have definable_formula_exists_arrays : (1 + deriv_div_sub_of_eigenvectors D y x) ^ (c₀ * k) ≤ (1 + 1 / (k : ℝ) ^ 2) ^ (c₀ * k) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      have eva_104 : ((c₀ * k : ℕ) : ℝ) * (1 / (k : ℝ) ^ 2) ≤ 1 := by
        rw [Nat.cast_mul, mul_one_div, div_le_one (by positivity), sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_7877) (by positivity)
      have e1 : (1 + deriv_div_sub_of_eigenvectors D y x) ^ (c₀ * k) ≤ 3 := definable_formula_exists_arrays.trans (one_add_pow_le_three_1 (by positivity) eva_104)
      have tendsto_inv_pow_at_top_zero : 0 ≤ lie_representation_of_adjoint_generation D x y ^ k := pow_nonneg (N x hx y hy).1.le k
      have e2 : (1 : ℝ) ≤ lie_representation_of_adjoint_generation D x y ^ k * (1 + deriv_div_sub_of_eigenvectors D y x) ^ (c₀ * k) := by
        have := one_le_pow₀ (n := k) e
        rwa [mul_pow, ← pow_mul] at this
      have spe_100 : lie_representation_of_adjoint_generation D x y ^ k * (1 + deriv_div_sub_of_eigenvectors D y x) ^ (c₀ * k) ≤ lie_representation_of_adjoint_generation D x y ^ k * 3 := mul_le_mul_of_nonneg_left e1 tendsto_inv_pow_at_top_zero
      linarith
    have sr : 1 / 2 ≤ √(lie_representation_of_adjoint_generation D x y ^ k) := Real.le_sqrt_of_sq_le (by linarith)
    have tγ : ∀ γ : D.norm_kronecker_eq_mul 3, ‖ψ (arithmeticAction_1 γ.1 x) * automorphic_kernel k y γ.1 x * G‖ ≤ 2 * (1 + c₀) * √(lie_representation_of_adjoint_generation D x (arithmeticAction_1 γ.1⁻¹ y) ^ k) :=
      fun γ => by
      rw [norm_mul]
      exact mul_le_of_half_le (norm_nonneg _) (norm_nonneg _) sr (by rw [adjoin_image_eq_top_of_base_change]; exact first_factor_relation_of_product x hx γ)
    have h := (variable_degree_and_coeff_le x hx).hasSum.mul_right G
    have t1 : ψ (arithmeticAction_1 (1 : D.norm_kronecker_eq_mul 3).1 x) * automorphic_kernel k y (1 : D.norm_kronecker_eq_mul 3).1 x * G = ψ x := by
      rw [OneMemClass.coe_one, one_matrix_action, mul_assoc, h1, mul_one]
    have key := norm_le_of_has_sum (B := 2 * (1 + c₀) * (c₂ * 2 ^ c₂ / (1 + R / c₂) ^ (k / 4))) (hasSum_ite_sub_hasSum h 1) fun s => by
      rw [← Finset.sum_erase (a := (1 : D.norm_kronecker_eq_mul 3)) _ (by simp),
        Finset.sum_congr rfl fun q m => congrArg norm (if_neg (Finset.ne_of_mem_erase m))]
      refine (Finset.sum_le_sum fun γ _ => tγ γ).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((cross_ratios_in_subfield R k (s.erase 1) x hx local_pair_relation h_le_5727 fun γ m => nonproportional_of_distinct_unit_residues γ (Finset.ne_of_mem_erase m)).trans ?_)
        (by positivity)
      gcongr
    rw [t1] at key
    rw [sub_sub, mul_div_assoc, ← hG]
    refine key.trans ?_
    obtain ⟨V, hV⟩ : ∃ V : ℕ, V = T * 2 ^ (c₀ + 2) * c₂ := ⟨_, rfl⟩
    have half_support_integral : 1 ≤ V := hV ▸ Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) p2.ne')
    have ar := cubic_le_quarter_pow K V k K1 half_support_integral (le_of_eq_of_le (by rw [hA, hV]; ring) pow_mul_unit_identity)
    have h_loc_18704 : R / c₂ = 1 / (V : ℝ) := by rw [hR, hδ, hV]; exact inv_div_pow_div_eq PeriodUniformization T c₀ c₂ h_loc_14220 LocalConjugateCompatibility p2
    have bounded_linear_family : (K : ℝ) = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := by rw [hK]; push_cast; ring
    exact exponential_decay_bound K V k c₀ c₂ R h_loc_18704 bounded_linear_family ar shifted_commutator_sandwich_eq_zero
end finite_scale_index.polynomial_differentiation_condition_1
