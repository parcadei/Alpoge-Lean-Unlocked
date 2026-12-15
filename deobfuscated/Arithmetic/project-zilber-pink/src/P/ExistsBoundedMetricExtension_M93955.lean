import P.CurvePointVanishingOfFiberHypotheses_M66035
import P.FieldRangeLeOfRatiosGenerate_M76490
import Mathlib.Analysis.Complex.PhragmenLindelof

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.H
open Matrix Complex Filter Topology
open W (isi_100 bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2 WronskianValuationBounds ThetaLevelHypotheses)
open analytic_on_complex_ball (sum_100 exists_bounded_integer_kernel_generators local_parameter smooth_continuity_condition_2 differential_height_family_condition has_normalized_inverse_data SeparatingPolynomialData)
open N (ProductFieldAutomorphism real_pair_transform_condition)
open N.AnalyticDerivatives (theta_conjugation_relation local_section_family_1 analytic_at_subalgebra analytic_germ_iff_analytic_at)
open analytic_on_complex_ball.Y (transform_point chosen_value_spec eventually_analytic_orbit_relation symplectic_transform_formula action_iff_mul_action product_automorphism_of_coordinates exponential_coordinate_norm_bound e_two_zero automorphy_factor_mem_ring eq_mul_vec_of_real_pair analytic_chart_pullback recursive_weight_bound)
open analytic_on_complex_ball.P (valuation_subring_coordinate_criterion local_parameter_action_1 exists_bounded_polynomial_coefficients)
open U
open scoped N.monodromy_comparison_condition

theorem norm_at_i_le {F : ℂ → ℂ} {A M : ℝ} {e : ℕ} (d : ∀ ζ : ℂ, 0 ≤ ζ.im → DifferentiableAt ℂ F ζ)
    (g : ∀ ζ : ℂ, 0 ≤ ζ.im → ‖F ζ‖ ≤ A * (1 + ‖ζ‖) ^ e) (b : ∀ s : ℝ, ‖F s‖ ≤ M) : ‖F I‖ ≤ M := by
  have q : ∀ w : ℂ, 0 ≤ w.re → 0 ≤ w.im → 0 ≤ ((2⁻¹ : ℝ) * (w * w)).im := fun w a b => by
    rw [im_ofReal_mul, mul_im]; nlinarith [mul_nonneg a b]
  have := PhragmenLindelof.quadrant_I (f := fun w => F ((2⁻¹ : ℝ) * (w * w))) (C := M) (z := 1 + I)
    (DifferentiableOn.diffContOnCl fun w m => by
      rw [closure_reProdIm, closure_Ioi] at m
      exact ((d _ (q w m.1 m.2)).comp w (f := fun w : ℂ => (2⁻¹ : ℝ) * (w * w)) (by fun_prop)).differentiableWithinAt)
    ⟨1, one_lt_two, e, Asymptotics.IsBigO.of_bound |A| (eventually_inf_principal.2 (.of_forall fun w m => by
      rw [Real.rpow_one, Real.exp_nat_mul, Real.norm_of_nonneg (by positivity)]
      refine (g _ (q w (le_of_lt m.1) (le_of_lt m.2))).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) ?_ e)
        (by positivity) (abs_nonneg A))
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith [Real.quadratic_le_exp_of_nonneg (norm_nonneg w), norm_nonneg w]))⟩
    (fun s _ => by simpa only [ofReal_mul] using b (2⁻¹ * (s * s)))
    (fun s _ => by
      rw [show ((2⁻¹ : ℝ) : ℂ) * (s * I * (s * I)) = (-(2⁻¹ * (s * s)) : ℝ) by push_cast; linear_combination 2⁻¹ * s * s * I_mul_I]
      exact b _) (by simp) (by simp)
  rwa [show ((2⁻¹ : ℝ) : ℂ) * ((1 + I) * (1 + I)) = I by push_cast; linear_combination 2⁻¹ * I_mul_I] at this

variable {D : IsHypersurfacePresentation} {x h : complex_coordinate_condition D.n ℝ} {f : complex_coordinate_condition D.n ℝ → ℂ} {k M : ℕ} {P : matrix_transformation_group D.n} {T : ℝ}
theorem exists_bounded_arithmetic_translate (T : ℝ) (M0 : 0 < M) : ∃ R, ∀ x P, matrix_action_bound D x P T → ∃ γ ∈ D.norm_kronecker_eq_mul M, ‖arithmeticAction_1 γ x‖ ≤ R := by
  by_cases t : 2 ≤ T
  swap
  · exact ⟨0, fun x P s => absurd s.2.1 t⟩
  have FreeGradedGenerators : (0 : ℤ) < M := by exact_mod_cast M0
  obtain ⟨S, -, h⟩ := exists_multiple_of_eigenvalue_mem le_rfl t (A := {p : complex_coordinate_condition D.n ℝ × matrix_transformation_group D.n // matrix_action_bound D p.1 p.2 T}) (·.1.1) (·.1.2) (·.2)
    (fun a (i : Fin D.n × Fin D.n) => ((a.1.2.1 i.1 i.2 % M : ℤ) : ℝ)) (N := fun _ => M) (fun _ => M.cast_nonneg) fun a i => by
      exact_mod_cast (abs_of_nonneg (Int.emod_nonneg _ FreeGradedGenerators.ne')).trans_le (Int.emod_lt_of_pos _ FreeGradedGenerators).le
  refine ⟨∑ a ∈ S, ∑ i, T ^ (D.n + eval_product_coeff_relation D.n) * ‖exists_common_pullback_ring a.1.2 i‖, fun x P s => ?_⟩
  obtain ⟨a, m, g, e⟩ := h ⟨(x, P), s⟩
  refine ⟨_, Subgroup.subset_closure ⟨admissible_of_mem_level g, fun p q => ?_⟩, le_trans ?_ (Finset.single_le_sum
    (f := fun a : {p : complex_coordinate_condition D.n ℝ × matrix_transformation_group D.n // matrix_action_bound D p.1 p.2 T} => ∑ i, T ^ (D.n + eval_product_coeff_relation D.n) * ‖exists_common_pullback_ring a.1.2 i‖) (fun _ _ => by positivity) m)⟩
  · rw [Units.val_mul, ← P.mul_inv, ← sub_mul, mul_apply]
    exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right (Int.ModEq.dvd (Int.cast_injective (eq_of_integral_dist_lt_one ⟨_, rfl⟩ ⟨_, rfl⟩ (e (p, k)))).symm) _
  rw [← (exists_common_pullback_ring a.1.2).sum_repr (arithmeticAction_1 _ x)]
  refine norm_sum_le_of_le _ fun i _ => (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (congrArg abs (repr_change_basis_apply x i)).trans_le (norm_bound_operator_action t (s.scalar_tower_polynomial_comparison le_rfl ((quadratic_value_le_dimension (L.mem_homogeneous_system_1 s.1)).trans (nat_cast_le_pow_of_le le_rfl t)) i) le_rfl)
theorem integrality_test_action_invariant (h : D.OrthogonalTripotentDecomposition M k f) {γ} (i : γ ∈ D.norm_kronecker_eq_mul M) (m : x ∈ D.X) : isi_100 D k f (arithmeticAction_1 γ x) = isi_100 D k f x :=
  weighted_value_action_invariant (admissible_of_mem_level i) m (by rw [h.2 γ i x m, norm_mul, norm_pow]; rfl)
theorem uniform_integrality_bound (T : ℝ) (M0 : 0 < M) (h : D.OrthogonalTripotentDecomposition M k f) : ∃ C, ∀ x P, matrix_action_bound D x P T → isi_100 D k f x ≤ C := by
  obtain ⟨R, r⟩ := exists_bounded_arithmetic_translate (D := D) T M0
  obtain ⟨A, e, b⟩ := h.1.2
  refine ⟨|A| * (1 + R) ^ e, fun x P s => ?_⟩
  obtain ⟨γ, i, l⟩ := r x P s
  have m := analytic_on_complex_ball.P.matrix_action_mem_of_maps_le (admissible_of_mem_level i) s.1
  exact (integrality_test_action_invariant h i s.1).ge.trans ((exists_uniform_weight_power_bound m).trans ((b _ m).trans (mul_le_mul (le_abs_self A)
    (pow_le_pow_left₀ (by positivity) (by linarith) e) (by positivity) (abs_nonneg A))))
theorem exists_bounded_metric_extension (s : matrix_action_bound D x P T) {Z : complex_coordinate_condition D.n ℝ} {ρ : ℝ} (z : 𝐐[D, x] Z Z ≤ ρ) (m : coordinate_matrix_linear_map_2 Z *ᵥ x ∈ D.X) :
    matrix_action_bound D (coordinate_matrix_linear_map_2 Z *ᵥ x) P ((1 + 8 * (D.n * (1 + ρ) ^ 2)) * T) := by
  have C := matrix_reduction_of_auxiliary_bounds s.1
  have family_projection_1 := (C.dot_mul_vec_nonneg_of_mem Z).trans z
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have t := s.2.1
  have com_109 := quadratic_value_le_dimension (L.mem_homogeneous_system_1 s.1)
  have shifted_commutator_sandwich_eq_zero := (C.power_series_lift_of_generators Z x).trans (mul_le_mul z com_109 (C.dot_mul_vec_nonneg_of_mem x) family_projection_1)
  have mul_106 := (C.power_series_lift_of_generators Z _).trans (mul_le_mul z shifted_commutator_sandwich_eq_zero (C.dot_mul_vec_nonneg_of_mem _) family_projection_1)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := C.quadratic_add_rat_smul (x + ⁅Z, x⁆) ((2⁻¹ : ℝ) • ⁅Z, ⁅Z, x⁆⁆)
  rw [← coordinate_matrix_mul_vec_expansion, N.A.approximate_quadratic_form_smul_diag] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  refine ⟨m, by nlinarith [mul_nonneg n0 (sq_nonneg (1 + ρ))], fun i => (power_series_map_of_derivations C _ _).trans (mul_le_mul ?_ (s.2.2 i) (C.dot_mul_vec_nonneg_of_mem _)
    (by positivity))⟩
  linarith [C.quadratic_add_rat_smul x ⁅Z, x⁆, mul_nonneg family_projection_1 n0, mul_nonneg family_projection_1 (mul_nonneg family_projection_1 n0)]
theorem weighted_norm_sq_bound (T ρ : ℝ) (M0 : 0 < M) (h : D.OrthogonalTripotentDecomposition M k f) : ∃ C, ∀ x P (a : D.CompactDomainData) c (s : ℝ), matrix_action_bound D x P T →
    (∀ j, 𝐐[D, x] (projective_line_zero_count (a.N j)) (projective_line_zero_count (a.N j)) ≤ ρ) → ‖complex_line_coefficient a c k f x s‖ ^ 2 * sum_100 D x ^ k ≤ C := by
  obtain ⟨C, b⟩ := uniform_integrality_bound ((1 + 8 * (D.n * (1 + D.n ^ 2 * ((2 * M) ^ 2 * |ρ|)) ^ 2)) * T) M0 h
  refine ⟨C ^ 2, fun x P a c s S q => ?_⟩
  have FreeGradedGenerators : (0 : ℝ) < 2 * M := by positivity
  obtain ⟨γ, g1, g2, lift_compatibility_of_intertwining⟩ := recursive_weight_bound weighted_projectors_mul_inverse a M fun j => ⌊s * c j / (2 * M)⌋
  have t := trace_eq_sum_real_embeddings a (fun j => s * c j - ⌊s * c j / (2 * M)⌋ * (2 * M)) S.1 1
  have t' := (action_iff_mul_action weighted_projectors_mul_inverse S.1 (product_automorphism_of_fixed_vectors _ _ _) t (local_parameter_action_1 g2).1).1 ((local_parameter_action_1 g2).2.2 _ t.1)
  rw [show local_parameter D γ * G a _ _ = G a c s by
    rw [lift_compatibility_of_intertwining, G, G, ← (weighted_projectors_mul_inverse D).2.1]
    exact congrArg (fun z => D.e2 (a.complex_linear_combination_1 z)) (funext fun j => by simp only [block_mem_lie_algebra_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring)] at t'
  have e := automorphy_norm_eq_height_sq (f := f) (k := k) S.1 t'
  rw [ofReal_im, mul_zero, ofReal_zero, mul_zero, norm_residue_map_zero, integrality_test_action_invariant h g1 t.1] at e
  refine e.trans_le (pow_le_pow_left₀ form_weight_nonneg (b _ P (exists_bounded_metric_extension S ?_ t.1)) 2)
  have m : (a.m : ℝ) ≤ D.n := by exact_mod_cast (by simpa using a.ind.fintype_card_le_finrank : a.m ≤ D.n)
  rw [one_smul]
  refine ((matrix_reduction_of_auxiliary_bounds S.1).quadratic_form_sum_le (A := (2 * M) ^ 2 * |ρ|) fun j _ => ?_).trans (by rw [Finset.card_fin]; gcongr)
  rw [N.A.approximate_quadratic_form_smul_diag]
  exact mul_le_mul (pow_le_pow_left₀ (Int.sub_floor_div_mul_nonneg _ FreeGradedGenerators) (Int.sub_floor_div_mul_lt _ FreeGradedGenerators).le 2)
    ((q j).trans (le_abs_self ρ)) ((matrix_reduction_of_auxiliary_bounds S.1).dot_mul_vec_nonneg_of_mem _) (sq_nonneg _)
variable (hx : x ∈ D.X)
include hx
theorem complex_line_polynomial_growth {a : D.CompactDomainData} {c : complex_coordinate_condition a.m ℝ} (T : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, real_pair_transform_condition D (G a c ζ) x y) (hf : f ∈ D.affine_pullback_mem) :
    ∃ (A : ℝ) (e : ℕ), ∀ ζ : ℂ, 0 ≤ ζ.im → ‖complex_line_coefficient a c k f x ζ‖ ≤ A * (1 + ‖ζ‖) ^ e := by
  obtain ⟨-, A, e, hA⟩ := hf
  obtain ⟨C, _, c1, -⟩ := (common_zero_iff_of_span_eq D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (c1 _ exists_bounded_polynomial_coefficients).2.2.2.2
  obtain ⟨B, b, constantZero_1, hB⟩ := analytic_on_complex_ball.Y.norm_linear_combination_polynomial_bound a common_zero_iff_of_span_eq
  have symmetric_shear_conjugation := inner_product_bound_pos_2 hx
  refine ⟨|A| * (1 + C * (B * (1 + ‖block_mem_lie_algebra_iff c‖) ^ b) ^ 2 / sum_100 D x) ^ e / sum_100 D x ^ k, b * 2 * e, fun ζ z => ?_⟩
  obtain ⟨y, t⟩ := T ζ z
  have shifted_commutator_sandwich_eq_zero := mul_pow_submodule_mono hx T le_rfl (mul_nonneg zero_le_two z)
  rw [ofReal_zero, mul_zero, norm_residue_map_zero] at shifted_commutator_sandwich_eq_zero
  have mul_106 : ‖complex_line_coefficient a c k f x ζ‖ * sum_100 D x ^ k ≤ ‖f y‖ := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, ← automorphy_norm_eq_height_sq hx t]
    exact mul_le_mul_of_nonneg_left ((pow_le_of_le_one (by positivity) (pow_le_one₀ symmetric_shear_conjugation.le (inner_product_bound_le_one hx)) two_ne_zero).trans
      (pow_le_pow_left₀ symmetric_shear_conjugation.le shifted_commutator_sandwich_eq_zero k)) (sq_nonneg _)) form_weight_nonneg).2.trans (exists_uniform_weight_power_bound t.1)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := (hB (ζ • block_mem_lie_algebra_iff c) x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1 + ‖ζ • block_mem_lie_algebra_iff c‖ ≤ (1 + ‖block_mem_lie_algebra_iff c‖) * (1 + ‖ζ‖) by rw [norm_smul]; linarith [norm_nonneg ζ, norm_nonneg (block_mem_lie_algebra_iff c)]) b) constantZero_1)
  have scaled_product_le_scaled_sq : ‖y‖ ≤ C * (B * (1 + ‖block_mem_lie_algebra_iff c‖) ^ b) ^ 2 / sum_100 D x * (1 + ‖ζ‖) ^ (b * 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ symmetric_shear_conjugation, pow_mul, mul_assoc, ← mul_pow, mul_assoc, ← mul_pow]
    refine (mul_le_mul_of_nonneg_left shifted_commutator_sandwich_eq_zero (norm_nonneg y)).trans ?_
    rw [← curve_point_vanishing_of_fiber_hypotheses hx t, ← mul_assoc]
    exact mul_le_mul (c1 y t.1).2.2.1 (pow_le_pow_left₀ (norm_nonneg _) ad_mul_vec_eq_inclusion_mul_ad_mul_projection 2) (sq_nonneg _) C0
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc, pow_mul _ _ e, ← mul_pow]
  exact mul_106.trans ((hA y t.1).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) (by
    linarith [one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg ζ) : (1 : ℝ) ≤ 1 + ‖ζ‖) (n := b * 2)]) e) (by positivity) (abs_nonneg A)))
open L Finset in
theorem exists_polynomial_relation_of_periodic (m : h ∈ D.pp x) : ∃ (s : ℕ) (τ : Fin s → ℝ) (κ : Fin s → complex_coordinate_condition D.n ℝ) (Y : complex_coordinate_condition D.n ℝ), Lie.OrthogonalTripotentDecomposition D.L x h τ κ ∧
    ad D.L ℝ (∑ j, κ j) *ᵥ Y = Y ∧ D.PeriodUniformization (I • block_mem_lie_algebra_iff Y) x (NormedSpace.exp (ad D.L ℝ h) *ᵥ x) ∧
      ∀ σ : ℝ, 0 ≤ σ → ∃ y, D.PeriodUniformization (I • block_mem_lie_algebra_iff (σ • Y)) x y := by
  obtain ⟨s, e, l, -, matrix_submodule_bound_combined, o', t2⟩ := spec_of_arithmetic_atlas D x hx h m
  have p := mem_homogeneous_system_1 hx
  have o : CommutingAdjointFamily_1 D.L x e := ⟨o'.adjoint_commutator_estimate, o'.com_108, o'.sl2⟩
  obtain rfl : h = finite_place_sum D.L x e l := t2.trans (sum_congr rfl fun i _ => by rw [siegel_lattice_integrality, smul_smul, mul_comm]; rfl)
  refine ⟨s, l, fun a => siegel_lattice_integrality D.L x (e a), ∑ i, (-2 * (Real.exp (l i) - 1)) • e i, ⟨rfl, fun a => ⟨(matrix_submodule_bound_combined a).1, fun z => (matrix_submodule_bound_combined a).2 ?_,
    mem_positive_subspace_iff.2 (subset_polynomial_of_lattice_integrality p _), ?_⟩, fun a a' d => ⟨?_, ?_⟩, fun ε => ?_⟩, ?_, ?_, fun σ z => ?_⟩
  · rw [← o.box_divisibility_of_separation a, z, ad_zero_2, zero_mulVec]
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, o.adjoint_basis_sub_projection p, mulVec_sub, o.box_divisibility_of_separation, o.reflection_negates_vector p, mulVec_sub, mulVec_neg, o.box_divisibility_of_separation,
      o.reflection_negates_vector p, neg_neg]
  · have := o.transfer_derivation_bounds p (Pi.single a 1) (Pi.single a' 1)
    rwa [finite_place_sum_single, finite_place_sum_single] at this
  · rw [Lie.exists_integral_commutator_expansion, Lie.exists_integral_commutator_expansion, o.adjoint_basis_sub_projection p, mulVec_sub, o.is_term_grouped_coefficients d, o.ad_basis_transform_zero p d, sub_self]
  · have := o.adjoint_quartic_relation p (ε := fun a => ((ε a : ℤ) : ℝ)) fun a => by rcases Int.units_eq_one_or (ε a) with q | q <;> simp [q]
    simpa only [finite_place_sum, Int.cast_smul_eq_zsmul, Units.smul_def] using this
  · have := o.weighted_transform_of_iteration fun _ => 1
    simp only [finite_place_sum, one_smul] at this
    simp only [mulVec_sum, mulVec_smul, this]
  · obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def p) ((finite_place_sum_mem (e := e) p l).sym p)
    have a := o.cont_diff_at_complex_linear_apply p _ c Real.exp
    simp only [← (exp_ad_and_neg_eq c).1, Real.exp_neg, Real.exp_zero, one_smul] at a
    convert analytic_derivative_property_1 D _ e (fun i => Real.exp (l i)) x hx o' fun i => Real.exp_pos _ using 1
    rw [a, frame_residual, sub_add_eq_add_sub, add_sub_assoc, ← sum_sub_distrib]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [show N.exists_rational_intertwiner_of_weight_vanishing D x = affine_map_intertwines D.L x from rfl]; module)
  · rw [show σ • ∑ i, (-2 * (Real.exp (l i) - 1)) • e i = ∑ i, (-2 * (1 + σ * (Real.exp (l i) - 1) - 1)) • e i from
      smul_sum.trans (sum_congr rfl fun i _ => by module)]
    exact ⟨_, analytic_derivative_property_1 D _ e (fun i => 1 + σ * (Real.exp (l i) - 1)) x hx o' fun i => by
      linarith [mul_nonneg z (sub_nonneg.2 (Real.one_le_exp (matrix_submodule_bound_combined i).1.le))]⟩
omit hx

theorem canonical_height_reduction (prime_condition_of_exponent_one : analytic_differential_hypothesis_5) : graded_vanishing_filtration_bound_2 := fun D T M k f M0 hf => by
  obtain ⟨c₀, -, prime_condition_of_exponent_one⟩ := prime_condition_of_exponent_one D.n
  obtain ⟨C, b⟩ := weighted_norm_sq_bound T (T ^ c₀) M0 hf
  refine ⟨√(C * ((2 ^ (D.n * 2)) ^ 2) ^ k), fun y x h S => Real.le_sqrt_of_sq_le ?_⟩
  obtain ⟨P, -, -, -, K, -⟩ := exists_bounded_witt_lift S
  have hx := K.1
  obtain ⟨s, τ, κ, Y, F, e, t, u⟩ := exists_polynomial_relation_of_periodic hx S.pt.2.2.1
  obtain ⟨a, a1, a2⟩ := (prime_condition_of_exponent_one D le_rfl T 1 y x h s τ κ one_pos S F).2.2.1
  obtain ⟨c, rfl⟩ : ∃ c, upper_half_plane_quadruple a c = Y := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((a1.top Y).1 e)
  replace t : real_pair_transform_condition D (G a c I) x y := by rw [G, linear_combination_smul, S.pt.2.2.2]; exact t
  replace u : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, real_pair_transform_condition D (G a c ζ) x y := fun ζ z => exists_real_pair_transform_of_imaginary_part hx (by
    rw [G, linear_combination_smul, show (I * ζ.im) • block_mem_lie_algebra_iff (upper_half_plane_quadruple a c) = I • block_mem_lie_algebra_iff (ζ.im • upper_half_plane_quadruple a c) from funext fun i => by simp [block_mem_lie_algebra_iff, mul_assoc]]
    exact u _ z)
  obtain ⟨A, e, g⟩ := complex_line_polynomial_growth (k := k) hx u hf.1
  have symmetric_shear_conjugation := inner_product_bound_pos_2 hx
  have com_109 := fun s => b x P a c s K fun j => quadratic_form_eq_neg_dot_product x _ ▸ a2 j
  have shifted_commutator_sandwich_eq_zero := pow_le_pow_left₀ (norm_nonneg _) (norm_at_i_le (M := √(C / sum_100 D x ^ k))
    (fun ζ z => (u ζ z).elim fun _ t => (analytic_at_complex_line_coefficient hx t hf.1.1).differentiableAt) g fun s =>
      Real.le_sqrt_of_sq_le ((le_div_iff₀ (by positivity)).2 (com_109 s))) 2
  have C0 : 0 ≤ C := le_trans (by positivity) (com_109 0)
  rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at shifted_commutator_sandwich_eq_zero
  have mul_106 := residue_norm_comparison hx (S := {ζ | 0 ≤ ζ.im}) u (u := I * (2 * I.im : ℝ)) (v := I) (t := 2⁻¹) (by norm_num) (by norm_num) fun r m => by
    have m : r.im < 0 := not_le.1 m
    have k := norm_add_le (I - r) I
    have k' := (le_abs_self _).trans (abs_im_le_norm (I - r))
    rw [sub_im, I_im] at k'
    rw [norm_I] at k
    rw [show I * (2 * I.im : ℝ) - r = I - r + I by rw [I_im]; push_cast; ring]
    linarith
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at mul_106
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := lie_representation_comparison hx t
  have tendsto_inv_pow_at_top_zero : 0 ≤ lie_representation_of_adjoint_generation D y x := div_nonneg (mul_pos (inner_product_bound_pos_2 t.1) symmetric_shear_conjugation).le (sq_nonneg _)
  have scaled_product_le_scaled_sq : ‖compatible_residue_maps a c x (I * (2 * I.im : ℝ))‖ * lie_representation_of_adjoint_generation D y x ≤ sum_100 D x * (2 ^ (D.n * 2)) ^ 2 :=
    le_of_mul_le_mul_right (by
      rw [mul_assoc, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, mul_left_comm, mul_assoc, ← mul_pow, ← sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) mul_106 2) symmetric_shear_conjugation.le) (pow_pos (norm_pos_iff.2 (residue_map_ne_zero hx t)) 2)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← automorphy_norm_eq_height_sq hx t, mul_assoc, ← mul_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) scaled_product_le_scaled_sq k) (sq_nonneg _)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right shifted_commutator_sandwich_eq_zero (by positivity)

end finite_scale_index.polynomial_differentiation_condition_1.H
