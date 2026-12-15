import P.ExistsUniformTraceBound_M49227
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ExistsBoundedWeightsPreservingAddition_M09600
import P.UniformPowerMemTransformSet_M28889
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (Ari_100 polynomial_ideal_point_set_condition pairing_condition_of_abs_det_le)
section
variable {p n N N' : ℕ} {Lt : IntegralLieBracket n} {q : prime_matrix_type p} {c c' : ℤ} {h : complex_coordinate_condition n ℚ_[q.1.1]} {τ τ' g : transform_compatible n (EventuallyRingHom p)}
end
theorem weighted_irreducibility_bound (A coordinate_field_const n : ℕ) : PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds A).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds coordinate_field_const).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds n))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun c => ∀ Z i j k : ℕ, 3 ≤ Z → i ≤ (3 * Z) ^ coordinate_field_const → j ≤ (3 * Z) ^ coordinate_field_const → k ≤ n →
    Le Z (A * (i + j) + k : ℕ) c :=
  ⟨_, fun Z i j k z a b d =>
    have determinant_product_equations_of_fintype : (2 : ℝ) ≤ Z := by exact_mod_cast (by omega : 2 ≤ Z)
    have t := ((Le.c determinant_product_equations_of_fintype 3).sum_sq_norm_inner_matrix_mul_vec_eq (j := 1) ⟨determinant_product_equations_of_fintype, Z.cast_nonneg, (pow_one _).ge⟩).valuation_eq_uniformizer_pow_2 coordinate_field_const
    ((Le.c determinant_product_equations_of_fintype A).sum_sq_norm_inner_matrix_mul_vec_eq ((t.o153732 a).nonarchimedean_sum_le_one_mul (t.o153732 b))).nonarchimedean_sum_le_one_mul ((Le.c determinant_product_equations_of_fintype n).o153732 d)⟩
variable {D : IsHypersurfacePresentation}
theorem polynomial_bound_of_field_extension (grp : integral_prime_condition) (split_frame_polynomial_bound : uniform_power_mem_transform_set) (red : prime_integral_condition) (rat : siegel_generator_step_condition) (exists_fiber_sum_ge_div : prime_integrality_condition_3) (intermediate_field_of_finite_bound : relation_witness_locus_of_mapped_gamma) (keep : prime_matrix_condition) (exists_ring_model_of_product_independence : polynomial_family_property_1) (eta_100 : ad_kernel_eq_padic_fixed_space) (algebraic_subalgebra_bound : prime_matrix_bound_condition_1)
    (h_arg_4930 : has_prescribed_valuation_exponents.field_extension_polynomial_condition) : exists_commuting_vector_stabilizer := fun D C g complexity_select_option => by
  obtain ⟨cG, hG, grp⟩ := grp D C g complexity_select_option
  obtain ⟨pre_100, hI, split_frame_polynomial_bound⟩ := split_frame_polynomial_bound D C g complexity_select_option
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, red⟩ := red D C g complexity_select_option
  obtain ⟨integer_ring_criterion_of_saturation, -, rat⟩ := rat D C g complexity_select_option
  obtain ⟨coordinate_field_const, -, exists_fiber_sum_ge_div⟩ := exists_fiber_sum_ge_div D C g complexity_select_option
  obtain ⟨valuation_extension_of_approximation, -, intermediate_field_of_finite_bound⟩ := intermediate_field_of_finite_bound D C g complexity_select_option
  obtain ⟨coordinate_transform, norm_sq_mul_pow_le_sum_of_squares⟩ := exists_polynomial_condition_of_det_ne_zero D.n
  obtain ⟨polynomial_reduction_of_finite_count, par_102⟩ := weighted_irreducibility_bound (cG * coordinate_transform) coordinate_field_const (pre_100 * D.n)
  refine ⟨cG + pre_100 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + coordinate_field_const + valuation_extension_of_approximation + polynomial_reduction_of_finite_count + 3, by omega, fun p hp e eg hc q P b γ u h2 bs m0 root_system_element ⟨U₀, a0, exi_138⟩ cg => ?_⟩
  obtain ⟨gp, sub, -, -, tau⟩ := grp p e eg (by omega)
  have gi := gp _ (.inl (.inr rfl))
  obtain ⟨h_mem_1524, core_of_explicit_bounds⟩ := split_frame_polynomial_bound p e eg (by omega)
  obtain ⟨r1, r2, -⟩ := red p e eg (by omega)
  have projection_eq_of_bracket_eq_zero : 3 < p := by omega
  have h_loc_13039 := bs.2.2.2.1
  have u0 : (scaled_mul_mem_filtration D.L ℚ).det ≠ 0 := killing_det_ne_zero D.mem
  have lq : ∀ M, ∀ k ∈ exists_subgroup_matrix_decomposition D p M, matrix_radius_condition ‖(q.1.1 : ℚ_[q.1.1])‖ (eval_polynomial_substitution q k - 1) → ∃ a, ad D.L _ a ∈ Algebra.adjoin ℚ_[q.1.1] {eval_polynomial_substitution q k} ∧
      ∀ z, ad D.L _ a *ᵥ z = 0 ↔ eval_polynomial_substitution q k *ᵥ z = z := fun M k m a => eta_100 D _ _ h2 (product_field_automorphism_of_transform (core_of_explicit_bounds k m.1).1 q) fun i j => ⟨a i j, by
    rw [inv_eq_right_inv (B := eval_polynomial_substitution q k⁻¹) (by rw [← map_mul, K.mul_inv_of_mem_fiber projection_eq_of_bracket_eq_zero m.1, map_one])]
    exact valuation_condition_iff_cartier.1 m.2.2 q i j⟩
  have triple_iterate_le_of_ack_bound : ∀ M, ∀ k ∈ exists_subgroup_matrix_decomposition D p M, matrix_radius_condition ‖(M : ℚ_[q.1.1])‖ (eval_polynomial_substitution q k - 1) := fun M k m => by
    have := cartier_iff_substitution_radius.1 (valuation_condition_iff_cartier_1.1 m.2.1 q)
    rwa [map_sub, map_one] at this
  obtain ⟨a, a1, a2⟩ := lq 3 γ h_loc_13039 (substitution_sub_one_radius root_system_element q cg)
  obtain ⟨h, h', z, z', evr_100, blm_100, def_100⟩ := exi_138 a ((intermediate_field_of_finite_bound p e eg (by omega) P b γ bs q).exists_spanning_families_of_power_bound a1)
    fun x m => mul_vec_mem_of_mem_adjoin_1 (mul_vec_mem_root_coroot_span (keep D C _ _ u U₀ m0 a0) root_system_element q) a1 _ (mem_root_coroot_span m)
  have function_subring_on : ∀ M N, Ari_100 p M → ∀ θ ∈ fib_100 D p, CompatibleValuationFamily P (P.exists_congruent_factor θ) → matrix_level_condition N θ → ∀ τ ∈ e.eventual_transform_set, Commute τ γ → Commute τ θ →
      ∃ i ≤ (M * N * p) ^ coordinate_field_const, ∃ j ≤ (M * N * p) ^ coordinate_field_const, i ≠ j ∧ ∃ κ ∈ exists_subgroup_matrix_decomposition D p M, ∃ η ∈ e.eventual_transform_set, η = τ ^ i * κ * τ⁻¹ ^ j ∧ Commute η γ ∧
        Commute η θ ∧ CompatibleValuationFamily P (P.exists_congruent_factor η) := fun M N l θ m r d τ m' k k' => by
    have t : ∀ (i : ℕ) {x}, Commute τ x → (τ ^ i)⁻¹ * x * τ ^ i = x := fun i x k => by
      rw [Matrix.mul_assoc, ← (k.pow_left i).eq, ← Matrix.mul_assoc, K.inv_mul_of_mem_fiber projection_eq_of_bracket_eq_zero (pow_mem_fiber_index (sub m') i), Matrix.one_mul]
    obtain ⟨i, ist_101, j, derivation_coordinate_eq_sum, ne, κ, h_mem_1338, h_le_2666, h_le_4011, h_le_4886, eta_lt_quarter⟩ := exists_fiber_sum_ge_div p e eg (by omega) M N γ θ ℕ (Finset.range ((M * N * p) ^ coordinate_field_const + 1))
      (fun _ => P) (τ ^ ·) l (by simp) m fun i _ => ⟨(rat p e eg (by omega) P b γ bs).1, r, pow_mem_fiber_index (sub m') i,
        by rw [t i k]; exact level_one_of_subgroup_mem projection_eq_of_bracket_eq_zero h_loc_13039, by rwa [t i k']⟩
    exact ⟨i, Finset.mem_range_succ_iff.1 ist_101, j, Finset.mem_range_succ_iff.1 derivation_coordinate_eq_sum, ne, κ, h_mem_1338, _, h_le_2666, by rw [inv_pow'], h_le_4011, h_le_4886,
      ((r2 _ _).2 eta_lt_quarter).1⟩
  have lv : ∀ m, Ari_100 p (3 * q.1.1 ^ m) := fun m => ⟨Nat.mul_pos three_pos (pow_pos q.1.2.pos m), dvd_mul_right _ _,
    (K.curve_point_vanishing_of_fiber_hypotheses projection_eq_of_bracket_eq_zero).mul_left (K.eventually_distance_bound_of_rationality hp.out q m)⟩
  have exists_simultaneous_valuation_decomposition : ∀ x ∈ e.eventual_transform_set, ∀ k : ℕ, x ^ k ∈ e.eventual_transform_set := fun x m k =>
    Nat.rec (pow_zero x ▸ gi.1) (fun k ih => pow_succ x k ▸ (gi.2 _ ih).2.2 _ m) k
  have exists_uniform_adjoint_residual_bound : ∀ τ ∈ e.eventual_transform_set, ∀ j : ℕ, τ⁻¹ ^ j * τ ^ j = 1 := fun τ m j => by rw [inv_pow', K.inv_mul_of_mem_fiber projection_eq_of_bracket_eq_zero (pow_mem_fiber_index (sub m) j)]
  have eventually_map_ne_zero : ∀ {i j : ℕ}, i ≠ j → j * (-cG : ℤ) + i * cG ≠ 0 := fun {i j} ne f => ne (by
    have : (cG : ℤ) * i = cG * j := by linarith
    exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.2 hG.ne') this)
  constructor
  · obtain ⟨τ, h_le_5033, (h_le_3396 : polynomial_matrix_compatibility D.L q cG h τ)⟩ := tau q h z
    obtain ⟨P₀, w, h_le_5781, component_mul_projection_apply⟩ := matrix_approximation_polynomial_condition.exists_integer_basis_of_coeff_bound z
    obtain ⟨r, tendsto_inv_pow_at_top_zero, exists_integral_commutator_expansion⟩ := exists_pos_matrix_radius P₀
    obtain ⟨s, s0, bs'⟩ := exists_pos_matrix_radius P₀⁻¹
    obtain ⟨m, hm⟩ := small q.1.1 (s * r)
    have galois_valuation_estimate : ∀ k ∈ exists_subgroup_matrix_decomposition D p (3 * q.1.1 ^ (m + 1)), matrix_radius_condition ‖(q.1.1 : ℚ_[q.1.1])‖ (exists_alg_equiv_of_fixed_values (matrix_local_condition_inv h_le_5781).2 (matrix_local_condition_inv h_le_5781).1 (eval_polynomial_substitution q k) - 1) := fun k f => by
      rw [map_sub_one_rev]
      refine fun i j => ((bs'.mul (fun i j => (triple_iterate_le_of_ack_bound _ k f i j).trans (padic_norm_le_of_dvd q (dvd_mul_left _ _))) s0.le (norm_nonneg _)).mul exists_integral_commutator_expansion
        (by positivity) tendsto_inv_pow_at_top_zero.le i j).trans ?_
      rw [pow_succ, Nat.cast_mul, norm_mul]
      nlinarith [norm_nonneg (q.1.1 : ℚ_[q.1.1])]
    obtain ⟨i, -, j, -, ne, κ, h_mem_1338, η, h_le_2666, h_le_4011, h_le_4886, -, eta_lt_quarter⟩ := function_subring_on _ 1 (lv (m + 1)) 1 (sub gi.1) (by rw [witt_lift_one_apply]; exact (r1 P bs.projective_chart_valuation_estimate).1)
      (matrix_level_one one_pos) τ h_le_5033 (h_le_3396.commute_local_parameter_pow z (core_of_explicit_bounds γ h_loc_13039.1).1 ((a2 h).1 (by rw [ad_mul_vec_eq_neg_swap, evr_100, neg_zero]))) (.one_right _)
    have e1 : P₀⁻¹ * eval_polynomial_substitution q (τ⁻¹ ^ j) * (eval_polynomial_substitution q (τ ^ j) * P₀) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ P₀, ← map_mul, exists_uniform_adjoint_residual_bound τ h_le_5033, map_one, Matrix.one_mul, (matrix_local_condition_inv h_le_5781).2]
    have e2 : exists_alg_equiv_of_fixed_values e1 (mul_eq_one_comm.1 e1) (eval_polynomial_substitution q η) = (diagonal fun a => (q.1.1 : ℚ_[q.1.1]) ^ ((j * (-cG : ℤ) + i * cG) * w a)) *
        exists_alg_equiv_of_fixed_values (matrix_local_condition_inv h_le_5781).2 (matrix_local_condition_inv h_le_5781).1 (eval_polynomial_substitution q κ) := by
      simp only [exists_alg_equiv_of_fixed_values, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← Matrix.one_mul (diagonal _), ← (matrix_local_condition_inv h_le_5781).2, Matrix.mul_assoc _ P₀, ← mul_eq_mul_diagonal_of_eigenvectors fun a =>
        (((h_le_3396.exi_104 (K.inv_mul_of_mem_fiber projection_eq_of_bracket_eq_zero (sub h_le_5033))).pow j).mul (h_le_3396.pow i)).2 _ _ (component_mul_projection_apply a), h_le_4011]
      simp only [map_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P₀, (matrix_local_condition_inv h_le_5781).1, Matrix.one_mul, ← Matrix.mul_assoc _ (eval_polynomial_substitution q (τ ^ j)), ← map_mul, exists_uniform_adjoint_residual_bound τ h_le_5033, map_one,
        Matrix.one_mul]
    refine ⟨η, h_le_2666, eta_lt_quarter, h_le_4886, fun k com_109 => algebraic_subalgebra_bound D _ _ (P₀ * (diagonal fun a => if w a = 0 then 1 else 0) * (P₀⁻¹ * eval_polynomial_substitution q (τ⁻¹ ^ j))) h
      (h_mem_1524 _ (exists_simultaneous_valuation_decomposition η h_le_2666 k) q) (matrix_approximation_polynomial_condition.is_semisimple_ad_of_commuting z) blm_100 ?_ fun v f f' => ?_⟩
    · rw [← Matrix.mul_assoc (ad D.L _ h), ← Matrix.mul_assoc (ad D.L _ h), mul_eq_mul_diagonal_of_eigenvectors component_mul_projection_apply, Matrix.mul_assoc P₀, diagonal_mul_diagonal,
        show (diagonal _ : transform_compatible D.n ℚ_[q.1.1]) = 0 from diagonal_eq_zero.2 (funext fun a => by split_ifs <;> simp [*]),
        Matrix.mul_zero, Matrix.zero_mul]
    · rw [← one_mulVec v, ← mul_eq_one_comm.1 e1, ← mulVec_mulVec, hyp (galois_valuation_estimate κ h_mem_1338) (galois_valuation_estimate _ (K.inv_mem_matrix_set projection_eq_of_bracket_eq_zero h_mem_1338)) (by
        rw [← map_mul, ← map_mul, K.inv_mul_of_mem_fiber projection_eq_of_bracket_eq_zero h_mem_1338.1, map_one, map_one]) com_109 (j := D.n) (v := (P₀⁻¹ * eval_polynomial_substitution q (τ⁻¹ ^ j)) *ᵥ v) (by
          rw [← e2, ← map_pow, ← map_pow, map_sub_one_rev, ← map_pow, show exists_alg_equiv_of_fixed_values e1 _ _ = _ * _ * _ from rfl, mulVec_mulVec,
            Matrix.mul_assoc _ (eval_polynomial_substitution q (τ ^ j) * P₀), mul_eq_one_comm.1 e1, Matrix.mul_one, ← mulVec_mulVec]
          exact by rw [show (eval_polynomial_substitution q (η ^ k) - 1) ^ D.n *ᵥ v = 0 from f, mulVec_zero]) fun a o => ?_, mulVec_zero]
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_zero P₀, (mulVec_injective_iff_isUnit.2 h_le_5781).eq_iff] at f'
      have := congrFun f' a
      rwa [mulVec_diagonal, if_pos ((mul_eq_zero.1 o).resolve_left (eventually_map_ne_zero ne)), one_mul] at this
  · intro t θ N cN exists_rational_intertwiner_of_weight_vanishing matrix_condition_of_principal_part weierstrass_invariants_and_torsion_mem
    obtain ⟨h, z, hb, h_le_4863⟩ := norm_sq_mul_pow_le_sum_of_squares D.L _ h' u0 z'
    have auxiliary_height_bound : ∀ x, ad D.L _ h *ᵥ x = 0 ↔ eval_polynomial_substitution q γ *ᵥ x = x := fun x => ((h_le_4863 x).symm.trans (def_100 x).symm).trans (a2 x)
    obtain ⟨τ, h_le_5033, (h_le_3396 : polynomial_matrix_compatibility D.L q cG h τ)⟩ := tau q h z
    have h_loc_2636 := h_le_3396.exi_104 (K.inv_mul_of_mem_fiber projection_eq_of_bracket_eq_zero (sub h_le_5033))
    have h_loc_23115 := adic_completion_congr hp.out projection_eq_of_bracket_eq_zero root_system_element (exists_ring_model_of_product_independence D C _ _ u m0 t matrix_condition_of_principal_part)
    have h_loc_22480 : skew_adjoint_of_hermitian_contraction p θ ∈ fib_100 D p := K.skew_adjoint_mem_fiber exists_rational_intertwiner_of_weight_vanishing.1
    have h_loc_7957 : eval_polynomial_substitution q (skew_adjoint_of_hermitian_contraction p θ) *ᵥ h = h := (pow_one (θ.map Rat.cast : transform_compatible D.n ℚ_[q.1.1]) ▸ (exists_rational_intertwiner_of_weight_vanishing.local_bound_matrix_image one_pos h).2 (by
      rw [ad_mul_vec_eq_neg_swap, (auxiliary_height_bound _).2 (polynomial_pow_fix_iff_mul_vec_zero.1 h_loc_23115 q), neg_zero]) :)
    have h_loc_15021 : ∀ i : ℕ, CompatibleValuationFamily P (P.exists_congruent_factor (skew_adjoint_of_hermitian_contraction p θ ^ i)) := fun i => by
      induction i with
      | zero => rw [pow_zero, witt_lift_one_apply]; exact (r1 P bs.projective_chart_valuation_estimate).1
      | succ i ih => exact (((r2 _ _).2 ih).2.1 ⟨P.y, _, P.E * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses θ⁻¹⟩ (.inr ⟨N, cN, θ, exists_rational_intertwiner_of_weight_vanishing.1, (exists_rational_intertwiner_of_weight_vanishing.y matrix_condition_of_principal_part).symm,
          by simp [WittCoordinateLift.exists_congruent_factor, bs.1, pow_succ'], by rw [Matrix.mul_assoc, ← matrix_lift_mul_2, K.inv_mul_of_weighted_pullback exists_rational_intertwiner_of_weight_vanishing.1, transform_single_one, Matrix.mul_one]; rfl⟩)).valuation_comparison_of_linear_forms P.E
    have h_loc_21170 := h_le_3396.commute_local_parameter_pow z (core_of_explicit_bounds γ h_loc_13039.1).1 ((auxiliary_height_bound h).1 (ad_mul_vec_self_1 h))
    have h_loc_20202 := h_le_3396.commute_local_parameter_pow z (core_of_explicit_bounds _ h_loc_22480).1 h_loc_7957
    have h_loc_23986 : matrix_level_condition N (skew_adjoint_of_hermitian_contraction p θ) := matrix_level_of_ideal_point (ideal_point_of_weighted_pullback exists_rational_intertwiner_of_weight_vanishing.1)
    obtain ⟨i, ist_101, j, derivation_coordinate_eq_sum, ne, κ, h_mem_1338, η, h_le_2666, h_le_4011, h_le_4886, eta_lt_quarter, h_arg_6347⟩ := function_subring_on _ N (lv 1) _ h_loc_22480 (pow_one (skew_adjoint_of_hermitian_contraction p θ) ▸ h_loc_15021 1) h_loc_23986 τ h_le_5033 h_loc_21170 h_loc_20202
    have h_loc_7547 : Commute κ γ := by
      have := (((continuous_at_period_matrix (gi.2 _ h_le_5033).1 h_loc_21170).pow_left i).mul_left h_le_4886).mul_left (h_loc_21170.pow_left j)
      rwa [h_le_4011, Matrix.mul_assoc, Matrix.mul_assoc, exists_uniform_adjoint_residual_bound τ h_le_5033, Matrix.mul_one, ← Matrix.mul_assoc, exists_uniform_adjoint_residual_bound τ h_le_5033, Matrix.one_mul] at this
    have h_loc_14707 := (core_of_explicit_bounds κ h_mem_1338.1).1
    have h_loc_8505 : eval_polynomial_substitution q κ *ᵥ h = h := by
      obtain ⟨x, -, deformed_anticommutator⟩ := lq _ κ h_mem_1338 fun i j => (triple_iterate_le_of_ack_bound _ κ h_mem_1338 i j).trans (padic_norm_le_of_dvd q ((dvd_pow_self _ one_ne_zero).mul_left _))
      have := (deformed_anticommutator a).2 (fixed_of_padic_approximation u0 (product_field_automorphism_of_transform h_loc_14707 q) (Algebra.commute_of_mem_adjoin_singleton_of_commute a1 (h_loc_7547.map (eval_polynomial_substitution q))))
      exact (deformed_anticommutator h).1 (by rw [ad_mul_vec_eq_neg_swap, (h_le_4863 x).1 ((def_100 x).1 (by rw [ad_mul_vec_eq_neg_swap, this, neg_zero])), neg_zero])
    have T := (h_loc_2636.pow j).mul (h_le_3396.pow i)
    have h_loc_22020 : η = τ⁻¹ ^ j * τ ^ i * κ := by
      rw [h_le_4011, ← ((h_loc_2636.pow j).commute_local_parameter_pow z ⟨((gi.2 _ (exists_simultaneous_valuation_decomposition τ h_le_5033 i)).1).mul h_loc_14707.1, SurjectiveParabolicLieEndomorphism.mul (core_of_explicit_bounds _ (pow_mem_fiber_index (sub h_le_5033) i)).1.2 h_loc_14707.2⟩ (by
        rw [map_mul, ← mulVec_mulVec, h_loc_8505, (h_le_3396.pow i).2 h 0 (by simp [ad_mul_vec_self_1])]; simp)).eq, Matrix.mul_assoc]
    have h_loc_17497 := T.commute_local_parameter_pow z h_loc_14707 h_loc_8505
    have h_le_157 : κ ∈ exists_subgroup_matrix_decomposition D p 3 := ⟨h_mem_1338.1, fun i j q' => (h_mem_1338.2.1 i j q').trans (padic_norm_le_of_dvd q' (dvd_mul_right _ _)), h_mem_1338.2.2⟩
    obtain ⟨_, hy, -⟩ := bs.projective_chart_valuation_estimate.1
    obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_rational_intertwiner_of_weight_vanishing.exi_114 h_arg_4930 hy matrix_condition_of_principal_part hI (eta_lt_quarter.map (eval_polynomial_substitution q))
    have h_mem_1087 : skew_adjoint_of_hermitian_contraction p θ ^ (pre_100 * k) ∈ e.eventual_transform_set := pow_mul (skew_adjoint_of_hermitian_contraction p θ) pre_100 k ▸ exists_simultaneous_valuation_decomposition _ (core_of_explicit_bounds _ h_loc_22480).2 k
    have h_loc_23484 := (gi.2 _ h_le_2666).2.2 _ h_mem_1087
    have is_compatible_lie_extension : 0 < q.1.1 * N := Nat.mul_pos q.1.2.pos exists_rational_intertwiner_of_weight_vanishing.1.1
    have exists_monic_division_degree_bound : ∀ a b c, a + b ≤ c → q.1.1 ^ a * 1 * N ^ b ∣ (q.1.1 * N) ^ c := fun a b c f => by
      rw [mul_one, mul_pow]
      exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
    have fx : ∀ m, 0 < m → ∀ v, eval_polynomial_substitution q η ^ m *ᵥ v = v → eval_polynomial_substitution q γ *ᵥ v = v := fun m m1 v f => by
      have h_loc_23158 := product_field_automorphism_of_transform (core_of_explicit_bounds _ (pow_mem_fiber_index (sub h_le_2666) m)).1 q
      have h_loc_22466 : eval_polynomial_substitution q (η ^ m) *ᵥ h = h := map_pow (eval_polynomial_substitution q) η m ▸ exists_uniform_stabilizer_power (by
        rw [h_loc_22020, map_mul, ← mulVec_mulVec, h_loc_8505, T.2 h 0 (by simp [ad_mul_vec_self_1])]; simp) m
      refine (auxiliary_height_bound v).1 (z.local_bound_matrix_image (W := LinearMap.eqLocus (eval_polynomial_substitution q (η ^ m)).mulVecLin .id) (fun v (f : eval_polynomial_substitution q (η ^ m) *ᵥ v = v) =>
        (SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion h_loc_23158.2 h v).trans (by rw [h_loc_22466, f]; rfl)) (fun l analytic_at_of_local_condition v (f : eval_polynomial_substitution q (η ^ m) *ᵥ v = v) o => by_contra fun v0 => ?_) v (map_pow (eval_polynomial_substitution q) η m ▸ f :))
      replace f := congrArg norm f
      rw [h_loc_22020, h_loc_17497.eq, h_loc_17497.symm.mul_pow, map_mul, ← mulVec_mulVec, matrix_radius_condition.symplectic_similitude_product_transport (cartier_iff_substitution_radius.1 ((cartier_operator_and_inv h_le_157 q).1.pow m))
        (cartier_iff_substitution_radius.1 ((cartier_operator_and_inv h_le_157 q).2.pow m)) (by rw [← map_mul, exists_uniform_adjoint_residual_bound κ (mem_integral_set_of_level_three h_le_157), map_one]), (T.pow m).2 v l o, norm_smul,
        mul_eq_right₀ (norm_ne_zero_iff.2 v0), norm_zpow, zpow_eq_one_iff_right₀ (norm_nonneg _) Padic.norm_p_lt_one.ne] at f
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 m1.ne') (eventually_map_ne_zero ne)) analytic_at_of_local_condition f
    refine ⟨_, h_loc_23484, ((r2 _ _).2 (h_loc_15021 _)).2.1 _ (.inl (witt_lift_action_mul (P := P) _ _ ▸ ((r2 _ _).2 h_arg_6347).2.2 _ (sub h_mem_1087))),
      h_le_4886.mul_left (Commute.pow_left (commute_of_mem_adjoin_1 exists_rational_intertwiner_of_weight_vanishing.2.1 (core_of_explicit_bounds γ h_loc_13039.1).1 h_loc_23115).symm _), fun m m1 v v' f f' => ?_,
      polynomial_pow_fix_iff_mul_vec_zero.2 fun q' => exists_rational_intertwiner_of_weight_vanishing.exists_base_coordinates_of_galois_stable_line (product_field_automorphism_of_transform (core_of_explicit_bounds _ (sub h_loc_23484)).1 q') one_pos (pow_one (θ.map Rat.cast : transform_compatible D.n ℚ_[q'.1.1]) |>.symm ▸
        (eta_lt_quarter.mul_left ((Commute.refl _).pow_left _)).map (eval_polynomial_substitution q')), ?_, ?_⟩
    · have t : ∀ v, eval_polynomial_substitution q ((η * skew_adjoint_of_hermitian_contraction p θ ^ (pre_100 * k)) ^ m) *ᵥ v = v → _ := fun v f => mul_106 m m1 v (by
        rwa [map_pow, map_mul, map_pow] at f)
      exact equivariant_domain_prime_relation q root_system_element weierstrass_invariants_and_torsion_mem (t v f).1 (t v' f').1 (fx m m1 v (t v f).2) (fx m m1 v' (t v' f').2)
    · refine ((h_loc_22020 ▸ (T.prime_power_condition_of_eigenvalue_bound z (A := cG * coordinate_transform * (i + j)) fun l x x0 o => ?_).mul (level_one_of_subgroup_mem projection_eq_of_bracket_eq_zero h_le_157).prime_power_condition_of_eigenvalue_bound h_loc_17497).mul (h_loc_23986.pow _).prime_power_condition_of_eigenvalue_bound
        (eta_lt_quarter.pow_right _)).galois_prime_set_estimate (exists_monic_division_degree_bound _ _ _ ?_) (pow_pos is_compatible_lie_extension _)
      · have := abs_le.1 (hb l x x0 o)
        have a1 := mul_nonneg (mul_nonneg cG.cast_nonneg i.cast_nonneg) (neg_le_iff_add_nonneg'.1 this.1)
        have a2 := mul_nonneg (mul_nonneg cG.cast_nonneg j.cast_nonneg) (sub_nonneg.2 this.2)
        push_cast
        linarith
      · rw [pow_one, mul_assoc 3, mul_assoc 3] at ist_101 derivation_coordinate_eq_sum
        exact_mod_cast (par_102 _ i j _ (h2.trans_le ((Nat.le_mul_of_pos_right _ exists_rational_intertwiner_of_weight_vanishing.1.1).trans (Nat.le_mul_of_pos_right _ hp.out.pos)))
          ist_101 derivation_coordinate_eq_sum (Nat.mul_le_mul_left _ shifted_commutator_sandwich_eq_zero)).up (j := cG + pre_100 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + coordinate_field_const + valuation_extension_of_approximation + polynomial_reduction_of_finite_count + 3) (by omega)
    · obtain ⟨m, d⟩ := T.exists_prime_power_matrix_level (K.mul_inv_of_mem_fiber projection_eq_of_bracket_eq_zero (K.mul_mem_fiber_index (pow_mem_fiber_index (K.fiber_mul_inv_and_mem projection_eq_of_bracket_eq_zero (sub h_le_5033)).2 j) (pow_mem_fiber_index (sub h_le_5033) i)))
      exact ⟨_, ((h_loc_22020 ▸ d.mul (level_one_of_subgroup_mem projection_eq_of_bracket_eq_zero h_le_157)).mul (h_loc_23986.pow _)).galois_prime_set_estimate (exists_monic_division_degree_bound _ _ _ le_rfl) (pow_pos is_compatible_lie_extension _)⟩
end finite_scale_index.RankedValueSpace
