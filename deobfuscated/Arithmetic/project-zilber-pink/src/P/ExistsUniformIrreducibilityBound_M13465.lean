import P.MatrixRelationOfModularCompatibility_M18581
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.AlgebraicConjugateBounds_M42767
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation
open multivariate_polynomial_analytic_hypothesis (Pad_200 Ari_100 Eqv pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition exists_monic_division_degree_bound)
theorem exists_uniform_irreducibility_bound (isa_101 h_loc_23885 c₀ : ℕ) : PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds isa_101).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds h_loc_23885).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds c₀))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun d => ∀ (X : ℝ) (r N B : ℕ), 2 ≤ X → ((B + 2 : ℕ) : ℝ) ≤ X → 0 < r → 0 < N → 0 < c₀ →
    Real.log r ≤ X ^ isa_101 → N ≤ (B + 2) ^ h_loc_23885 → Le X (Real.log (r * N * c₀ : ℕ)) d :=
  ⟨_, fun X r N B hX hB tendsto_inv_pow_at_top_zero n0 c0 hr hN => ((Le.add (i := isa_101) ⟨hX, Real.log_natCast_nonneg r, hr⟩
    ((Le.valuation_eq_uniformizer_pow_2 (i := 1) ⟨hX, Nat.cast_nonneg _, by rwa [pow_one]⟩ h_loc_23885).o153732 hN)).add (Le.c hX c₀)).reindex_bounded_family (Real.log_natCast_nonneg _) (by
      rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      linarith [Real.log_le_self (N.cast_nonneg (α := ℝ)), Real.log_le_self (c₀.cast_nonneg (α := ℝ))])⟩
theorem extension_condition_of_irreducibility (r₀ h_loc_23885 polynomial_reduction_of_finite_count curve_point_bound_of_auxiliary_bounds cS : ℕ) : PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds r₀).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds h_loc_23885).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds polynomial_reduction_of_finite_count).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds curve_point_bound_of_auxiliary_bounds).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds cS))))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun d => ∀ (Z : ℝ) (p B N m N' : ℕ), Le Z p 1 → Le Z (B + 2 : ℕ) 1 → N ≤ (B + 2) ^ h_loc_23885 →
    m ≤ p ^ curve_point_bound_of_auxiliary_bounds → (N' : ℝ) ≤ (N * p + Real.log (((r₀ * N) ^ (r₀ * N * p) ^ polynomial_reduction_of_finite_count) ^ m : ℕ)) ^ cS → Le Z N' d :=
  ⟨_, fun Z p B N m N' hp hB hN hm h =>
    have n := (hB.valuation_eq_uniformizer_pow_2 h_loc_23885).o153732 hN
    have a := (Le.c hp.1 r₀).sum_sq_norm_inner_matrix_mul_vec_eq n
    (((n.mul hp).add (((((a.sum_sq_norm_inner_matrix_mul_vec_eq hp).valuation_eq_uniformizer_pow_2 polynomial_reduction_of_finite_count).sum_sq_norm_inner_matrix_mul_vec_eq ((hp.valuation_eq_uniformizer_pow_2 curve_point_bound_of_auxiliary_bounds).o153732 hm)).sum_sq_norm_inner_matrix_mul_vec_eq a).reindex_bounded_family (Real.log_natCast_nonneg _)
      (by rw [← pow_mul]; exact log_pow_mono _ _))).pow cS).reindex_bounded_family N'.cast_nonneg h⟩
theorem irreducibility_extension_bounds (d₀ h_loc_23885 cN coordinate_field_const cH weierstrass_coordinate_data h_mem_1919 continuous_dbar_norm_sq_sum c nat_matrix_to_real coordinate_transform : ℕ) : PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds d₀).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds h_loc_23885).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds cN).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds coordinate_field_const).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds cH).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds weierstrass_coordinate_data).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds h_mem_1919).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds continuous_dbar_norm_sq_sum).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds c).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds nat_matrix_to_real).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds coordinate_transform))))))))))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun d => ∀ (Z : ℝ) (p B N N' b f : ℕ), 1 < p → Le Z p 1 → Le Z (B + 2 : ℕ) 1 →
    N ≤ (B + 2) ^ h_loc_23885 → Le Z N' d₀ → p ^ b ≤ (N' * p) ^ cN → f ≤ p ^ coordinate_field_const → ∀ n, n = coordinate_field_const * (b + 1) → ∀ N₀,
    N₀ = p ^ (2 * n) * N' * p ^ (2 * n) → Le Z ((weierstrass_coordinate_data * coordinate_field_const * ((2 * n * p + 2) ^ cH + 1) * p ^ (n + 1)) ^ h_mem_1919 + N₀ +
      (N₀ + 2) ^ continuous_dbar_norm_sq_sum * p ^ c + ((N₀ + 2) ^ continuous_dbar_norm_sq_sum + (c + 1) * (f * nat_matrix_to_real)) + (N * p) ^ coordinate_transform : ℕ) d :=
  ⟨_, fun Z p B N N' b f h1 hp hB hN h' hb hf n e N₀ e' =>
    have k := Le.c hp.1
    have exists_factorial_unit_bound : Le Z (p ^ n : ℕ) _ := (((((h'.sum_sq_norm_inner_matrix_mul_vec_eq hp).valuation_eq_uniformizer_pow_2 cN).o153732 hb).sum_sq_norm_inner_matrix_mul_vec_eq hp).valuation_eq_uniformizer_pow_2 coordinate_field_const).o153732 (by rw [e, ← pow_succ, ← pow_mul, mul_comm])
    have p2 : Le Z (p ^ (2 * n) : ℕ) _ := (exists_factorial_unit_bound.valuation_eq_uniformizer_pow_2 2).o153732 (by rw [← pow_mul, mul_comm])
    have n0 : Le Z N₀ _ := ((p2.sum_sq_norm_inner_matrix_mul_vec_eq h').sum_sq_norm_inner_matrix_mul_vec_eq p2).o153732 e'.le
    have d := (n0.nonarchimedean_sum_le_one_mul (k 2)).valuation_eq_uniformizer_pow_2 continuous_dbar_norm_sq_sum
    ((((((((k weierstrass_coordinate_data).sum_sq_norm_inner_matrix_mul_vec_eq (k coordinate_field_const)).sum_sq_norm_inner_matrix_mul_vec_eq ((((((k 2).sum_sq_norm_inner_matrix_mul_vec_eq (exists_factorial_unit_bound.o153732 (Nat.lt_pow_self h1).le)).sum_sq_norm_inner_matrix_mul_vec_eq hp).nonarchimedean_sum_le_one_mul (k 2)).valuation_eq_uniformizer_pow_2 cH).nonarchimedean_sum_le_one_mul (k 1))).sum_sq_norm_inner_matrix_mul_vec_eq
      ((exists_factorial_unit_bound.sum_sq_norm_inner_matrix_mul_vec_eq hp).o153732 (pow_succ p n).le)).valuation_eq_uniformizer_pow_2 h_mem_1919).nonarchimedean_sum_le_one_mul n0).nonarchimedean_sum_le_one_mul (d.sum_sq_norm_inner_matrix_mul_vec_eq (hp.valuation_eq_uniformizer_pow_2 c))).nonarchimedean_sum_le_one_mul
      (d.nonarchimedean_sum_le_one_mul ((k (c + 1)).sum_sq_norm_inner_matrix_mul_vec_eq (((hp.valuation_eq_uniformizer_pow_2 coordinate_field_const).o153732 hf).sum_sq_norm_inner_matrix_mul_vec_eq (k nat_matrix_to_real))))).nonarchimedean_sum_le_one_mul ((((hB.valuation_eq_uniformizer_pow_2 h_loc_23885).o153732 hN).sum_sq_norm_inner_matrix_mul_vec_eq hp).valuation_eq_uniformizer_pow_2 coordinate_transform)⟩
theorem number_field_extension_property_8 : number_field_extension_condition_131 := by
  rintro S ⟨env, rec, root, adic_matrix_lifting_of_estimates, grp, red, split_frame_polynomial_bound, base, rat, field_condition_of_theta_valuation, matrix_criterion_of_valuation_reduction, tor, pass, exists_nonzero_specialization_factor, theta, -, den, ord, -, exists_ring_model_of_product_independence⟩ inner_pow_adjoint hb field_extension_condition_holds_1 tendsto_coeff_sum_smul small
    mab_100 natural_bound_of_minimal_polynomial valuation_subring_coordinate_criterion D complexity_select_option congruent_up_to_unit_transfer r₀ hr h2
  obtain ⟨g, c1, ζ, map_zeta_ratio_inv_action, env⟩ := env D complexity_select_option
  obtain ⟨nat_matrix_to_real, ζ', hR, determinant_product_equations_of_fintype, rec⟩ := rec D complexity_select_option
  obtain ⟨eq_zero_of_forall_lie_eq_zero, hT, root⟩ := root D (3 * r₀) (by omega)
  obtain ⟨z, unit_equation_ratio_height_le, four_tuple_coordinates⟩ := algebraic_conjugate_bounds map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  obtain ⟨weierstrass_coordinate_data, hY, adic_matrix_lifting_of_estimates⟩ := adic_matrix_lifting_of_estimates D _ g complexity_select_option
  obtain ⟨c2, -, grp⟩ := grp D _ g complexity_select_option
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, h3, split_frame_polynomial_bound⟩ := split_frame_polynomial_bound D _ g complexity_select_option
  obtain ⟨integer_ring_criterion_of_saturation, -, base⟩ := base D _ g complexity_select_option
  obtain ⟨curve_point_bound_of_auxiliary_bounds, -, rat⟩ := rat D _ g complexity_select_option
  obtain ⟨valuation_extension_of_approximation, -, field_condition_of_theta_valuation⟩ := field_condition_of_theta_valuation D _ g complexity_select_option
  obtain ⟨polynomial_reduction_of_finite_count, -, matrix_criterion_of_valuation_reduction⟩ := matrix_criterion_of_valuation_reduction D _ g complexity_select_option
  obtain ⟨polynomial_criterion_of_valuation_bounds, -, tor⟩ := tor g.toHomogeneousMonomialCircuit
  obtain ⟨coordinate_field_const, hP, pass⟩ := pass D _ g complexity_select_option
  obtain ⟨polynomial_elimination_of_local_criteria, -, exists_nonzero_specialization_factor⟩ := exists_nonzero_specialization_factor D _ g complexity_select_option
  obtain ⟨h_mem_1919, -, ord⟩ := ord D _ g complexity_select_option
  obtain ⟨rational_representation_exists, -, red⟩ := red D _ g complexity_select_option
  obtain ⟨polynomial_degree_hypothesis_holds, -, field_extension_condition_holds_1⟩ := field_extension_condition_holds_1 D _ g complexity_select_option
  obtain ⟨hle_128, -, tendsto_coeff_sum_smul⟩ := tendsto_coeff_sum_smul D _ g complexity_select_option
  obtain ⟨cS, -, small⟩ := small valuation_subring_coordinate_criterion D _ g complexity_select_option
  obtain ⟨cN, -, mab_100⟩ := mab_100 D _ g complexity_select_option
  obtain ⟨coordinate_transform, -, natural_bound_of_minimal_polynomial⟩ := natural_bound_of_minimal_polynomial D _ g complexity_select_option
  obtain ⟨isa_101, inner_pow_adjoint⟩ := inner_pow_adjoint D complexity_select_option congruent_up_to_unit_transfer g z unit_equation_ratio_height_le
  obtain ⟨cH, hb⟩ := hb D complexity_select_option congruent_up_to_unit_transfer
  obtain ⟨h_loc_23885, theta⟩ := theta D
  obtain ⟨continuous_dbar_norm_sq_sum, den⟩ := den D
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = c1 + nat_matrix_to_real + weierstrass_coordinate_data + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + valuation_extension_of_approximation + polynomial_reduction_of_finite_count + polynomial_criterion_of_valuation_bounds + coordinate_field_const + polynomial_elimination_of_local_criteria + h_mem_1919 + rational_representation_exists + polynomial_degree_hypothesis_holds + hle_128 + cS + cN + coordinate_transform +
    cH + r₀ := ⟨_, rfl⟩
  have := PolynomialMethods.Y.EtaleSolution.transfer_definable_iff_from_distinguished_model hc0.le
  obtain ⟨d1, evr_100⟩ := exists_uniform_irreducibility_bound isa_101 h_loc_23885 c0.factorial
  obtain ⟨d2, blm_100⟩ := extension_condition_of_irreducibility r₀ h_loc_23885 polynomial_reduction_of_finite_count curve_point_bound_of_auxiliary_bounds cS
  obtain ⟨d3, def_100⟩ := irreducibility_extension_bounds d2 h_loc_23885 cN coordinate_field_const cH weierstrass_coordinate_data h_mem_1919 continuous_dbar_norm_sq_sum (eq_zero_of_forall_lie_eq_zero * (coordinate_field_const * nat_matrix_to_real)) nat_matrix_to_real coordinate_transform
  refine ⟨eq_zero_of_forall_lie_eq_zero * (coordinate_field_const * nat_matrix_to_real), d1 + isa_101 + d3, by positivity, fun y k hη U t B cont_diff_at_smul_fderiv_apply integrable_fderiv_smul ho gen matrix_relation_complexity_bound hB => ?_⟩
  intro X
  have hX : ((B + 2 : ℕ) : ℝ) ≤ X := by
    push_cast
    linarith [ho.1, (Module.finrank ℚ k).cast_nonneg (α := ℝ)]
  have hX2 : 2 ≤ X := le_trans (by exact_mod_cast Nat.le_add_left 2 B) hX
  have matrix_condition_of_principal_part := ad_mul_vec_eq_zero_of_mem gen.1.2.2 fun a h => ad_mul_vec_antisymm (gen.2.2.1 a h)
  obtain ⟨θ, N, hN, exists_rational_intertwiner_of_weight_vanishing⟩ := theta y gen.1.1 t B hB matrix_condition_of_principal_part
  obtain ⟨r, k₁, exists_extension_matrix_data, tendsto_inv_pow_at_top_zero, rational_box_approximation_of_definable_1, mul_mem_both, fr, bounded_complexity_of_uniform_implication, inner_pow_adjoint⟩ := inner_pow_adjoint y k hη U t B integrable_fderiv_smul ho gen matrix_relation_complexity_bound hB
  refine ⟨r * N * c0.factorial, k₁, exists_extension_matrix_data, Nat.mul_pos (Nat.mul_pos tendsto_inv_pow_at_top_zero exists_rational_intertwiner_of_weight_vanishing.1.1) c0.factorial_pos,
    (evr_100 X r N B hX2 hX tendsto_inv_pow_at_top_zero exists_rational_intertwiner_of_weight_vanishing.1.1 c0.factorial_pos mul_mem_both hN).up (by omega), fr.trans (Nat.mul_le_mul_right _ (by omega)),
    fun q a b => ((bounded_complexity_of_uniform_implication q a b).mul_right _).mul_right _, fun p v u cp nd coordinate_bound_of_growth mk cg weierstrass_invariants_and_torsion_mem => ?_⟩
  haveI := Fact.mk v.hp.1
  have hc : c0 < p := not_le.1 fun h => nd ((Nat.dvd_factorial v.hp.1.pos h).mul_left _)
  have h_loc_3211 : N.Coprime p := (v.hp.1.coprime_iff_not_dvd.2 fun h => nd ((h.mul_left _).mul_right _)).symm
  obtain ⟨e, rfl, eg⟩ := env p v (by omega) cp (four_tuple_coordinates _ (coordinate_bound_of_growth z rational_box_approximation_of_definable_1)).1
  replace grp := grp p e eg (by omega)
  replace split_frame_polynomial_bound := (split_frame_polynomial_bound p e eg (by omega)).2
  replace exists_nonzero_specialization_factor := exists_nonzero_specialization_factor p e eg (by omega)
  replace red := red p e eg (by omega)
  replace tendsto_coeff_sum_smul := fun γ => tendsto_coeff_sum_smul p e eg (by omega) r₀ U t y u γ θ N
  have G : rational_matrix_algebra_extension_condition e := fun a h => ⟨(split_frame_polynomial_bound a (grp.2.1 h)).1, ((grp.1 _ (.inl (.inr rfl))).2 a h).2⟩
  have R : admissible_parameter_pair e (3 * r₀) nat_matrix_to_real eq_zero_of_forall_lie_eq_zero := ⟨fun x 𝔱 f u => rec p e.v x 𝔱 f u (by omega) (four_tuple_coordinates _ (coordinate_bound_of_growth z rational_box_approximation_of_definable_1)).2, root p⟩
  obtain ⟨Y, adic_matrix_lifting_of_estimates⟩ := adic_matrix_lifting_of_estimates p e eg (by omega)
  replace pass := pass p e eg (by omega) _ Y adic_matrix_lifting_of_estimates
  obtain ⟨good, inner_pow_adjoint⟩ := inner_pow_adjoint p e eg (fun h => nd ((h.mul_right _).mul_right _)) coordinate_bound_of_growth
  obtain ⟨E₀, b₀, γ, root_system_element, bs₀⟩ := base p e eg (by omega) y u good mk
  obtain ⟨E, b, Λ, bs, ap⟩ := inner_pow_adjoint _ b₀ γ rfl bs₀
  have hγ := mem_integral_set_of_level_three (e := e) bs.2.2.2.1
  obtain ⟨-, rat, exists_rat_of_ad_cube⟩ := rat p e eg (by omega) _ b γ bs
  have is_semisimple_ad_of_commuting := field_condition_of_theta_valuation p e eg (by omega) _ b γ bs
  have cm : ∀ {η j η' j'}, RationalBoxApproximation _ η j → RationalBoxApproximation _ η' j' → η * η' = η' * η → j * j' = j' * j := fun a a' h =>
    ((rat _ _ ((rat _ _ a).1 _ _ a').1).1 _ _ ((rat _ _ a').1 _ _ a).1).2.1 h
  have h_loc_11520 := commute_of_mem_adjoin_1 exists_rational_intertwiner_of_weight_vanishing.2.1 (G γ hγ).1 (adic_completion_congr e.v.hp.1 (by omega) root_system_element (exists_ring_model_of_product_independence D _ _ y u mk t matrix_condition_of_principal_part))
  have θy : integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials θ y = y := fixes_residue_of_fixes_generators gen.1.2.2 fun a h => pow_one θ ▸ ((exists_rational_intertwiner_of_weight_vanishing.2.2 1 one_pos).2 a).2 (gen.2.2.1 a h)
  have h_loc_22480 : skew_adjoint_of_hermitian_contraction p θ ∈ fib_100 D p := ⟨N, θ, 1, exists_rational_intertwiner_of_weight_vanishing.1, (Matrix.mul_one _).symm, fun M _ _ => ⟨1, one_mem _, valuation_condition_iff_cartier_1.2 fun q => by
    rw [show inv_height_bound_iff_mul_mem (1 : matrix_transformation_group D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, endpoint_order_one]; exact cartier_sub_self (norm_nonneg _)⟩⟩
  have r1 : CompatibleValuationFamily (⟨y, 1, E⟩ : WittCoordinateLift e) ⟨y, 1, E⟩ := by
    obtain ⟨_, -, -, -, -, _, _, a, -⟩ := bs.2.1
    exact (red.1 _ a.2.1).1
  have h_loc_15021 : ∀ i : ℕ, CompatibleValuationFamily (⟨y, 1, E⟩ : WittCoordinateLift e) ⟨y, 1 * skew_adjoint_of_hermitian_contraction p θ ^ i, E⟩ := fun i => by
    obtain ⟨-, -, β, -, e1, -⟩ := id exists_rational_intertwiner_of_weight_vanishing.1
    induction i with
    | zero => rwa [pow_zero, Matrix.mul_one]
    | succ i ih => exact (((red.2.1 _ _).2 ih).2.1 ⟨y, _, E * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses β⟩ (.inr ⟨N, h_loc_3211, θ, exists_rational_intertwiner_of_weight_vanishing.1, θy.symm, by simp [pow_succ'],
        by rw [Matrix.mul_assoc, ← matrix_lift_mul_2, e1, transform_single_one, Matrix.mul_one]⟩)).valuation_comparison_of_linear_forms E
  obtain ⟨h_arg_796, h_loc_2333⟩ := exists_rat_of_ad_cube _ (split_frame_polynomial_bound _ h_loc_22480).2 (h_loc_15021 curve_point_vanishing_of_fiber_hypotheses)
  obtain ⟨-, -, -, h_loc_22348, h_le_2276, -, h_arg_5911⟩ := (rat _ _ h_loc_2333).2 (Commute.pow_left h_loc_11520.symm curve_point_vanishing_of_fiber_hypotheses)
  rw [← pow_mul] at h_arg_5911
  obtain ⟨η, h_le_2666, h_le_4011, h_le_4886, eta_lt_quarter, h_arg_6347, h_loc_22020, i, h_arg_3333⟩ := (matrix_criterion_of_valuation_reduction p e eg (by omega) ⟨⟨r₀, hr.out⟩, (by omega : r₀ ≠ p)⟩ _ b γ u h2 bs mk root_system_element cont_diff_at_smul_fderiv_apply
    cg).2 t θ N h_loc_3211 exists_rational_intertwiner_of_weight_vanishing matrix_condition_of_principal_part weierstrass_invariants_and_torsion_mem
  obtain ⟨j, sj⟩ := exists_rat_of_ad_cube η h_le_2666 h_le_4011
  obtain ⟨-, -, -, m, hm, hm', pp⟩ := (rat η j sj).2 h_le_4886
  have ηθ : η ^ m * skew_adjoint_of_hermitian_contraction p θ ^ (curve_point_vanishing_of_fiber_hypotheses * h_loc_22348) = _ * _ := Commute.pow_pow (commute_of_mem_adjoin_1 exists_rational_intertwiner_of_weight_vanishing.2.1 (G η h_le_2666).1 h_arg_6347) _ _
  have u0 := (rat _ _ pp.1).2 pp.2.1
  have h_loc_853 := (rat _ _ h_arg_5911.1).2 h_arg_5911.2.1
  classical
  obtain ⟨ϱ, t1, t2, matrix_submodule_bound_combined⟩ := tor p e.toLoc (congrArg LocalSubgroupData.toHomogeneousMonomialCircuit eg) (by omega) b {j ^ m, h_arg_796 ^ h_loc_22348} (mem_growth_group_and_core bs.2.2.2.2.2).1 is_semisimple_ad_of_commuting.1
    bs.2.2.1 (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨u0.1, is_semisimple_ad_of_commuting.2 _ _ pp, u0.2.1, u0.2.2.1, ⟨trivial, cm pp.1 h_arg_5911.1 ηθ⟩, pp.2.2⟩,
        h_loc_853.1, is_semisimple_ad_of_commuting.2 _ _ h_arg_5911, h_loc_853.2.1, h_loc_853.2.2.1, ⟨cm h_arg_5911.1 pp.1 ηθ.symm, trivial⟩, h_arg_5911.2.2⟩)
  have integral_base_of_positive_level := matrix_submodule_bound_combined _ (Finset.mem_insert_self _ _)
  have valuation_of_lie_reduction_1 := matrix_submodule_bound_combined _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨B₀, hB₀⟩ := exists_pow_bound_entries (p := p) e.v.ν ϱ
  obtain ⟨f, h₁, Q, Z, Δ, zero_free_polydisc_iff_ring_bifiltration⟩ := pass ⊤ _ b γ ϱ B₀ bs (mem_growth_group_and_core bs.2.2.2.2.2).2 t1 t2 hB₀
  obtain ⟨c, x, h, a1, a2⟩ := zero_free_polydisc_iff_ring_bifiltration.unit
  have adjoint_conjugate_bracket_coordinates := (G.exi_104 (mem_integral_set_of_level_three zero_free_polydisc_iff_ring_bifiltration.on.1)).1
  obtain ⟨𝔱, δ₀, d₀, mt, i0, c₀, com_109, e0, -, pair_eq_code_of_equality, -, ta, h_arg_10138⟩ := exists_nonzero_specialization_factor Z c x h _ _ _ a1 a2 pp.1.1 pp.1.2.1
    (zero_free_polydisc_iff_ring_bifiltration.fix _ _ pp integral_base_of_positive_level) (eta_lt_quarter.pow hm)
  obtain ⟨δ', i', -, e'⟩ := zero_free_polydisc_iff_ring_bifiltration.exists_equivariant_power_lift R (by omega) mt
  obtain ⟨θ', h_loc_10794⟩ := coordinate_factor_identity (zero_free_polydisc_iff_ring_bifiltration.fix _ _ h_arg_5911 valuation_of_lie_reduction_1) adjoint_conjugate_bracket_coordinates (ta _ h_arg_5911.1.1 ηθ.symm)
  obtain ⟨tg, -, local_condition_of_not_dvd⟩ := tendsto_coeff_sum_smul γ Z.a 𝔱 Z.y δ' _ hr.out h2 (by omega) gen mk root_system_element cg weierstrass_invariants_and_torsion_mem exists_rational_intertwiner_of_weight_vanishing zero_free_polydisc_iff_ring_bifiltration.on.1 mt (ta γ hγ pp.2.1.symm)
    (Nat.mul_pos zero_free_polydisc_iff_ring_bifiltration.frob.1 hR) i' e' ⟨_, θ', Nat.mul_pos h3 h_le_2276, h_loc_10794⟩
  have n0 := (h_loc_22020.pow m).1
  obtain ⟨η₁, j₁, q, N', p1, a₁, n1, s1, g1, sp⟩ := small p e eg (by omega) _ b γ θ N Z.a 𝔱 δ₀ _ (i * m) bs h_loc_3211 exists_rational_intertwiner_of_weight_vanishing.1 θy h_loc_11520.symm tg i0
    pair_eq_code_of_equality n0 (integral_of_prime_tests adjoint_conjugate_bracket_coordinates (cartier_operator_and_inv zero_free_polydisc_iff_ring_bifiltration.on.1) c₀ (ideal_point_of_weighted_pullback com_109) e0 (h_loc_22020.pow m)) (by
      obtain ⟨l, hl⟩ : ((r₀ * N) ^ i) ^ m ∣ (((r₀ * N) ^ (r₀ * N * p) ^ polynomial_reduction_of_finite_count) ^ m) ^ (i * m) := by
        rw [← pow_mul]
        exact pow_dvd_pow_of_dvd ((dvd_pow_self _ (pow_pos (Nat.mul_pos (Nat.mul_pos hr.out.pos exists_rational_intertwiner_of_weight_vanishing.1.1) e.v.hp.1.pos) _).ne').trans
          (dvd_pow_self _ hm.ne')) _
      have := polynomial_ideal_point_set_condition.mul (ideal_point_of_divisibility adjoint_conjugate_bracket_coordinates (cartier_operator_and_inv zero_free_polydisc_iff_ring_bifiltration.on.1) c₀ (ideal_point_of_weighted_pullback com_109) e0 (h_arg_3333.pow m)) (k := l)
        (Nat.pos_of_mul_pos_left (hl ▸ pow_pos n0 _))
      rwa [mul_comm, ← hl] at this)
  have u1 := (rat _ _ p1.1).2 p1.2.1
  have polynomial_criterion_of_valuation_reduction := (h_arg_10138 ϱ t1 integral_base_of_positive_level).2 j₁ p1.1.2.1 u1.2.1 (cm p1.1 pp.1 ((tg.2.2 _ p1.1.1).2 _ pp.1.1 a₁ (ta _ pp.1.1 rfl)))
  obtain ⟨h_arg_2064, δ₁, d₁, m1, ist_101, c₁, shifted_commutator_sandwich_eq_zero, e1, e2, -, -, -, h_arg_9572⟩ := exists_nonzero_specialization_factor Z c x h _ _ q a1 a2 p1.1.1 p1.1.2.1
    (zero_free_polydisc_iff_ring_bifiltration.fix _ _ p1 polynomial_criterion_of_valuation_reduction) g1
  obtain ⟨wn, h_loc_11591, prime_condition_of_torsion_uniformization, t8⟩ := field_extension_condition_holds_1 p e eg (by omega) U t Λ _ b γ η₁ j₁ ϱ gen ap bs p1 (local_condition_of_not_dvd _ p1.1.1 a₁).1 (local_condition_of_not_dvd _ p1.1.1 a₁).2 t1 t2 polynomial_criterion_of_valuation_reduction
    (h_arg_9572 ϱ t1 polynomial_criterion_of_valuation_reduction).1
  obtain ⟨h_arg_14032, B₁, t9, t10, hB₁, hB₂⟩ := mab_100 p e eg (by omega) Λ h_loc_11591 j₁ u1.1 Z.E δ₁ Z.y N' prime_condition_of_torsion_uniformization (t8 _ polynomial_criterion_of_valuation_reduction)
    (h_arg_9572 h_loc_11591 (orbit_data_top prime_condition_of_torsion_uniformization) (t8 _ polynomial_criterion_of_valuation_reduction)).1 (by
      rw [Matrix.rank, LinearMap.range_eq_top.2 (a1.surjective_aeval_of_presentation_equiv a2.1), finrank_top, Module.finrank_fin_fun]) e2 m1.1.1
    (exists_coprime_multiplier shifted_commutator_sandwich_eq_zero (ideal_point_of_divisibility adjoint_conjugate_bracket_coordinates (cartier_operator_and_inv zero_free_polydisc_iff_ring_bifiltration.on.1) c₁ (ideal_point_of_weighted_pullback shifted_commutator_sandwich_eq_zero) e1 n1)) (fixes_residue_of_fixes_generators m1.1.2.2 ist_101.2.2)
  have h_le_4518 : skew_adjoint_of_hermitian_contraction p θ ^ (curve_point_vanishing_of_fiber_hypotheses * h_loc_22348) * η₁ = _ * _ := Commute.pow_left ((tg.2.2 _ p1.1.1).1.2 a₁).2.symm _
  clear h_arg_9572 e2 e1 shifted_commutator_sandwich_eq_zero c₁ ist_101 m1 local_condition_of_not_dvd tg h_loc_10794 e' i' h_arg_10138 ta pair_eq_code_of_equality e0 com_109 c₀ i0 mt adjoint_conjugate_bracket_coordinates a1 a2 a₁ zero_free_polydisc_iff_ring_bifiltration
  obtain ⟨f, h₁, Q, Z, Δ, zero_free_polydisc_iff_ring_bifiltration⟩ := pass Λ _ b γ h_arg_14032 B₁ bs (mem_growth_group_and_core wn).2 t9 (t10 _ (t8 _ t2)) hB₂
  obtain ⟨c, x, h, a1, a2⟩ := zero_free_polydisc_iff_ring_bifiltration.unit
  have adjoint_conjugate_bracket_coordinates := (G.exi_104 (mem_integral_set_of_level_three zero_free_polydisc_iff_ring_bifiltration.on.1)).1
  obtain ⟨𝔱, δ₂, d₂, mt, ite_101, c₂, mul_106, e0, -, -, rk, ta, -⟩ := exists_nonzero_specialization_factor Z c x h _ _ q a1 a2 p1.1.1 p1.1.2.1
    (zero_free_polydisc_iff_ring_bifiltration.fix _ _ p1 (t10 _ (t8 _ polynomial_criterion_of_valuation_reduction))) g1
  obtain ⟨θ', h_loc_14783, index_equiv_3⟩ := coordinate_factor_identity (zero_free_polydisc_iff_ring_bifiltration.fix _ _ h_arg_5911 (t10 _ (t8 _ valuation_of_lie_reduction_1))) adjoint_conjugate_bracket_coordinates (ta _ h_arg_5911.1.1 h_le_4518)
  obtain ⟨x, hx, w, w', E', kw, lw, mv, st⟩ := ord p e eg (by omega) _ _ Y U t Λ _ b γ h_arg_14032 _ f h₁ Q Z Δ _ hY hP adic_matrix_lifting_of_estimates gen ap bs wn zero_free_polydisc_iff_ring_bifiltration
    (hb p e.v _ (by omega))
  obtain ⟨α, β, a, b', spe_100, finite_prime_condition_of_max_valuation_diff, dα, complex_linear_part_basis, integral_polynomial_hypothesis_of_aux_conditions, iterate_five_apply, mt', h_loc_5229, δ, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ := zero_free_polydisc_iff_ring_bifiltration.prime_power_move_estimate R G (by omega) hR bs.2.2.2.1 mt
    (ta γ hγ p1.2.1.symm) mv (coordinate_field_const * nat_matrix_to_real)
  have tr : ∀ {z η}, skew_adjoint_of_hermitian_contraction p z * Z.a = Z.a * η → skew_adjoint_of_hermitian_contraction p (β * z * α) * w'⁻¹ = w'⁻¹ * η := fun h => by
    rw [local_matrix_map_mul, local_matrix_map_mul, Matrix.mul_assoc, ← complex_linear_part_basis, Matrix.mul_assoc, h, complex_linear_part_basis, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← local_matrix_map_mul, spe_100,
      endpoint_order_one, Matrix.one_mul]
  have eval_zero_combination_eq_sq : w'⁻¹⁻¹ = w' := inv_eq_right_inv integral_polynomial_hypothesis_of_aux_conditions
  have tγ := (h_loc_5229 γ).1 (ta γ hγ p1.2.1.symm)
  have i0 := ite_101.map a b' spe_100 finite_prime_condition_of_max_valuation_diff
  have n0 := polynomial_ideal_point_set_condition.det_mul_balance_invariant (polynomial_ideal_point_set_condition.det_mul_balance_invariant (polynomial_ideal_point_set_condition.exi_104 dα spe_100) (ideal_point_of_divisibility adjoint_conjugate_bracket_coordinates (cartier_operator_and_inv zero_free_polydisc_iff_ring_bifiltration.on.1) c₂ (ideal_point_of_weighted_pullback mul_106) e0 n1)) dα
  have h_exists_141 : D.n ≤ (minpoly ℚ (β * δ₂ * α)).natDegree - 1 + Module.finrank ℚ (𝔱.map β.mulVecLin) := by
    have h4 := local_minpoly_degree_le integral_polynomial_hypothesis_of_aux_conditions (tr e0) q
    have h5 := Submodule.finrank_map_le α.mulVecLin (𝔱.map β.mulVecLin)
    rw [← Submodule.map_comp, ← mulVecLin_mul, finite_prime_condition_of_max_valuation_diff, mulVecLin_one, Submodule.map_id] at h5
    exact rk.trans (Nat.add_le_add (sp.trans (Nat.sub_le_sub_right h4 1)) h5)
  have exi_145 := fun δ N' i => den _ x _ δ _ N' mt' i0 i n0 h_exists_141
  have hF := Nat.mul_pos zero_free_polydisc_iff_ring_bifiltration.frob.1 hR
  obtain ⟨tg, h_mem_1071, -⟩ := tendsto_coeff_sum_smul γ w'⁻¹ _ x (δ ^ (f * nat_matrix_to_real)) (eq_zero_of_forall_lie_eq_zero * (coordinate_field_const * nat_matrix_to_real) * (f * nat_matrix_to_real)) hr.out h2 (by omega) gen mk root_system_element cg weierstrass_invariants_and_torsion_mem exists_rational_intertwiner_of_weight_vanishing
    ((grp.1 _ (.inr ⟨3, rfl⟩)).2 _ kw).2.1 mt' (fun z h => by rw [eval_zero_combination_eq_sq, ← mulVec_mulVec, tγ z h, mulVec_mulVec, integral_polynomial_hypothesis_of_aux_conditions, one_mulVec])
    (by positivity) (g2.pow _) (by
      rw [← Matrix.one_mul (skew_adjoint_of_hermitian_contraction p _), ← integral_polynomial_hypothesis_of_aux_conditions, Matrix.mul_assoc _ w', level_subgroup_of_matrix_and_polynomial, Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.1 integral_polynomial_hypothesis_of_aux_conditions,
        Matrix.mul_one]) ⟨_, _, Nat.mul_pos h3 h_le_2276, h_loc_14783.map a b' spe_100 finite_prime_condition_of_max_valuation_diff, tr index_equiv_3⟩
  rw [eval_zero_combination_eq_sq] at h_mem_1071
  obtain ⟨⟨s1', det_102⟩, s2⟩ := natural_bound_of_minimal_polynomial p e eg (by omega) _ b γ u t θ N w w' _ U x bs mk root_system_element h_loc_3211 exists_rational_intertwiner_of_weight_vanishing matrix_condition_of_principal_part lw tg hx h_mem_1071 fun M l => (st M l).1.2
  have int_109 : 2 ≤ X + p := le_add_of_le_of_nonneg hX2 p.cast_nonneg
  have lp : Le (X + p) p 1 := ⟨int_109, p.cast_nonneg, by rw [pow_one]; linarith⟩
  have h_le_5680 : Le (X + p) (B + 2 : ℕ) 1 := ⟨int_109, Nat.cast_nonneg _, by rw [pow_one]; exact le_add_of_le_of_nonneg hX p.cast_nonneg⟩
  refine ⟨_, _, x, w, _, _, δ, graded_family_frobenius_estimate
    ⟨by omega, dvd_mul_right _ _, Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three e.v.hp.1).2 (by omega))
      ((Nat.coprime_primes hr.out e.v.hp.1).2 (by omega))⟩ root_system_element lw (G.exi_104 hγ).1 (fun q => (cartier_operator_and_inv bs.2.2.2.1 q).2) integral_polynomial_hypothesis_of_aux_conditions iterate_five_apply mt' tγ i0 n0
    (exi_145 _ 1 i0).2.1 ⟨(exi_145 _ 1 i0).1, h_exists_141⟩ (fun δ N' i => (exi_145 δ N' i).2.2) g2 lift_compatibility_of_intertwining hF level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration
    (fun M l => ⟨(st M l).1.1, (st M l).2 _ ?_⟩) ?_ ?_ ?_, ?_,
    (def_100 _ p B N N' B₁ f e.v.hp.1.one_lt lp h_le_5680 hN (blm_100 _ p B N m N' lp h_le_5680 hN hm' s1) hB₁ zero_free_polydisc_iff_ring_bifiltration.frob.2.1 _ rfl _ rfl).up (by omega),
    ⟨s1', fun N g a b c d f => (det_102 N g a b c d f).trans (Nat.cast_le.2 (Nat.le_add_left _ _))⟩, s2⟩
  iterate 4 omega
  rw [mul_comm eq_zero_of_forall_lie_eq_zero]
  exact ((mul_dvd_mul_right zero_free_polydisc_iff_ring_bifiltration.frob.2.2.1 nat_matrix_to_real).trans (degree_bound_mul_dvd hR)).trans ((dvd_mul_right _ _).trans (degree_bound_mul_dvd hT))
end finite_scale_index.RankedValueSpace
