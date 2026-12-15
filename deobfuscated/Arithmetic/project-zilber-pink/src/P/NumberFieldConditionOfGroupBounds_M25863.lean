import P.ExistsBoundedReductionOfLocalBounds_M77307
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ExistsWitnessOfSmallValuationRadius_M91968
import P.ValuationBoundOfCoefficients_M35107
import P.UniformPowerMemTransformSet_M28889
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation
open IsNilpotent (exp)
section
variable {n : ℕ} {F : Type} [NormedField F] [IsUltrametricDist F] {r s : ℝ} {A B : transform_compatible n F}
end
section
variable {p n : ℕ}
variable {D : IsHypersurfacePresentation} [Fact p.Prime]
end
theorem number_field_condition_of_group_bounds (grp : integral_prime_condition) (split_frame_polynomial_bound : uniform_power_mem_transform_set) (red : prime_integral_condition) (rat : siegel_generator_step_condition) (exists_fiber_sum_ge_div : large_family_commuting_pair_witness) : relation_witness_locus_of_mapped_gamma := fun D C g complexity_select_option => by
  obtain ⟨c1, h1, grp⟩ := grp D C g complexity_select_option
  obtain ⟨c2, -, split_frame_polynomial_bound⟩ := split_frame_polynomial_bound D C g complexity_select_option
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, red⟩ := red D C g complexity_select_option
  obtain ⟨integer_ring_criterion_of_saturation, -, rat⟩ := rat D C g complexity_select_option
  obtain ⟨curve_point_bound_of_auxiliary_bounds, -, exists_fiber_sum_ge_div⟩ := exists_fiber_sum_ge_div D C g complexity_select_option
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + 3, by omega, fun p _ e eg hc P b γ bs q => by_contra fun exists_bezout_on_zero_locus => ?_⟩
  obtain ⟨-, sub, -, -, tau⟩ := grp p e eg (by omega)
  replace split_frame_polynomial_bound := fun a h => product_field_automorphism_of_transform ((split_frame_polynomial_bound p e eg (by omega)).2 a h).1 q
  have projection_eq_of_bracket_eq_zero : 3 < p := by omega
  have h_loc_13039 := bs.2.2.2.1
  have u : (scaled_mul_mem_filtration D.L ℚ).det ≠ 0 := L.killing_det_ne_zero D.mem
  obtain ⟨s, z, h, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, padic_value_prime_zpow, e1, shifted_commutator_sandwich_eq_zero, mul_106, tensor_valuation_bound, coordinate_ratio_bound, -⟩ := exists_ad_weight_two_nilpotent_pair u (split_frame_polynomial_bound γ h_loc_13039.1)
  obtain ⟨τ, h_le_5033, h_le_3396, h_loc_2636⟩ := tau q h derivation_coordinate_eq_sum
  obtain ⟨ist_101, h_arg_8935⟩ := K.fiber_mul_inv_and_mem projection_eq_of_bracket_eq_zero (sub h_le_5033)
  have ite_101 : ∀ j : ℕ, τ ^ j * τ⁻¹ ^ j = 1 := fun j => by
    rw [← (show Commute τ τ⁻¹ from ist_101.trans (mul_eq_one_comm.1 ist_101).symm).mul_pow, ist_101, one_pow]
  have ite_102 : ∀ j : ℕ, γ ^ j * γ⁻¹ ^ j = 1 := fun j => by
    rw [← (show Commute γ γ⁻¹ from (K.mul_inv_of_mem_fiber projection_eq_of_bracket_eq_zero h_loc_13039.1).trans (K.inv_mul_of_mem_fiber projection_eq_of_bracket_eq_zero h_loc_13039.1).symm).mul_pow, K.mul_inv_of_mem_fiber projection_eq_of_bracket_eq_zero h_loc_13039.1, one_pow]
  obtain ⟨l, analytic_at_of_local_condition, l1, h_arg_14365⟩ : ∃ l : ℚ_[q.1.1], l ≠ 0 ∧ ‖l‖ < 1 ∧ eval_polynomial_substitution q τ *ᵥ z = l • z := by
    have h0 : (q.1.1 : ℚ_[q.1.1]) ≠ 0 := Nat.cast_ne_zero.2 q.1.2.ne_zero
    exact ⟨_, zpow_ne_zero _ h0, (norm_zpow _ _).trans_lt (zpow_lt_one₀ (norm_pos_iff.2 h0) Padic.norm_p_lt_one (by omega)),
      h_loc_2636 z 2 (by exact_mod_cast deriv_eq_sub_base_value)⟩
  have h_loc_11569 : ∀ j : ℕ, eval_polynomial_substitution q (τ ^ j) *ᵥ z = l ^ j • z := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, map_mul, ← mulVec_mulVec, h_arg_14365, mulVec_smul, ih, smul_smul, pow_succ']
  have h_loc_1649 : Commute (eval_polynomial_substitution q τ) s := matrix_ext_on_ad_eigenspaces derivation_coordinate_eq_sum fun i x a => by
    have : ad D.L _ h *ᵥ s *ᵥ x = (i : ℚ_[q.1.1]) • s *ᵥ x := by rw [mulVec_mulVec, ← shifted_commutator_sandwich_eq_zero.eq, ← mulVec_mulVec, a, mulVec_smul]
    rw [← mulVec_mulVec, ← mulVec_mulVec, show eval_polynomial_substitution q τ *ᵥ x = _ from h_loc_2636 x i a, show eval_polynomial_substitution q τ *ᵥ s *ᵥ x = _ from h_loc_2636 _ i this,
      mulVec_smul]
  have exists_minor_with_bounded_coordinates_1 : ∀ t t' : ℚ_[q.1.1], exp (t • ad D.L _ z) * exp (t' • ad D.L _ z) = exp ((t + t') • ad D.L _ z) := fun t t' => by
    rw [add_smul, IsNilpotent.exp_add_of_commute (((Commute.refl _).smul_left t).smul_right t') (padic_value_prime_zpow.smul t) (padic_value_prime_zpow.smul t')]
  have log_product_ratio_le_matrix_bound : ∀ k : ℕ, eval_polynomial_substitution q (γ ^ k) = s ^ k * exp ((k : ℚ_[q.1.1]) • ad D.L _ z) := fun k => by
    rw [map_pow, e1, (growth_subalgebra.coordinate_relation_set.exp_commutes_of_commutes mul_106).mul_pow]
    congr 1
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, ← exists_minor_with_bounded_coordinates_1, one_smul]
  have sum_finite_place_le_height : ∀ j k : ℕ, eval_polynomial_substitution q (τ ^ j * γ ^ k * τ⁻¹ ^ j) = eval_polynomial_substitution q (γ ^ k) * exp ((k * l ^ j - k) • ad D.L _ z) := fun j k => by
    have : eval_polynomial_substitution q (τ ^ j) * exp ((k : ℚ_[q.1.1]) • ad D.L _ z) = exp ((k * l ^ j) • ad D.L _ z) * eval_polynomial_substitution q (τ ^ j) :=
      PolynomialMatrices_3.map_aeval_eq_aeval_map_of_compatible (by rw [Matrix.mul_smul, (split_frame_polynomial_bound _ (pow_mem_fiber_index (sub h_le_5033) j)).2, h_loc_11569, L.ad_smul_of_comm_ring, mul_smul, Matrix.smul_mul (k : ℚ_[q.1.1])])
        (padic_value_prime_zpow.smul _) (padic_value_prime_zpow.smul _)
    rw [map_mul, map_mul, log_product_ratio_le_matrix_bound, ← Matrix.mul_assoc, show eval_polynomial_substitution q (τ ^ j) * s ^ k = s ^ k * eval_polynomial_substitution q (τ ^ j) from
      map_pow (eval_polynomial_substitution q) τ j ▸ (h_loc_1649.pow_pow j k).eq, Matrix.mul_assoc (s ^ k), this, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, ite_101,
      map_one, Matrix.mul_one, Matrix.mul_assoc, exists_minor_with_bounded_coordinates_1, add_sub_cancel]
  obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := exp_mul_geometric_le padic_value_prime_zpow
  obtain ⟨m, hm⟩ := small q.1.1 r
  have exi_145 : ∀ j k : ℕ, matrix_level_condition (q.1.1 ^ m) (τ ^ j * γ ^ k * τ⁻¹ ^ j) := fun j k => by
    have e2 : τ ^ j * γ ^ k * τ⁻¹ ^ j * (τ ^ j * γ⁻¹ ^ k * τ⁻¹ ^ j) = 1 :=
      (map_mul (exists_alg_equiv_of_fixed_values (ite_101 j) (mul_eq_one_comm.1 (ite_101 j))) _ _).symm.trans (by rw [ite_102, map_one])
    refine matrix_level_of_local_divisibility (pow_pos q.1.2.pos m) e2 fun q' => ?_
    have evr_100 := cartier_iff_substitution_radius.1 ((cartier_operator_and_inv h_loc_13039 q').1.pow k)
    have blm_100 := cartier_iff_substitution_radius.1 ((cartier_operator_and_inv h_loc_13039 q').2.pow k)
    by_cases a : q' = q
    · subst a
      have t1 : ‖(k * l ^ j - k : ℚ_[q'.1.1])‖ ≤ 1 := (norm_sub_le_of_ultrametric _ _).trans (max_le
        ((norm_mul _ _).trans_le (mul_le_one₀ (padic_inv_norm_le_of_dvd _ k) (norm_nonneg _) ((norm_pow _ _).trans_le
          (pow_le_one₀ (norm_nonneg _) l1.le)))) (padic_inv_norm_le_of_dvd _ k))
      have spe_100 := congrArg (eval_polynomial_substitution q') e2
      rw [map_mul, map_one, sum_finite_place_le_height] at spe_100
      rw [sum_finite_place_le_height, ← left_inv_eq_right_inv (b := exp (-(k * l ^ j - k) • ad D.L _ z) * eval_polynomial_substitution q' (γ⁻¹ ^ k)) (by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (eval_polynomial_substitution q' _), ← map_mul, mul_eq_one_comm.1 (ite_102 k), map_one, Matrix.one_mul, exists_minor_with_bounded_coordinates_1,
          neg_add_cancel, zero_smul, IsNilpotent.exp_zero]) spe_100]
      exact ⟨fun a b => ((evr_100.mul (hr _ t1) one_pos.le tendsto_inv_pow_at_top_zero).smul _ a b).trans (by rwa [one_mul]),
        fun a b => (((hr _ ((norm_neg _).trans_le t1)).mul blm_100 tendsto_inv_pow_at_top_zero one_pos.le).smul _ a b).trans (by rwa [mul_one])⟩
    · have t1 : eval_polynomial_substitution q' τ = 1 := h_le_3396 q' a
      have t2 : eval_polynomial_substitution q' τ⁻¹ = 1 := by rw [← Matrix.one_mul (eval_polynomial_substitution q' _), ← t1, ← map_mul, ist_101, map_one, t1]
      simp only [map_mul, map_pow (eval_polynomial_substitution q') τ, map_pow (eval_polynomial_substitution q') τ⁻¹, t1, t2, one_pow, Matrix.one_mul, Matrix.mul_one]
      exact ⟨matrix_radius_nat_smul evr_100 _, matrix_radius_nat_smul blm_100 _⟩
  obtain ⟨B, exists_fiber_sum_ge_div⟩ := exists_fiber_sum_ge_div p e eg (by omega) (q.1.1 ^ m) 3 1
  obtain ⟨i, -, j, -, ne, κ, h_mem_1338, h_le_2666, h_le_4011, -⟩ := exists_fiber_sum_ge_div γ 1 ℕ (Finset.range (B + 1)) (fun _ => P) (fun j => τ⁻¹ ^ j)
    ⟨three_pos, dvd_rfl, K.curve_point_vanishing_of_fiber_hypotheses projection_eq_of_bracket_eq_zero⟩ (by simp) (K.fiber_mem_of_subspace_divisor K.one_add_sqrt_le_two) fun i _ => ⟨(rat p e eg (by omega) P b γ bs).1,
      by rw [witt_lift_one_apply]; exact ((red p e eg (by omega)).1 P bs.projective_chart_valuation_estimate).1, pow_mem_fiber_index h_arg_8935 i, fun k => by rw [inv_eq_left_inv (ite_101 i)]; exact exi_145 i k,
      by rw [inv_eq_left_inv (ite_101 i), Matrix.mul_one, ite_101]; exact level_one_of_subgroup_mem projection_eq_of_bracket_eq_zero K.one_mem_matrix_set⟩
  have f := congrArg (fun x => ‖eval_polynomial_substitution q (τ ^ i) *ᵥ x‖) (fixed_of_padic_approximation u (split_frame_polynomial_bound _ (sub h_le_2666)) (coordinate_ratio_bound _ (Commute.map h_le_4011 (eval_polynomial_substitution q))))
  simp only [inv_eq_left_inv (ite_101 j)] at f
  rw [mulVec_mulVec, ← map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ite_101, Matrix.one_mul, map_mul, ← mulVec_mulVec,
    matrix_radius_condition.symplectic_similitude_product_transport (cartier_iff_substitution_radius.1 (cartier_operator_and_inv h_mem_1338 q).1) (cartier_iff_substitution_radius.1 (cartier_operator_and_inv h_mem_1338 q).2) (by rw [← map_mul, K.inv_mul_of_mem_fiber projection_eq_of_bracket_eq_zero h_mem_1338.1, map_one]), h_loc_11569, h_loc_11569, norm_smul,
    norm_smul, norm_pow, norm_pow] at f
  exact ne (pow_right_injective₀ (norm_pos_iff.2 analytic_at_of_local_condition) l1.ne (mul_right_cancel₀ (norm_ne_zero_iff.2 (mt tensor_valuation_bound exists_bezout_on_zero_locus)) f)).symm
section
variable {p : ℕ} {e : Loc p} {b h : transform_compatible e.s.N e.K}
end
theorem number_field_condition_of_adic_lifting (para : fixed_matrix_coefficient_condition) (adic_matrix_lifting_of_estimates : exists_level_correspondence_lifting) (grp : integral_prime_condition) (red : prime_integral_condition) (integral_prime_property_1 : prime_integrality_condition) (integral_prime_of_group_and_rationality : level_correspondence_transport_by_sigma_pow) (rat : siegel_generator_step_condition) (exists_fiber_sum_ge_div : prime_integrality_condition_3) : relation_witness_locus_of_parametrization :=
    fun D C g complexity_select_option => by
  obtain ⟨c0, -, para⟩ := para g.toHomogeneousMonomialCircuit
  obtain ⟨c1, -, grp⟩ := grp D C g complexity_select_option
  obtain ⟨c2, -, red⟩ := red D C g complexity_select_option
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, integral_prime_property_1⟩ := integral_prime_property_1 D C g complexity_select_option
  obtain ⟨integer_ring_criterion_of_saturation, -, integral_prime_of_group_and_rationality⟩ := integral_prime_of_group_and_rationality D C g complexity_select_option
  obtain ⟨curve_point_bound_of_auxiliary_bounds, -, rat⟩ := rat D C g complexity_select_option
  obtain ⟨valuation_extension_of_approximation, -, exists_fiber_sum_ge_div⟩ := exists_fiber_sum_ge_div D C g complexity_select_option
  obtain ⟨polynomial_reduction_of_finite_count, -, adic_matrix_lifting_of_estimates⟩ := adic_matrix_lifting_of_estimates D C g complexity_select_option
  refine ⟨c0 + c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + valuation_extension_of_approximation + polynomial_reduction_of_finite_count + 3, by omega, fun p _ e eg hc P b γ bs => ?_⟩
  obtain ⟨gp, sub, exi_145, -⟩ := grp p e eg (by omega)
  have gi := gp _ (.inl (.inr rfl))
  obtain ⟨-, r2, -⟩ := red p e eg (by omega)
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := integral_prime_property_1 p e eg (by omega)
  obtain ⟨Y, adic_matrix_lifting_of_estimates⟩ := adic_matrix_lifting_of_estimates p e eg (by omega)
  replace rat := (rat p e eg (by omega) P b γ bs).2.1
  replace integral_prime_of_group_and_rationality := integral_prime_of_group_and_rationality p e eg (by omega) 1
  rw [pow_one, pow_one] at integral_prime_of_group_and_rationality
  obtain ⟨-, ⟨h₀, -, -, -, m0⟩, σb, h_loc_13039, exists_alg_equiv_of_fixed_values, wn⟩ := bs
  have projection_eq_of_bracket_eq_zero : 3 < p := by omega
  have σ := e.hH.1
  have hγ := mem_integral_set_of_level_three (e := e) h_loc_13039
  have auxiliary_polynomial_substitution_1 : ∀ {P Q : WittCoordinateLift e}, rational_matrix_point_condition P Q → rational_matrix_point_condition Q P := fun a => (n1 _ _ a).1
  have tr : ∀ {P Q T : WittCoordinateLift e}, rational_matrix_point_condition P Q → rational_matrix_point_condition Q T → rational_matrix_point_condition P T := fun a b => (n1 _ _ a).2.1 _ (.inl b)
  have hk : ∀ {P Q : WittCoordinateLift e} {η}, η ∈ e.eventual_transform_set → rational_matrix_point_condition P Q → rational_matrix_point_condition (P.exists_congruent_factor η) (Q.exists_congruent_factor η) := fun m a => (n1 _ _ a).2.2.1 _ m
  have fr : ∀ {P Q : WittCoordinateLift e} g, rational_matrix_point_condition P Q → rational_matrix_point_condition (P.exists_fraction_of_adjoin_eq g) (Q.exists_fraction_of_adjoin_eq g) := fun g a => (n1 _ _ a).2.2.2.1 g
  suffices ∀ η j, RationalBoxApproximation P η j → η * γ = γ * η → ∀ x, x = b ∨ x = j → rel_101 x from
    ⟨this 1 1 ⟨gi.1, one_mem _, by rw [witt_lift_one_apply, fraction_at_one_eq_self]; exact (power_growth_estimate_of_le_pow _ _ _ m0).1⟩ (by simp) b (.inl rfl),
      fun η j pp => this η j pp.1 pp.2.1 j (.inr rfl)⟩
  intro η j s k x hx
  obtain ⟨valuation_eval_hom_1, h_loc_6749, analytic_bound_of_sum, -⟩ := (rat η j s).2 k
  have complex_of_rooted_direction_system : ∀ g, Commute g b → Commute g j → Commute g x := fun g a a' => hx.elim (· ▸ a) (· ▸ a')
  have uniform_arithmetic_bounds := complex_of_rooted_direction_system b (.refl b) analytic_bound_of_sum.symm
  by_contra exists_bezout_on_zero_locus
  obtain ⟨h, hh⟩ := para p e.toLoc (congrArg LocalSubgroupData.toHomogeneousMonomialCircuit eg) (by omega) x b j (hx.elim (· ▸ (mem_growth_group_and_core wn).1) (· ▸ s.2.1))
    (hx.elim (· ▸ σb) (· ▸ h_loc_6749)) σb h_loc_6749 uniform_arithmetic_bounds (complex_of_rooted_direction_system j analytic_bound_of_sum (.refl j)) (mem_growth_group_and_core wn).2 valuation_eval_hom_1 exists_bezout_on_zero_locus
  choose N hN using fun i => exists_polynomial_expression_bound (h₀⁻¹ * h i)
  choose Q y using fun i => adic_matrix_lifting_of_estimates.ex (N i) P h₀ b (h i) m0 (hh i).2.1 (hN i)
  choose h' minpoly_eq_of_monic_irreducible s1 using fun i => adic_matrix_lifting_of_estimates.mk' _ _ _ _ _ _ m0 (y i)
  choose Q' cartier_operator_of_perfect_field using fun i => (minpoly_eq_of_monic_irreducible i).2.elim fun _ a => a.elim fun _ a => (integral_prime_of_group_and_rationality (Q i)).1 _ _ _ a.1
  have fx : ∀ i, rational_matrix_point_condition (Q' i) ((Q i).exists_congruent_factor γ) := fun i => adic_matrix_lifting_of_estimates.uniq _ _ _ _ _ _ _ (adic_matrix_lifting_of_estimates.exists_alg_equiv_of_fixed_values _ _ _ _ _ _ (y i) exists_alg_equiv_of_fixed_values (cartier_operator_of_perfect_field i))
    (adic_matrix_lifting_of_estimates.hk _ _ _ _ γ hγ (y i)) (hk hγ (power_growth_estimate_of_le_pow _ _ _ m0).1) ⟨1, one_mem _, by rw [(hh i).1, Matrix.mul_one]⟩
  have st : ∀ i, rational_matrix_point_condition ((Q i).exists_congruent_factor η) ((Q i).exists_fraction_of_adjoin_eq j) := fun i => adic_matrix_lifting_of_estimates.uniq _ _ _ _ _ _ _ (adic_matrix_lifting_of_estimates.hk _ _ _ _ η s.1 (y i))
    (adic_matrix_lifting_of_estimates.fr _ _ _ _ j s.2.1 (y i)) s.2.2 (hh i).2.2.1
  have finite_of_separating_valuations : ∀ i, complex_line_coefficient (Q i) γ := fun i => by
    obtain ⟨_, _, _, _, -, -, -, y', u, u', E, m, l, q⟩ := cartier_operator_of_perfect_field i
    exact ⟨h_loc_13039.1, y', u, u', E, m, l, ((r2 _ _).2 (((r2 _ _).2 ((r2 _ _).2 (fx i).1).1).2.1 _ (.inr ((r2 _ _).1 q)))).1⟩
  obtain ⟨M, hM⟩ := (exi_145 η (sub s.1)).1
  obtain ⟨i, -, i', -, ne, κ, -, h_mem_1338, h_le_5430, h_le_157, h_le_6351⟩ := exists_fiber_sum_ge_div p e eg (by omega) 3 M γ η ℕ (Finset.range ((3 * M * p) ^ valuation_extension_of_approximation + 1)) Q
    (fun _ => 1) ⟨three_pos, dvd_rfl, K.curve_point_vanishing_of_fiber_hypotheses projection_eq_of_bracket_eq_zero⟩ (by simp) (sub s.1) fun i _ => ⟨finite_of_separating_valuations i, ((r2 _ _).2 ((st i).1.valuation_comparison_of_linear_forms (Q i).E)).1,
      sub gi.1, by rw [inv_one, Matrix.one_mul, Matrix.mul_one]; exact level_one_of_subgroup_mem projection_eq_of_bracket_eq_zero h_loc_13039,
      by rwa [inv_one, Matrix.one_mul, Matrix.mul_one]⟩
  generalize 1 * κ * (1 : transform_compatible D.n (EventuallyRingHom p))⁻¹ = κ at h_mem_1338 h_le_5430 h_le_157 h_le_6351
  have ex : ∀ a ∈ e.eventual_transform_set, CompatibleValuationFamily ((Q i).exists_congruent_factor a) (Q i') → ∃! g, g ∈ growth_subalgebra.G e.H ⊤ ⊤ ∧ rational_matrix_point_condition ((Q i).exists_congruent_factor a) ((Q i').exists_fraction_of_adjoin_eq g) := fun a m r =>
    let ⟨_, m', _⟩ := (power_growth_estimate_of_le_pow _ _ _ (minpoly_eq_of_monic_irreducible i)).2.2.1 a m
    ((power_growth_estimate_of_le_pow _ _ _ m').2.2.2.2.1 _ _ _ (minpoly_eq_of_monic_irreducible i')).2 r
  obtain ⟨g, ⟨g1, g2⟩, lift_compatibility_of_intertwining⟩ := ex κ h_mem_1338 h_le_6351
  obtain ⟨h3, ad_cube_apply_eq_ad_apply, mul_vec_eq_zero_of_det_ne_zero⟩ := (power_growth_estimate_of_le_pow _ _ _ (minpoly_eq_of_monic_irreducible i)).2.2.1 κ h_mem_1338
  obtain ⟨e1, determinant_product_equations_of_pos⟩ := ((power_growth_estimate_of_le_pow _ _ _ ad_cube_apply_eq_ad_apply).2.2.2.2.1 _ _ _ ((power_growth_estimate_of_le_pow _ _ _ (minpoly_eq_of_monic_irreducible i')).2.2.2.1 g g1)).1 g2
  have map_mem_growth_subalgebra_1 : g.map e.σ = g := by
    have a := (((integral_prime_of_group_and_rationality _).2 _ (((integral_prime_of_group_and_rationality _).2 _ (cartier_operator_of_perfect_field i)).2.1 κ h_mem_1338)).1 _ _ (((integral_prime_of_group_and_rationality _).2 _ (cartier_operator_of_perfect_field i')).2.2.1 g)).2.2 g2
    have a' := hk (gi.2 _ hγ).2.1 (tr (tr (auxiliary_polynomial_substitution_1 (hk h_mem_1338 (fx i))) a) (fr _ (fx i')))
    rw [witt_lift_action_mul, witt_lift_action_mul, ← Matrix.mul_assoc, ← h_le_5430, Matrix.mul_assoc, K.mul_inv_of_mem_fiber projection_eq_of_bracket_eq_zero h_loc_13039.1, Matrix.mul_one,
      show (((Q i').exists_congruent_factor γ).exists_fraction_of_adjoin_eq _).exists_congruent_factor γ⁻¹ = (((Q i').exists_congruent_factor γ).exists_congruent_factor γ⁻¹).exists_fraction_of_adjoin_eq _ from rfl, witt_lift_action_mul, K.mul_inv_of_mem_fiber projection_eq_of_bracket_eq_zero h_loc_13039.1, witt_lift_one_apply] at a'
    exact lift_compatibility_of_intertwining _ ⟨map_mem_growth_subalgebra two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) g1, a'⟩
  have gj : Commute g j := by
    have a := tr (hk s.1 g2) (fr g (st i'))
    have a' := tr (hk h_mem_1338 (st i)) (fr j g2)
    rw [witt_lift_action_mul, fraction_action_mul] at a a'
    rw [← h_le_157] at a'
    exact (ex _ ((gi.2 _ h_mem_1338).2.2 _ s.1) (a.1.valuation_comparison_of_linear_forms (Q i').E)).unique ⟨mul_mem g1 s.2.1, a⟩ ⟨mul_mem s.2.1 g1, a'⟩
  have exists_uniform_factorial_threshold := complex_of_rooted_direction_system g (((congrArg (· * g) e1).trans (by rw [map_mem_growth_subalgebra_1, Matrix.mul_assoc, (inv_mem_and_mul_inv σ g1).2.2, Matrix.mul_one])).symm) gj
  have bN := fun N => pow_mem (mem_growth_group_and_core wn).1 N
  have det_102 := ((((s1 i).trans mul_vec_eq_zero_of_det_ne_zero).trans determinant_product_equations_of_pos).trans ((s1 i').symm.left g)).left (b ^ N i)⁻¹
  rw [twisted_iterate_of_fixed σb (hh i).1, twisted_iterate_of_fixed σb (hh i').1, ← Matrix.mul_assoc, (inv_mem_and_mul_inv σ (bN _)).2.2, Matrix.one_mul, ← Matrix.mul_assoc g,
    ← Matrix.mul_assoc] at det_102
  have t1 := mul_mem (inv_mem_and_mul_inv σ (bN (N i))).1 (mul_mem g1 (bN (N i')))
  have t2 : ((b ^ N i)⁻¹ * (g * b ^ N i')).map e.σ = (b ^ N i)⁻¹ * (g * b ^ N i') := by
    rw [Matrix.map_mul, Matrix.map_mul, map_mem_growth_subalgebra_1, map_pow_of_fixed σb, map_inv_of_fixed_unit (is_unit_of_mem_growth_group σ (bN _)) (map_pow_of_fixed σb _)]
  have matrix_submodule_bound_combined := (continuous_at_period_matrix (is_unit_of_mem_growth_group σ (bN (N i))) (uniform_arithmetic_bounds.pow_left _)).mul_left (exists_uniform_factorial_threshold.mul_left (uniform_arithmetic_bounds.pow_left (N i')))
  rcases ne.lt_or_gt with lt | lt
  · exact (hh i).2.2.2 i' lt _ t1 t2 matrix_submodule_bound_combined det_102
  · have := (det_102.left ((b ^ N i)⁻¹ * (g * b ^ N i'))⁻¹).symm
    rw [← Matrix.mul_assoc, (inv_mem_and_mul_inv σ t1).2.2, Matrix.one_mul] at this
    exact (hh i').2.2.2 i lt _ (inv_mem_and_mul_inv σ t1).1 (map_inv_of_fixed_unit (is_unit_of_mem_growth_group σ t1) t2) (continuous_at_period_matrix (is_unit_of_mem_growth_group σ t1) matrix_submodule_bound_combined) this
end finite_scale_index.RankedValueSpace
