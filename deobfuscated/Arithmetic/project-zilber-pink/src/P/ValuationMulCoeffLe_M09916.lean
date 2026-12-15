import P.ComplexNeighborhoodSndApply_M26966
import P.DifferentialHeightOfEntryBound_M60031
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le not_mem_of_residue_relations finite_witness_condition Isr_100 has_normalized_inverse_data Pol_100 complexify_polynomial_1 rename_option_variables bounded_weighted_family_estimate bounded_orbit_condition PolynomialIdentityWitness difference_eq_sum_self_pairings IsFractionFieldImage exists_residue_specialization complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition reindex_fin_succ_apply mem_of_nat_mul_mem)
variable {g r M m n : ℕ}
open SiegelGeometry.weighted_degree_sequence_condition.R (algebraic_independent_iff_monomials_1 complex_neighborhood_congr complex_neighborhood_mul complex_neighborhood_sub complex_neighborhood_pow complex_neighborhood_rat_constant degree_bound_of_polynomial_identity valuation_apply_lt_one abs_val_eq_one_of_valuation_eq_one ex_reciprocal_pow_eq_one)

theorem block_projection_mul_of_fixed_coordinates {a b : upper_half_plane_relation (g + r) ℤ} (ha : ∀ j, a *ᵥ low ℤ g j = low ℤ g j)
    (hb : ∀ j, b (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) : algebraic_descent_of_valuation_tests (a * b) = algebraic_descent_of_valuation_tests a * algebraic_descent_of_valuation_tests b := by
  have cn : ∀ (i : Fin g) (k : Fin r), Fin.castAdd r i ≠ Fin.natAdd g k := fun i k e => by
    have := congrArg Fin.val e
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  ext i j
  have h1 : ∀ k, a (Sum.map (Fin.castAdd r) (Fin.castAdd r) i) (.inl (Fin.natAdd g k)) = 0 := fun k => by
    have := congrFun (ha k) (Sum.map (Fin.castAdd r) (Fin.castAdd r) i)
    rw [low, mulVec_single_one, Pi.single_eq_of_ne (by rcases i with i | i <;> simp [cn])] at this
    exact this
  have h2 : ∀ k, b (.inr (Fin.natAdd g k)) (Sum.map (Fin.castAdd r) (Fin.castAdd r) j) = 0 := fun k => by
    rw [hb, Pi.single_eq_of_ne (by rcases j with j | j <;> simp [cn])]
  simp only [algebraic_descent_of_valuation_tests, submatrix_apply, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_add, h1, h2, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, Sum.map_inl, Sum.map_inr]
theorem coordinate_transform_of_box_approximation (hA : coefficient_transformation_condition) (lw : Lw g M) {γ : GermExpressionBound (g + r)} (h : RationalBoxApproximation M γ) (L : ℕ) : lie_coordinate_transform L γ.1 :=
  (hA g r M lw (fun _ => ⟨0, level_pos lw⟩) γ h.1 fun a b => dvd_trans (by norm_num) (h.2 a b)).2.1 L
theorem valuation_mul_coeff_le (l : ComplexMatrixIdentities) (hA : coefficient_transformation_condition) (lw : Lw g M) {γ δ : GermExpressionBound (g + r)} (h : RationalBoxApproximation M γ) (h' : RationalBoxApproximation M δ) : RationalBoxApproximation M (γ * δ) :=
  ⟨mul_mem h.1 h'.1, number_field_prime_condition_16.conjugate_period_lattice_iff_local.2 (by
    rw [Submonoid.coe_mul, block_projection_mul_of_fixed_coordinates (germ_computable_of_mem l h.1) fun j => ((coordinate_transform_of_box_approximation hA lw h' 1).2.2 j).1, map_mul, number_field_prime_condition_16.conjugate_period_lattice_iff_local.1 h.2,
      number_field_prime_condition_16.conjugate_period_lattice_iff_local.1 h'.2, ← map_mul, mul_one])⟩
theorem automorphy_factor_pow_mul (hA : coefficient_transformation_condition) (lw : Lw g M) (c₀ : FiniteRelationWitnesses g M) {γ : GermExpressionBound (g + r)} (h : RationalBoxApproximation M γ) {L : ℕ} (hL : 0 < L) : ∃ k : ℕ,
    ∀ T ∈ theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.co M T (none, c₀) ≠ 0 → ∀ a, lattice_span_locus_mono L c₀ T a = galois_equivariant_correspondence_growth.dou_100 M ^ k * lattice_span_locus_mono L c₀ (arithmeticAction_1 γ.1 T) (γ.1 *ᵥ a) :=
  let ⟨_, _, k, hk⟩ := hA g r M lw c₀ γ h.1 fun a b => dvd_trans (by norm_num) (h.2 a b)
  ⟨k, fun T h1 h2 => (hk T h1 h2 L hL).1⟩
theorem tendsto_lattice_span_imaginary (evr_100 : vector_submodule_of_matrix) {β : ℂ → WittCoordinateLift (g + r)} {b : WittCoordinateLift (g + r)} (h : witt_curve_condition β b) {c₀ : FiniteRelationWitnesses g M}
    (h0 : is_admissible_matrix.co M b (none, c₀) ≠ 0) (L : ℕ) (a : IntegralLieBracketBasis (g + r)) :
    Tendsto (fun t : ℝ => lattice_span_locus_mono L c₀ (β (t * I)) a) atTop (𝓝 (lattice_span_locus_mono L c₀ b a)) :=
  (tendsto_witness_at_imaginary_infinity evr_100 h _).div (tendsto_witness_at_imaginary_infinity evr_100 h _) h0

set_option maxHeartbeats 600000 in
theorem prime_field_of_automorphic_valuation_bounds (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (l : ComplexMatrixIdentities) (evr_100 : vector_submodule_of_matrix) (hM : admissible_weight) (valued_intermediate_field_condition_holds_1 : SiegelGeometry.weighted_degree_sequence_condition.valued_intermediate_field_condition_1) (hA : coefficient_transformation_condition) (H : valuation_condition_on_number_field) (homogeneous_relation_of_graded_vanishing : hypersurface_number_field_valuation_bound)
    (hi : lattice_span_valuation_bound) : intertwining_or_congruence_iff_branch_condition := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C' t S X Z T ξ ev N c Y LieBracketRetractConditions 𝒮 Γ ρ s y k β eve_101 R i γ κ u₀ O p n₀ 𝓗 D C P o mem_zero_locus_iff exists_integral_commutator_expansion lp SplittingSizeWitness
    h_arg_8696 q
  have scaled_det_eq_of_mem_span := l.analytic_continuity_1
  have M0 := level_pos lw
  have h_loc_13526 := Nat.le_of_dvd M0 lw.1
  have Moc_103 : Odd (p ^ n₀) := (lp.odd_of_ne_two (by omega)).pow
  have eventually_distance_bound_of_rationality : ∀ x : ℤ, 0 < x → x < p → IsCoprime x (p ^ n₀ : ℕ) := fun x h1 h2 => by
    rw [Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 lp).coprime_iff_not_dvd.2 fun d => absurd (Int.le_of_dvd h1 d)
      (not_le.2 h2)).symm.pow_right
  generalize p ^ n₀ = L at *
  have h_loc_19327 := Moc_103.pos
  have B := P.exists_integral_commutator_expansion i
  have B' : PolynomialIdentityWitness 𝒮 s y fun u => exists_rational_matrix_polynomials γ.1 (β i u) := ⟨fun u hu => (AnalyticAt.comp (g := act_on_analytic_coordinates γ.1)
      (f := fun u => (β i u).1) ((h_le_2310 _ _).2 _ ((C.commuting_span_involution_bound.local_orbit_comparison.mem _ (B.2 u hu)).2 _ γ.2)).1
      (analyticAt_fst.comp (B.1 u hu))).prod (analyticAt_snd.comp (B.1 u hu)),
    fun u hu => C.commuting_span_involution_bound.local_orbit_comparison.der_100 _ γ.2 _ (B.2 u hu)⟩
  obtain ⟨e₀, he₀⟩ := sum_abs_tail_le hi lw D C
  have iterated_directional_deriv : Differentiable ℂ fun u => (s : ℂ) * ex u := by unfold ex; fun_prop
  have h_loc_19077 : ∀ {β : ℂ → EquivariantFiltrationFamily (configuration_permutation_subgroup g r) (Fin m)}, PolynomialIdentityWitness 𝒮 s y β → ∀ j a E, PolarizedPeriodData L a → (t.isLeft ∨ e₀ r ≤ E) →
      complex_neighborhood_condition s y fun u => (s * ex u) ^ E * lattice_span_locus_mono L c₀ (affine_row_derivative j (β u).1) a := fun {β} B j a E h1 h2 =>
    algebraic_independent_iff_monomials_1.2 ⟨fun u hu => ((iterated_directional_deriv.analyticAt u).pow E).mul (AnalyticAt.comp (g := fun v => lattice_span_locus_mono L c₀ (affine_row_derivative j v) a)
      (f := fun u => (β u).1) (analytic_at_period_transform evr_100 j (frame_representative_eq C j (B.2 u hu)).1 (frame_representative_eq C j (B.2 u hu)).2.1 L a)
      (analyticAt_fst.comp (B.1 u hu))), fun u hu => he₀ _ (B.2 u hu) j L r E a h_loc_19327 (sum_abs_period_tail_le h1) h2⟩
  have hq : (difference_eq_sum_self_pairings s y u₀, q) ∈ 𝒮 := B'.2 _ o.1
  have h₀ := B.2 _ o.1
  obtain ⟨ty, -, exists_monic_division_degree_bound⟩ := exists_divisor_section_obstruction D C hq
  have le : ∀ i, O.valuation (q.2 i) ≤ 1 := fun i => by have := degree_bound_of_polynomial_identity valued_intermediate_field_condition_holds_1 o (complex_neighborhood_snd_apply D C B' i); exact this
  obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := frame_representative_eq C true hq
  rcases t with ⟨U, c₁⟩ | ⟨Z₀, w, c₁⟩
  · obtain ⟨h_mem_1338, b, l1, exists_square_decomposition_of_quartic⟩ := exists_integral_commutator_expansion
    obtain ⟨c', 𝒯, g_of_lefschetz_and_symmetric_operators, -⟩ := lw.2.1 g (.inl rfl)
    obtain ⟨_, -, lc⟩ := exists_polynomial_identity_parameter evr_100 valued_intermediate_field_condition_holds_1 (hM g r M c' 𝒯 g_of_lefschetz_and_symmetric_operators) D C B
    have h_loc_2791 : q.2 I.ζ = galois_equivariant_correspondence_growth.dou_100 M := (C.homogeneous_system_of_integral_extension _ hq).1.2.2.2.2.1
    have h_loc_8528 : O.valuation (galois_equivariant_correspondence_growth.dou_100 M) = 1 := SiegelGeometry.ArithmeticMatrixTheory.valuation_root_of_unity_2 _ (by positivity) (ex_reciprocal_pow_eq_one M0)
    have h_loc_5973 : ∀ k : ℕ, complex_neighborhood_condition s y fun _ => galois_equivariant_correspondence_growth.dou_100 M ^ k := fun k =>
      complex_neighborhood_pow (complex_neighborhood_congr (complex_neighborhood_snd_apply D C B I.ζ) fun u hu => (C.homogeneous_system_of_integral_extension _ (B.2 u hu)).1.2.2.2.2.1) k
    have exists_preimage_of_mem_degree_zero : ∀ j a, PolarizedPeriodData L a → complex_neighborhood_condition s y fun u => lattice_span_locus_mono L c₀ (affine_row_derivative j (β i u).1) a := fun j a h =>
      complex_neighborhood_congr (h_loc_19077 B j a 0 h (.inl rfl)) fun u _ => by rw [pow_zero, one_mul]
    have is_term_sum : RationalBoxApproximation M (ρ false γ)⁻¹ := map_inv (ρ false) γ ▸ C.st false γ⁻¹
    have uniform_bound_self_adjoint_integral_matrix : RationalBoxApproximation M (ρ true γ * κ * (ρ false γ)⁻¹) := valuation_mul_coeff_le l hA lw (valuation_mul_coeff_le l hA lw (C.st _ _) h_mem_1338) is_term_sum
    obtain ⟨k₁, derivation_coordinate_eq_sum⟩ := automorphy_factor_pow_mul hA lw c₀ is_term_sum h_loc_19327
    obtain ⟨k₂, deriv_eq_sub_base_value⟩ := automorphy_factor_pow_mul hA lw c₀ h_mem_1338 h_loc_19327
    obtain ⟨k₃, tensor_valuation_bound⟩ := automorphy_factor_pow_mul hA lw c₀ (C.st true γ) h_loc_19327
    have back : arithmeticAction_1 (ρ false γ)⁻¹.1 (affine_row_derivative false q.1) = affine_row_derivative false (β i u₀).1 := by
      have a1 := affine_derivative_equivariant h_le_2310 scaled_det_eq_of_mem_span C γ⁻¹ hq false
      have a2 := action_mul_apply h_le_2310 C γ⁻¹ γ h₀
      rw [inv_mul_cancel] at a2
      rw [← map_inv, ← a1]
      exact congrArg (affine_row_derivative false) ((congrArg Prod.fst a2).symm.trans (h_le_2310 _ _).1)
    have rel : ∀ x, PolarizedPeriodData L x → O.valuation (lattice_span_locus_mono L c₀ (affine_row_derivative false q.1) x - galois_equivariant_correspondence_growth.dou_100 M ^ (k₁ + k₂ + k₃) *
        lattice_span_locus_mono L c₀ (affine_row_derivative true q.1) ((ρ true γ * κ * (ρ false γ)⁻¹).1 *ᵥ x)) < 1 := fun x hx => by
      rw [derivation_coordinate_eq_sum _ (frame_representative_eq C false hq).1 (frame_representative_eq C false hq).2.1, back, Submonoid.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec,
        ← mulVec_mulVec, pow_add, mul_assoc, show affine_row_derivative true q.1 = _ from affine_derivative_equivariant h_le_2310 scaled_det_eq_of_mem_span C γ h₀ true,
        ← tensor_valuation_bound _ (frame_representative_eq C true h₀).1 (frame_representative_eq C true h₀).2.1, pow_add, mul_assoc, ← mul_sub, map_mul, map_pow, h_loc_8528, one_pow,
        one_mul]
      have ha := (polarized_mul_vec_iff hA lw is_term_sum).2 hx
      generalize ((ρ false γ)⁻¹).1 *ᵥ x = a at ha
      have t0 := (tendsto_lattice_span_imaginary evr_100 l1 (lc _ _ l1).1 L a).sub
        ((tendsto_lattice_span_imaginary evr_100 exists_square_decomposition_of_quartic (lc _ _ exists_square_decomposition_of_quartic).1 L (κ.1 *ᵥ a)).const_mul (galois_equivariant_correspondence_growth.dou_100 M ^ k₂))
      rw [← deriv_eq_sub_base_value _ l1.1 (lc _ _ l1).1, sub_self] at t0
      have := valuation_apply_lt_one valued_intermediate_field_condition_holds_1 o (complex_neighborhood_sub (exists_preimage_of_mem_degree_zero false a ha) (complex_neighborhood_mul (h_loc_5973 k₂) (exists_preimage_of_mem_degree_zero true _ ((polarized_mul_vec_iff hA lw h_mem_1338).2 ha)))) t0
      exact this
    rw [h_loc_2791]
    refine ⟨?_, fun h => ⟨_, uniform_bound_self_adjoint_integral_matrix, ⟨_, rel⟩, h⟩⟩
    rintro ⟨γ', s', ⟨k', weighted_assignment_term⟩, h⟩
    have h0 : galois_equivariant_correspondence_growth.dou_100 M ^ (k₁ + k₂ + k₃) ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have hML : (M * L : ℂ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 M0.ne') (Nat.cast_ne_zero.2 h_loc_19327.ne')
    refine h_arg_8696 _ _ ⟨1, isCoprime_one_left, fun _ => rfl, ?_⟩ h
    rw [one_smul]
    refine (homogeneous_relation_of_graded_vanishing g r M L c₀ lw.1 Moc_103 _ t1 (galois_equivariant_correspondence_growth.dou_100 M ^ k' / galois_equivariant_correspondence_growth.dou_100 M ^ (k₁ + k₂ + k₃)) O _ _
      (abs_val_eq_one_of_valuation_eq_one (by have := degree_bound_of_polynomial_identity valued_intermediate_field_condition_holds_1 o (complex_neighborhood_rat_constant (M * L)); push_cast at this; exact this)
        (by have := degree_bound_of_polynomial_identity valued_intermediate_field_condition_holds_1 o (complex_neighborhood_rat_constant (M * L)⁻¹); push_cast at this; exact this) (mul_inv_cancel₀ hML))
      (by rw [map_div₀, map_pow, map_pow, h_loc_8528]; simp)
      ⟨fun c => matrix_submodule_bound_combined c ▸ (O.valuation_le_one_iff _).1 (le _), U, ty.1, fun c hc =>
        matrix_submodule_bound_combined c ▸ valuation_eq_one_of_prod_eq_one (le _) (fun _ => le _) ty.2.2.1 hc⟩ (coordinate_transform_of_box_approximation hA lw uniform_bound_self_adjoint_integral_matrix L) (coordinate_transform_of_box_approximation hA lw s' L) fun x hx => ?_).1
    have := O.valuation.map_sub_lt (weighted_assignment_term x hx) (rel x hx)
    rwa [sub_sub_sub_cancel_left, ← mul_div_cancel₀ (galois_equivariant_correspondence_growth.dou_100 M ^ k') h0, mul_assoc (galois_equivariant_correspondence_growth.dou_100 M ^ (k₁ + k₂ + k₃)), ← mul_sub,
      map_mul, map_pow, h_loc_8528,
      one_pow, one_mul] at this
  · obtain ⟨Q, -, hQ⟩ := D.div
    have weighted_idempotent_presentation : (s : ℂ) * ex u₀ = q.2 I.z * MvPolynomial.aeval q.2 Q := exists_monic_division_degree_bound Q hQ
    have wei_121 : (s : ℂ) * ex u₀ ≠ 0 := leading_coordinate_ne_zero C hq
    have z0 : q.2 I.z ≠ 0 := left_ne_zero_of_mul (weighted_idempotent_presentation ▸ wei_121)
    have localize_at_element : complex_neighborhood_condition s y fun u => (s : ℂ) * ex u := algebraic_independent_iff_monomials_1.2 ⟨fun u _ => iterated_directional_deriv.analyticAt u, fun u _ => scalar_extension_condition_1.coordinate_mem_generated (difference_eq_sum_self_pairings s y u) none⟩
    have ope_100 : rational_growth_condition (fun u => (s : ℂ) * ex u) 1 := ⟨s, ofReal_ne_zero.2 P.pos.ne', tendsto_const_nhds.congr fun u => by
      rw [Rat.cast_one, one_mul, mul_div_cancel_right₀ _ (MatrixSpecialization.ex_pow_succ_ne_zero u)]⟩
    have wz : O.valuation (s * ex u₀) ≤ O.valuation (q.2 I.z) := by
      rw [weighted_idempotent_presentation, map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2
        (scalar_extension_condition_1.aeval_mem_of_integral_coeffs O (fun i => (O.valuation_le_one_iff _).1 (le i)) Q))
    have symmetric_shear_conjugation : 0 < O.valuation (s * ex u₀) := zero_lt_iff.2 ((map_ne_zero _).2 wei_121)
    have g1 : O.valuation (s * ex u₀) ≠ 1 := (lt_of_le_of_lt wz mem_zero_locus_iff).ne
    have az := complex_neighborhood_snd_apply D C B I.z
    obtain ⟨s₀, s0, sz⟩ := valued_intermediate_field_condition_holds_1 _ s y _ az ⟨u₀, o.1, z0⟩
    have h_loc_5354 : tuple_valuation_approximation_condition (O.valuation (s * ex u₀)) (O.valuation (q.2 I.z)) s₀ := valuation_approximation_of_growth o localize_at_element ope_100 az s0 sz
    have s1 : s₀ ≤ 1 := (o.2.2 _ _ _ _ localize_at_element az ope_100 sz).1 wz
    have s2 : 0 < s₀ := not_le.1 fun h => absurd mem_zero_locus_iff (not_lt.2 (by
      simpa using (o.2.2 _ _ _ _ (SiegelGeometry.weighted_degree_sequence_condition.one_analytic_and_order_zero s y).1 az (SiegelGeometry.weighted_degree_sequence_condition.one_analytic_and_order_zero s y).2 sz).2 h))
    obtain ⟨e0, e1, e2⟩ := P.eve_101 i
    obtain ⟨μ, hμ⟩ := MatrixSpecialization.exists_integer_of_phase_translation (w := 0) (T := eve_101 i) sz fun u a => by
      rw [e2 u a, ← Int.cast_zero, Rat.cast_intCast, MatrixSpecialization.quadratic_exp_invariant_int_shift, one_mul]; rfl
    rw [add_zero] at hμ
    have split_variable_equiv : eve_101 i ≤ Y := by exact_mod_cast e1
    have mu_ne_zero : 0 < μ := by
      have : (0 : ℚ) < μ := hμ ▸ mul_pos s2 (by exact_mod_cast e0)
      exact_mod_cast this
    have μ1 : μ ≤ eve_101 i := by
      have : (μ : ℚ) ≤ eve_101 i := hμ ▸ mul_le_of_le_one_left (by positivity) s1
      exact_mod_cast this
    have c2 := eventually_distance_bound_of_rationality 2 two_pos (by omega)
    have period_growth : IsCoprime (-2 * μ) L := c2.neg_left.mul_left (eventually_distance_bound_of_rationality μ mu_ne_zero (by omega))
    have projection_relations_vanish : ρ true (γ * R i * γ⁻¹) = ρ true γ * ρ true (R i) * (ρ true γ)⁻¹ := by rw [map_mul, map_mul, map_inv]
    obtain ⟨curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := SiegelGeometry.weighted_degree_sequence_condition.R.conjugate_square_zero_specialization (ρ true γ) _ (P.exists_universal_support_polynomial i true).1 (P.exists_universal_support_polynomial i true).2
    rw [← projection_relations_vanish] at curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation
    have ord : ∀ a η, BranchedFiberData L a → lattice_span_locus_mono L c₀ (affine_row_derivative true q.1) ((4 : ℤ) • a + (2 * L : ℤ) • det_rename_update_eq_update_row η) ≠ 0 → ∃ σ : ℚ, ∀ (D : ℕ) (k : ℤ),
        (O.valuation (lattice_span_locus_mono L c₀ (affine_row_derivative true q.1) ((4 : ℤ) • a + (2 * L : ℤ) • det_rename_update_eq_update_row η)) ^ D = O.valuation (q.2 I.z) ^ k ↔
          D * σ = k * s₀) ∧ (D * σ = k * s₀ → integral_transform_congruence L ((ρ true (γ * R i * γ⁻¹)).1 - 1) (-2 * μ) a D k) := fun a η ha h0 => by
      have definable_formula_forall_of_reindex := h_loc_19077 B' true _ _ (polarized_four_smul_add ha (2 * L) η) (.inr le_rfl)
      obtain ⟨σ, h_loc_2974, uniform_bound_self_adjoint_integral_matrix⟩ := valued_intermediate_field_condition_holds_1 _ s y _ definable_formula_forall_of_reindex ⟨u₀, o.1, mul_ne_zero (pow_ne_zero _ wei_121) h0⟩
      have v : tuple_valuation_approximation_condition (O.valuation (s * ex u₀)) (O.valuation (s * ex u₀) ^ e₀ r *
          O.valuation (lattice_span_locus_mono L c₀ (affine_row_derivative true q.1) ((4 : ℤ) • a + (2 * L : ℤ) • det_rename_update_eq_update_row η))) σ := by
        rw [← map_pow, ← map_mul]; exact valuation_approximation_of_growth o localize_at_element ope_100 definable_formula_forall_of_reindex h_loc_2974 uniform_bound_self_adjoint_integral_matrix
      refine ⟨_, fun D k => ⟨pow_eq_zpow_iff_exponents_eq symmetric_shear_conjugation g1 (valuation_approximation_cancel_pow symmetric_shear_conjugation v) h_loc_5354 D k, unipotent_period_congruence_estimate hA H lw (e := eve_101 i)
        (τ := fun u => affine_row_derivative true (exists_rational_matrix_polynomials γ.1 (β i u)).1) (C.st true _) curve_point_vanishing_of_fiber_hypotheses h_loc_19327 (c2.mul_left (eventually_distance_bound_of_rationality M (by omega) (by omega)))
        (fun u hu => ⟨(frame_representative_eq C true (B'.2 u hu)).1, (frame_representative_eq C true (B'.2 u hu)).2.1, ?_⟩) hμ (rational_growth_cancel_exponential_pow P.pos uniform_bound_self_adjoint_integral_matrix)⟩⟩
      have a1 := action_mul_apply h_le_2310 C γ (R i) (B.2 u hu)
      have a2 := action_mul_apply h_le_2310 C (γ * R i * γ⁻¹) γ (B.2 u hu)
      rw [inv_mul_cancel_right, a1] at a2
      refine Eq.trans ?_ (affine_derivative_equivariant h_le_2310 scaled_det_eq_of_mem_span C (γ * R i * γ⁻¹) (B'.2 u hu) true)
      rw [e2 u hu]
      exact congrArg (fun x : EquivariantFiltrationFamily (configuration_permutation_subgroup g r) (Fin m) => affine_row_derivative true x.1) a2
    constructor
    · rintro ⟨N', s', h1, h2, h3, h4⟩
      have exists_monic_division_degree_bound := relative_derivation_of_pairing_divisibility (A := s' • ((ρ true (γ * R i * γ⁻¹)).1 - 1) - (-2 * μ) • N') h_loc_19327 c2 (fun a b => by
        generalize (ρ true (γ * R i * γ⁻¹)).1 - 1 = ν at integer_ring_criterion_of_saturation
        rw [show (s' • ν - (-2 * μ) • N')ᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * (s' • ν - (-2 * μ) • N') =
          s' • (νᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * ν) +
            (2 * μ) • (N'ᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N') by
            simp only [transpose_sub, transpose_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; module,
          show νᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * ν = 0 from integer_ring_criterion_of_saturation, smul_zero, zero_add]
        exact (h2.1 a b).mul_left _) fun a ha => by
        obtain ⟨η, D', k', ⟨d0, d1⟩, d2⟩ := h4 a ha
        obtain ⟨σ, hσ⟩ := ord a η ha fun e => by
          rw [e, map_zero, zero_pow d0.ne'] at d1
          exact zpow_ne_zero k' ((map_ne_zero _).2 z0) d1.symm
        exact dvd_pairing_of_transform_congruences d0 ((hσ D' k').2 ((hσ D' k').1.1 d1)) d2
      exact h_arg_8696 ((ρ true (γ * R i * γ⁻¹)).1 - 1) _ (congruent_up_to_unit_trans (y := s' • ((ρ true (γ * R i * γ⁻¹)).1 - 1))
        (congruent_up_to_unit_symm ⟨s', h1, by simp, number_field_prime_condition_16.conjugate_period_lattice_iff_local.2 rfl⟩) ⟨_, period_growth, by simp, exists_monic_division_degree_bound⟩) h3
    · refine fun h => ⟨(ρ true (γ * R i * γ⁻¹)).1 - 1, _, period_growth, ⟨fun a b => ?_, fun j a => ?_⟩, h, fun a ha => ?_⟩
      · exact Dvd.intro 0 ((mul_zero _).trans (congrFun (congrFun integer_ring_criterion_of_saturation a) b).symm)
      · rw [sub_mulVec, one_mulVec, (C.commuting_span_involution_bound.grp _).2.2 true j, sub_self]; exact dvd_zero _
      · obtain ⟨η, hη⟩ := (is_admissible_matrix.ArithmeticMatrixTheory.lattice_polynomial_bounds H h_loc_19327.ne' t1 t2).2 ((4 : ℤ) • a)
        obtain ⟨σ, hσ⟩ := ord a η ha hη
        have e : ((σ / s₀).den : ℚ) * σ = (σ / s₀).num * s₀ := by
          rw [← Rat.den_mul_eq_num, mul_assoc, div_mul_cancel₀ _ s2.ne']
        exact ⟨η, _, _, ⟨(σ / s₀).pos, (hσ _ _).1.2 e⟩, (hσ _ _).2 e⟩
end is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
