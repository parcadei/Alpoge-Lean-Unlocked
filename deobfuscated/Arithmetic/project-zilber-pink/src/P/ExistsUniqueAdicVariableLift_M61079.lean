import P.IsIntegralOfPrimeLocalTests_M50232

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.MatrixModules
open Matrix finite_scale_index.L finite_scale_index.growth_subalgebra RankedValueSpace RankedValueSpace.K RankedValueSpace.A Complex
open finite_scale_index.LT.A hiding intermediate_field_of_polynomial_hypotheses transform_single_one matrix_lift_mul_2 rat_matrix_map_injective 
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open binary_lie_comparison_property (exi_103 exists_uniform_fixed_space_bounds)
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials WeightedPullbackData permutation_support_condition)
open PolynomialMethods.growth_subalgebra (tuple_scale_growth exists_positive_level_bound exists_factorial_unit_threshold exists_uniform_witt_matrix_lift exists_local_entry_lifts exists_weight_separating_vector exists_prime_threshold_for_weight_differences ideal_point_of_normalized_entries ideal_point_of_coordinate_chart ideal_point_of_projection_entries)
theorem _root_.PolynomialMethods.growth_subalgebra.exists_unique_adic_variable_lift (w : automorphic_norm_condition_1) : PolynomialMethods.growth_subalgebra.prime_bound_condition_1 (PolynomialMethods.growth_subalgebra.TupleClosureAxioms · 32) cocharacter_continuity_condition rfl := fun D C g complexity_select_option R₀ h_arg_2969 => by
  have hT := tuple_scale_growth h_arg_2969.1
  choose b hb using g.hH.1.base.1
  have u1 : ∀ (t : Fin g.l → _) Q Q', (SurjectiveLieIntertwiner g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → (SurjectiveLieIntertwiner g.H g.H₀ Q' ∧ ∀ j, Q' (b j) (t j) = 1) → Q = Q' :=
    fun t Q Q' a a' => a.1.lift_unique_of_jacobian a'.1 hb a.2 a'.2
  have mem_subfield_of_algebraic_sequence : ∀ (t : Fin g.l → _) Q (σ : InvariantTensorStabilizer), (SurjectiveLieIntertwiner g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → SurjectiveLieIntertwiner g.H g.H₀ (Q.map σ) ∧ ∀ j, Q.map σ (b j) (t j) = 1 :=
    fun t Q σ a => ⟨a.1.map σ, fun j => (congrArg σ (a.2 j)).trans (map_one σ)⟩
  obtain ⟨c₁, _, h₁⟩ := exists_uniform_witt_matrix_lift w (fun (t : Fin g.l → _) Q => SurjectiveLieIntertwiner g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) fun t Q a =>
    ideal_point_of_normalized_entries h_arg_2969.hom_100 h_arg_2969.2.2.1 hT.1 a.1 hb a.2
  obtain ⟨c₂, _, h₂⟩ := exists_uniform_witt_matrix_lift w (fun (t : Fin g.l → _) (S : Matrix (Fin D.n) (Fin g.s.N) ℂ) =>
      ∃ Q, (SurjectiveLieIntertwiner g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) ∧ Q * S = 1 ∧ ConvexCoordinateChart g.H₀.L (S * Q))
    fun t S ⟨Q, a, c, d⟩ => ideal_point_of_coordinate_chart h_arg_2969.2.2.1 hT.1 a.1 (ideal_point_of_normalized_entries h_arg_2969.hom_100 h_arg_2969.2.2.1 hT.1 a.1 hb a.2) c d
  obtain ⟨c₃, _ : c₃ ≤ PolynomialMethods.growth_subalgebra.TupleClosureAxioms R₀ 31, -, h₃⟩ := PolynomialMethods.growth_subalgebra.level_presentation_criterion w D C g complexity_select_option R₀ h_arg_2969
  refine ⟨c₁ + c₂ + c₃ + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT h_arg_2969
  refine And.right (a := True) ⟨trivial, fun p _ e u l => ?_⟩
  have s : RationalBoxApproximation e := ⟨w, prime_matrix_condition_holds_2 D C e.toLocalSubgroupData, (h₃ p e u (by omega)).1⟩
  subst u
  obtain ⟨-, -, -, -, ⟨i, ci, -⟩, -⟩ := e.weighted_monomial_mem.symplectic_phase_eq
  obtain ⟨a, ha, x, E, on⟩ := e.integral_matrix_bound_data.cover 1 D.y₀ (Nat.coprime_one_left p) ⟨i, ci⟩
  obtain ⟨g, g1, f, q, t, ht⟩ := s.d.exists_extension_matrix_data field_module_condition_1 ((frame_iff_differential_system (s := e.toHomogeneousMonomialCircuit)).1 (a.fr x _ E on).2.1) hb
  obtain ⟨Q, hQ⟩ := h₁ p e.toLoc (by omega) t _ ⟨q, ht⟩
  obtain ⟨S', e1, cd⟩ := q.valuation_bound_of_derivation_stability
  obtain ⟨S, rfl⟩ := h₂ p e.toLoc (by omega) t S' ⟨_, ⟨q, ht⟩, e1, cd⟩
  obtain ⟨P, P', p1, p2⟩ := s.P
  have hF : bounded_weighted_family_estimate e (Q * P') = g * E := by rw [action_mul_apply, p2, show bounded_weighted_family_estimate e Q = _ from hQ, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
  have sF := u1 t _ _ (mem_subfield_of_algebraic_sequence t _ e.v.σ ⟨q, ht⟩) ⟨q, ht⟩
  obtain ⟨g', g2, e2⟩ := binary_lie_comparison_property.exists_right_inverse_mem (exists_uniform_factorial_threshold e.hH.1).1.toPairedRepresentationBounds g1
  have hE : E = g' * bounded_weighted_family_estimate e (Q * P') := by rw [hF, ← Matrix.mul_assoc, mul_eq_one_comm.1 e2, Matrix.one_mul]
  rw [← hF] at f q e1 cd sF
  refine ⟨Q * P', ?_⟩
  clear hF hQ ht h₁ h₂ h₃ u1 mem_subfield_of_algebraic_sequence
  generalize Q * P' = F at *
  obtain ⟨V, stable_under_fiber_extension⟩ := q.stable_under_fiber_extension
  obtain ⟨dl, ν', u', graded_family_intertwining, mu⟩ := s.exists_bounded_conjugate_cocharacter f q stable_under_fiber_extension
  refine ⟨⟨frame_iff_differential_system.2 f, eq_of_weighted_matrix_eq ?_, fun a m => s.d.mul_vec_mem_weight_bound q (M.block_mem_of_residue (rational_cast_mem_real_span m))⟩, ⟨P * S, eq_of_weighted_matrix_eq ?_, fun d α hk => ?_⟩, fun L a' m x y E' o => ?_, dl,
    fun N τ ⟨h, t, hk, m, z⟩ => ?_, fun N ν norm_sq_mul_pow_le_sum_of_squares => ?_⟩
  · rw [Matrix.map_mul, s.exists_combined_theta_data.1] at sF
    rw [← Matrix.mul_one (bounded_weighted_family_estimate e F), ← s.d.r, ← Matrix.mul_assoc, ← sF, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
    exact Matrix.ext fun i j => witt_linear_map_equivariant _ _
  · rw [action_mul_apply, action_mul_apply, p1, ← Matrix.mul_assoc]
    exact e1.trans (Matrix.map_one _ (map_zero (witt_linear_map e.toLoc)) (map_one (witt_linear_map e.toLoc))).symm
  · have c := cd.exists_alg_equiv_of_fixed_values s.d.period_embedding_of_projective_criterion s.d.r
    rw [mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, s.d.r, Matrix.mul_one, ← Matrix.mul_assoc] at c
    rw [action_mul_apply, action_mul_apply, p1]
    rw [Matrix.mul_assoc] at e1
    change Commute _ (e.P₀ * S.map (witt_linear_map e.toLoc) * bounded_weighted_family_estimate e F)
    generalize e.P₀ * S.map (witt_linear_map e.toLoc) = T at *
    have k : ∀ d β, WeightedPullbackData D D d β → T * bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses β * (T * bounded_weighted_family_estimate e F) = T * bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses β := fun d β hk => ext_iff_mulVec.2 fun x => by
      have := (f.ker _).2 (complex_structure_mul_vec_eq_zero hk ((f.ker ((T * bounded_weighted_family_estimate e F) *ᵥ x - x)).1 (by
        rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, e1, Matrix.one_mul, sub_self])))
      rw [mulVec_sub, mulVec_sub, sub_eq_zero] at this
      simp only [← mulVec_mulVec] at this ⊢
      rw [this]
    have shifted_commutator_sandwich_eq_zero := k _ _ (weighted_pullback_self one_pos)
    have mul_106 := k _ _ hk
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := k _ _ (exists_left_inverse_pullback hk)
    rw [transform_single_one, mul_one] at shifted_commutator_sandwich_eq_zero
    generalize T * bounded_weighted_family_estimate e F = π at *
    have := ConvexCoordinateChart.exists_bounded_local_ideal_expansion (killing_det_ne_zero D.mem) (fun y => (c.exists_alg_equiv_of_fixed_values (pullback_separates_levels hk) (pullback_factor_mul_inv hk) y).sub_left (c y)) (by
      linear_combination (norm := noncomm_ring) intermediate_field_of_polynomial_hypotheses α * π * pullback_inverse_mul hk * π * intermediate_field_of_polynomial_hypotheses α⁻¹ + intermediate_field_of_polynomial_hypotheses α * shifted_commutator_sandwich_eq_zero * intermediate_field_of_polynomial_hypotheses α⁻¹ - intermediate_field_of_polynomial_hypotheses α * ad_mul_vec_eq_inclusion_mul_ad_mul_projection - mul_106 * intermediate_field_of_polynomial_hypotheses α⁻¹ - π * pullback_factor_mul_inv hk + shifted_commutator_sandwich_eq_zero)
    change intermediate_field_of_polynomial_hypotheses α * π = π * intermediate_field_of_polynomial_hypotheses α
    linear_combination (norm := noncomm_ring) this * intermediate_field_of_polynomial_hypotheses α - intermediate_field_of_polynomial_hypotheses α * π * pullback_inverse_mul hk
  · obtain ⟨g₂, dot_product_singleton_words, rfl⟩ := e.integral_matrix_bound_data.split_frame_polynomial_bound _ _ a ha a' m _ _ _ _ _ _ on o
    exact ⟨_, mul_mem dot_product_singleton_words g2, by rw [Matrix.mul_assoc, ← hE]⟩
  · obtain ⟨ν, u, dg⟩ := s.coefficient_bound_of_algebraic_independence hk t.2.1
    have norm_sq_mul_pow_le_sum_of_squares : ∀ i, |e.H.wt i ⬝ᵥ V *ᵥ ν| ≤ N := fun i => let ⟨j, a⟩ := q.row i; stable_under_fiber_extension.dot_singleton_coordinate a ν ▸ s.norm_sq_mul_pow_le_sum_of_squares dg hk j
    obtain ⟨t', t1, t2⟩ := dg.fin stable_under_fiber_extension s.d.un graded_family_intertwining mu norm_sq_mul_pow_le_sum_of_squares
    exact ⟨s.exists_common_exceptional_integer dg t (M.scalar_extension_image_eq_map ▸ m) z, _, t', t1, norm_sq_mul_pow_le_sum_of_squares, t2⟩
  · obtain ⟨finset_spec, rfl, z, y, co, z'⟩ := q.lift stable_under_fiber_extension ν
    have m := (s.d.operator_relations_of_anticommutation _).2 (neg_mem co.1)
    obtain ⟨τ, t⟩ := e.weighted_monomial_mem.difference_eq_sum_self_pairings _ (M.scalar_extension_image_eq_map ▸ m) fun x l o a => by
      obtain ⟨j, r⟩ := Function.ne_iff.1 (show e.P₀⁻¹ *ᵥ x ≠ 0 from fun r => o (by rw [← s.d.is_analytic_over_of_involution_preserving x, r, mulVec_zero]))
      have := congrFun (congrArg (e.P₀⁻¹ *ᵥ ·) a) j
      simp only [← bracket_eq_ad_mul_vec_1, s.d.period_embedding_of_projective_criterion.exi_104 s.d.r _ _, s.d.arithmetic_function_family_of_intertwining, diagonal_action_apply (neg_mem co.1), mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
      exact ⟨_, by rw [← mul_right_cancel₀ r this, map_neg, co.2, ← Int.cast_neg]⟩
    obtain ⟨j, hk⟩ := t.1
    obtain ⟨ν, u, dg⟩ := s.coefficient_bound_of_algebraic_independence hk t.2.1
    obtain rfl : ν = finset_spec := eq_of_weight_pairings_eq s.d.σ fun j => (s.val dg t m (by rw [s.d.arithmetic_function_family_of_intertwining, map_neg, co.2, ← Int.cast_neg])).trans (neg_neg _)
    obtain ⟨t', t1, t2⟩ := dg.fin stable_under_fiber_extension s.d.un graded_family_intertwining mu norm_sq_mul_pow_le_sum_of_squares
    refine ⟨τ, t', t1, ⟨_, t, s.exists_congruent_factor dg hk fun j => ?_, M.scalar_extension_image_eq_map ▸ m, fun x a => ?_⟩, t2⟩
    · by_cases! o : ∃ i, (bounded_weighted_family_estimate e F * e.P₀) i j ≠ 0
      · exact o.elim fun i a => stable_under_fiber_extension.dot_singleton_coordinate a ν ▸ norm_sq_mul_pow_le_sum_of_squares i
      · rw [z j (funext fun i => by simpa using o i)]; simp
    · rw [← s.d.is_analytic_over_of_involution_preserving x, ← bracket_eq_ad_mul_vec_1, ← s.d.period_embedding_of_projective_criterion, map_neg, LinearMap.neg_apply, z' _ (by rw [← mulVec_mulVec, s.d.is_analytic_over_of_involution_preserving, (f.ker x).2 a]), neg_zero, mulVec_zero]
end finite_scale_index.period_coordinate_list.MatrixModules
namespace finite_scale_index.period_coordinate_list.MatrixModules
open Matrix finite_scale_index.L finite_scale_index.growth_subalgebra RankedValueSpace RankedValueSpace.K RankedValueSpace.A Complex IsLocalRing Filter
open finite_scale_index.LT.A hiding intermediate_field_of_polynomial_hypotheses transform_single_one matrix_lift_mul_2 rat_matrix_map_injective 
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open binary_lie_comparison_property (exi_103 exists_uniform_fixed_space_bounds)
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials WeightedPullbackData permutation_support_condition)
open PolynomialMethods.growth_subalgebra (tuple_scale_growth exists_positive_level_bound exists_factorial_unit_threshold exists_uniform_witt_matrix_lift exists_local_entry_lifts exists_weight_separating_vector exists_prime_threshold_for_weight_differences ideal_point_of_normalized_entries ideal_point_of_coordinate_chart ideal_point_of_projection_entries)
theorem _root_.PolynomialMethods.growth_subalgebra.automorphic_growth_of_period_pairing (w : automorphic_norm_condition_1) : PolynomialMethods.growth_subalgebra.prime_bound_condition_1 (PolynomialMethods.growth_subalgebra.TupleClosureAxioms · 33) period_lattice_pairing_1 rfl := fun D C g complexity_select_option R₀ h_arg_2969 => by
  have hT := tuple_scale_growth h_arg_2969.1
  have exists_nonarchimedean_approximation := PolynomialIdeal_4.algebraic_of_automorphic_norm w
  have exists_integral_regular_representation := PolynomialIdeal_4.prime_condition_of_height_bound exists_adjoin_generator_smul_sq
  have matrix_transform_bound_mono_1 := MatrixModules.complexity_select_option
  have rk := submodule_condition_of_height_bound exists_adjoin_generator_smul_sq
  classical
  have d := prime_matrix_condition_holds_2 D C g
  choose! op m ν hc using fun o (f : g.H₀.wt o ≠ 0) => d.σ.lie_compatible_of_orthogonal_splitting f
  choose h hh using fun o => exists_weighted_automorphy_factor d.σ (ν o)
  obtain ⟨c₁, _, h₁⟩ := exists_uniform_witt_matrix_lift w (fun (J : Finset _) π => ConvexCoordinateChart g.H.L π ∧ ∀ i, g.H.wt i ≠ 0 → π *ᵥ antilinear_part_eq i = if i ∈ J then antilinear_part_eq i else 0)
    fun J π a => ideal_point_of_projection_entries h_arg_2969.hom_100 hT.1 g.hH.1 a.1 a.2
  obtain ⟨c₂, _ : c₂ ≤ PolynomialMethods.growth_subalgebra.TupleClosureAxioms R₀ 31, -, h₂⟩ := PolynomialMethods.growth_subalgebra.level_presentation_criterion w D C g complexity_select_option R₀ h_arg_2969
  obtain ⟨c₃, _ : c₃ ≤ PolynomialMethods.growth_subalgebra.TupleClosureAxioms R₀ 32, -, h₃⟩ := PolynomialMethods.growth_subalgebra.isi_100 w D C g complexity_select_option R₀ h_arg_2969
  obtain ⟨ν₁, c₄, _, h₄⟩ := exists_prime_threshold_for_weight_differences h_arg_2969.2.2.1 hT.1 d.σ hc
  obtain ⟨h_loc_8047, _, -, h₅, -⟩ := exists_positive_level_bound d.σ h_arg_2969.2.2.1 hT.1
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_loc_8047 + 8, by beta_reduce; omega, by omega, ?_⟩
  clear hT h_arg_2969
  refine And.right (a := True) ⟨trivial, fun p _ e u l F exists_unique_adic_variable_lift i f exists_valuation_comparison_family => ?_⟩
  obtain ⟨a1, a2⟩ := h₂ p e u (by omega)
  have nm : NormalizedWeightCoordinates e := h₃ p e u (by omega)
  subst u
  have t : RationalBoxApproximation e := ⟨w, d, a1⟩
  replace d := t.d
  replace h₄ := fun a b => h₄ a b _ p e.v.hp.1 (by omega) (prime_cast_residue_eq_zero w e.toLoc)
  have fr := (frame_iff_differential_system (s := e.toHomogeneousMonomialCircuit)).1 exists_unique_adic_variable_lift.fr.1
  have q := d.surjective_intertwiner_of_projection fr exists_unique_adic_variable_lift.fr.2.2
  obtain ⟨V, stable_under_fiber_extension⟩ := q.stable_under_fiber_extension
  obtain ⟨k, a₀⟩ := q.row i
  have f₀ := q.exists_definable_point a₀ f
  obtain ⟨s, r, translated_coordinate_estimate, permuted_coordinate_valuation_gap⟩ := d.mem_of_iterate_smul_relation (fun o f => (matrix_transform_bound_mono_1 D _ _ _ _ complexity_select_option d o f).2) ⟨d.σ, hc, hh, by simp, by simp⟩ f₀
  obtain ⟨⟨σ₁, not_countable_image_ball⟩, W, tez_100, twm_100, analytic_tensor_entry⟩ := matrix_transform_bound_mono_1 D _ _ _ _ complexity_select_option d k f₀
  obtain ⟨k₁, r₁⟩ := d.exists_linear_relation_witness σ₁ k
  have f₁ := (d.sj σ₁).weight_ne_zero_of_entry_ne_zero r₁ f₀
  obtain ⟨T, matrix_comparison_of_valuative_condition, hT⟩ := rk D _ _ _ _ s op m ν h k₁ d r f₁ (fun z => not_countable_image_ball (by rw [d.semilinear_image_eq_smul_column r₁ f₀, map_smul, z, smul_zero])) fun a =>
    (permuted_coordinate_valuation_gap a).trans ⟨fun ⟨_, u⟩ => ⟨_, d.anticommutation_trans u (d.anticommutation_symm r₁ f₀) f₁⟩, fun ⟨_, u⟩ => ⟨_, d.anticommutation_trans u r₁ f₀⟩⟩
  obtain ⟨π, cd, h_loc_14093, h_loc_9111, h_arg_10715⟩ := proj_comp_smul_add (mul_ad_eq_zero_of_weights e.hH.1) (W := W.map (bounded_weighted_family_estimate e F).mulVecLin) (by
    rintro x _ ⟨y, u, rfl⟩
    obtain ⟨x, rfl⟩ := fr.lie_bracket_intertwining x
    exact ⟨_, tez_100 x y u, fr.lm x y⟩)
  obtain ⟨π, rfl⟩ := h₁ p e.toLoc (by omega) (Finset.univ.filter fun j => π *ᵥ antilinear_part_eq j = antilinear_part_eq j) π ⟨cd, fun j u => by
    split_ifs with a
    · exact (Finset.mem_filter.1 a).2
    have b := h_loc_9111 _ (h_loc_14093 (antilinear_part_eq j))
    conv_lhs at b => rw [cd.homogeneous_gradient_estimate e.hH.1 u, mulVec_smul]
    exact by_contra fun z => a (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [cd.homogeneous_gradient_estimate e.hH.1 u, smul_left_injective ℂ z (b.trans (one_smul _ _).symm), one_smul]⟩)⟩
  have valuation_bound_polynomial_eval : ∀ j a, witt_linear_map e.toLoc ((π *ᵥ Pi.single j 1) a) = (π.map (witt_linear_map e.toLoc) *ᵥ antilinear_part_eq j) a := fun j a => by simp
  have trace_mul_nilpotent_eq_zero : AuxiliaryHypotheses e.H π i := ⟨eq_of_weighted_matrix_eq ((action_mul_apply _ _).trans (ext_iff_mulVec.2 fun x => (mulVec_mulVec _ _ _).symm.trans (h_loc_9111 _ (h_loc_14093 x)))),
    fun y => eq_of_weighted_matrix_eq (by
      rw [action_mul_apply, action_mul_apply, show bounded_weighted_family_estimate e (ad e.H.L e.W y) = ad e.H.L ℂ (witt_linear_map e.toLoc ∘ y) from Matrix.ext fun a b =>
        show witt_linear_map e.toLoc _ = _ by simp [ad, Matrix.sum_apply]]
      exact (cd _).eq), funext fun a => eq_zero_of_witt_linear_map_eq_zero e.toLoc (by
        rw [valuation_bound_polynomial_eval, h_loc_9111 _ ((Submodule.smul_mem_iff _ a₀).1 ⟨_, twm_100, (mulVec_mulVec _ _ _).trans (q.homogeneous_gradient_estimate a₀ f)⟩)]
        by_cases b : a = i <;> simp [b])⟩
  obtain ⟨h_loc_4676, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (exists_nonarchimedean_approximation.2 p e.toLoc (by omega)).2.2
  obtain ⟨two, exists_ring_maps_with_nilpotent_images⟩ := (residue_ne_zero_iff_isUnit (2 : e.W)).1 (by
    simpa [map_ofNat] using int_cast_ne_zero_of_nat_abs_lt e.v.hp.1 (prime_cast_residue_eq_zero w e.toLoc) two_ne_zero (by omega))
  have projective_line_zero_count : ∀ (j : ℤ), residue e.W (two ^ j).1 = 2 ^ j ∧ e.valuation_ring_endomorphism (two ^ j).1 = (two ^ j).1 := fun j =>
    ⟨by rw [← map_ofNat (residue e.W) 2, ← exists_ring_maps_with_nilpotent_images]; exact (congrArg Units.val (map_zpow (Units.map (residue e.W : e.W →* ResidueField e.W)) two j)).trans
          (Units.val_zpow_eq_zpow_val _ _),
      congrArg Units.val ((map_zpow (Units.map (e.valuation_ring_endomorphism : e.W →* e.W)) two j).trans (congrArg (· ^ j) (Units.ext (by simp [exists_ring_maps_with_nilpotent_images, map_ofNat]))))⟩
  obtain ⟨y, distinguished_field_element_1, g, g1, ζ, ε, mixed_anticommutator_eq_scaled_delta, y2, e1, e2⟩ := t.exists_independent_subfamily_span_eq r permuted_coordinate_valuation_gap translated_coordinate_estimate exists_nonarchimedean_approximation (by omega) (fun o u => (h₅ (r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o u))).trans_lt (by omega))
    (fun o => if o = k then h_loc_4676 else two ^ (e.H₀.wt o ⬝ᵥ ν₁)) (fun o => if o = k then -1 else 1) (fun o u => by
      split_ifs
      · exact ⟨by simpa using map_zeta_ratio_inv_action, fun z => ((determinant_product_equations_of_fintype 4 fun a => by have := Int.le_of_dvd four_pos a; omega).map (residue e.W)).ne_zero (by
          simp [zpow_ofNat, z])⟩
      have : sum_mul_map_sub_sum e.H₀ ν (o, op o, ∅, 1) = (4 : ℤ) • e.H₀.wt o := by rw [sum_mul_map_sub_sum, (r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o u)).exi_106, Finset.sum_empty]; module
      exact ⟨by simpa using (projective_line_zero_count _).2, fun z => h₄ _ (this ▸ smul_ne_zero four_ne_zero (r.definable_coordinate_bounds o u)) (by
        rw [← z, (projective_line_zero_count _).1, ← zpow_natCast, ← _root_.zpow_mul, mul_comm]; exact congrArg _ (this ▸ smul_dotProduct _ _ _))⟩) a2
  obtain ⟨θ₁, u₁, -, evr_100, blm_100, def_100, par_102, auxiliary_height_bound, -⟩ := t.exists_rational_intertwiner_of_weight_vanishing r permuted_coordinate_valuation_gap translated_coordinate_estimate hT nm (finset_spec := (2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) (fun a σ u => by
    obtain ⟨o, v, b⟩ := (permuted_coordinate_valuation_gap a).2 ⟨σ, u⟩
    have : e.H₀.wt o ⬝ᵥ ((2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) = 0 := by
      rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_single_of_mem o v fun o' a b => by rw [dotProduct_smul, r.dot_singleton_coordinate v a b.symm, smul_zero],
        dotProduct_smul, dotProduct_smul, (r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o v)).two, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    rcases b with rfl | rfl
    exacts [this, by rw [(r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o v)).exi_106, neg_dotProduct, this, neg_zero]]) (b := two) (by simp [exists_ring_maps_with_nilpotent_images, map_ofNat])
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := coefficient_property_of_finite_expansion w e.toLoc r translated_coordinate_estimate (by omega) h₄ (ε := ε) (ζ := ζ) blm_100 (fun v => ((residue_eq_iff_dvd_sub w e.toLoc).2 (def_100 v)).trans (projective_line_zero_count _).1) par_102 determinant_product_equations_of_fintype
    (fun o u b => by simpa [b, (projective_line_zero_count _).1] using e1 o u) (by simpa using e1 k translated_coordinate_estimate)
  have γ := (exists_uniform_factorial_threshold d.σ).1
  obtain ⟨g', g2, gg⟩ := binary_lie_comparison_property.exists_right_inverse γ.toPairedRepresentationBounds g1
  have le : U e.H₀ e.w.V.toSubring {v | ∃ a σ, CanonicalAnticommutationRelations e.P₀ σ a k ∧ e.H₀.wt a = v} ≤ G e.H₀ ⊤ e.w.V.toSubring :=
    root_submonoid_le fun i a _ _ c => root_element_mem_1 a (AddSubgroup.mem_top _) c
  have lm := d.period_embedding_of_projective_criterion.mul (local_bounds_iff_integral_multiple.2 (γ.product_automorphism_of_fixed_vectors (le g1)).2)
  have pp : e.P₀ * g * (g' * e.P₀⁻¹) = 1 := binary_lie_comparison_property.mul_reverse_mul_eq_one d.r gg
  have h_loc_7498 := mul_eq_one_comm.1 pp
  have bounded_relation_complexity_of_section_coordinate := fun σ => exists_intermediate_field_with_indep_generators r lm pp (fun o => Units.map (witt_linear_map e.toLoc : e.W →* ℂ) (ζ o)) fun o u => by simpa using e2 σ o u
  rw [show diagonal _ = bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ fun j => ∏ o ∈ s, ζ o ^ ν o j) by
    rw [map_witt_units, exists_uniform_fixed_space_bounds]; simp only [map_prod, map_zpow, monomial_product_eq_dot_product]] at bounded_relation_complexity_of_section_coordinate
  have ra' : ∀ σ : InvariantTensorStabilizer, (e.P₀ * g * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹)).map σ =
      e.P₀ * g * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹) := fun σ => by
    rw [← binary_lie_comparison_property.germ_map_mul_1, action_mul_apply, ← mul_assoc (_ * g), mul_assoc _ g, ← (auxiliary_height_bound g g1).eq, ← mul_assoc e.P₀, ← evr_100, mul_assoc (intermediate_field_of_polynomial_hypotheses θ₁), mul_assoc (intermediate_field_of_polynomial_hypotheses θ₁),
      mul_assoc (intermediate_field_of_polynomial_hypotheses θ₁), Matrix.map_mul, bounded_relation_complexity_of_section_coordinate, show (intermediate_field_of_polynomial_hypotheses θ₁).map σ = intermediate_field_of_polynomial_hypotheses θ₁ from Matrix.ext fun i j => map_ratCast σ (θ₁ i j)]
  generalize (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j) = u at *
  have c := t.exists_uniform_residue_bound (A := e.w.V.toSubring) (witt_linear_map_mem e.toLoc)
  have ite_101 : IsUnit (2 : e.w.V.toSubring) := map_ofNat e.ι 2 ▸ (exists_ring_maps_with_nilpotent_images ▸ two.isUnit).map e.ι
  have en : ∀ u i j, (e.P₀ * g * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ u) * (g' * e.P₀⁻¹)) i j ∈ e.w.V.toSubring := fun u =>
    matrix_mul_entry_mem (matrix_mul_entry_mem (matrix_mul_entry_mem c.1 (matrix_entry_mem_1 ite_101 (le g1))) fun _ _ => witt_linear_map_mem e.toLoc _) (matrix_mul_entry_mem (matrix_entry_mem_1 ite_101 (le g2)) c.2)
  obtain ⟨θ', t1, t2, matrix_submodule_bound_combined⟩ := exists_integral_regular_representation D p e.w _ _ y distinguished_field_element_1 e.v.hp.1 (local_bounds_iff_integral_multiple.1 ((lm.mul (local_bounds_iff_integral_multiple.2 (map_witt_units e.H₀ u ▸ binary_lie_comparison_property.torus_action_is_parabolic _))).mul (lm.exi_104 pp))) (by
    rw [mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), h_loc_7498, one_mul, ← mul_assoc (bounded_weighted_family_estimate e _), ← action_mul_apply, binary_lie_comparison_property.germ_inverse_identities,
      show bounded_weighted_family_estimate e (1 : transform_compatible D.n e.W) = 1 from map_one (witt_linear_map e.toLoc).mapMatrix, one_mul, pp]) ra' (by
    rw [mixed_anticommutator_eq_scaled_delta, mulVec_mulVec _ e.P₀, ← mulVec_mulVec _ _ (g' * _), mulVec_mulVec _ (g' * _), h_loc_7498, one_mulVec, ← mulVec_mulVec, map_witt_units,
      fixed_space_matrix_mul_vec (d.coeff_add_2 (M.block_mem_of_residue e.exi_138.1.2.2))]) fun i j => ⟨en u i j, en u⁻¹ i j⟩
  obtain ⟨g₀, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := q.conditional_height_data (root_submonoid_le (fun i a b _ _ => root_element_mem a b (Subring.mem_top _)) g2)
  have polynomial_bound_of_joint_filtration : g₀ * bounded_weighted_family_estimate e F = bounded_weighted_family_estimate e F * (e.P₀ * (g' * e.P₀⁻¹)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, level_subgroup_of_matrix_and_polynomial, Matrix.mul_assoc, Matrix.mul_assoc, d.r, Matrix.mul_one]
  have valuation_bound_weighted_family : ∀ u, bounded_weighted_family_estimate e F * e.P₀ * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ u) = bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H fun k => exi_103 u (V k)) * (bounded_weighted_family_estimate e F * e.P₀) := fun u => by
    rw [map_witt_units, map_witt_units, stable_under_fiber_extension.exists_uniform_fixed_space_bounds]
    exact congrArg (exists_uniform_fixed_space_bounds e.H · * _) (funext fun k => Units.ext (map_unit_word _ _ _).symm)
  obtain ⟨i', m', ν', ci⟩ := e.hH.1.lie_compatible_of_orthogonal_splitting f
  clear h₁ h₂ h₃ h₄ a1 a2 e1 e2 bounded_relation_complexity_of_section_coordinate ra' en c evr_100 blm_100 def_100 par_102 auxiliary_height_bound projective_line_zero_count hc hh
  refine ⟨T, θ', fun j => (exi_103 u (e.H.wt j ᵥ* V)).1, π, y, ⟨distinguished_field_element_1, mem_real_span_of_rational_duals.2 fun φ => ?_⟩, g₀, lift_compatibility_of_intertwining, matrix_comparison_of_valuative_condition, trace_mul_nilpotent_eq_zero, ⟨t2, matrix_submodule_bound_combined, frame_iff_differential_system.2 (fr.exists_alg_equiv_of_fixed_values ((exists_uniform_factorial_threshold e.hH.1).1.product_automorphism_of_fixed_vectors lift_compatibility_of_intertwining)
    (local_bounds_iff_integral_multiple.1 (lm.mul (d.period_embedding_of_projective_criterion.exi_104 d.r))) (by rw [mul_assoc, ← mul_assoc _ e.P₀, d.affine_lie_morphism_of_torsion_fixed, one_mul, pp]) (by simp only [mixed_anticommutator_eq_scaled_delta, ← mulVec_mulVec]) polynomial_bound_of_joint_filtration), ?_,
      fun a b ne => ?_, fun a z => by simp [z, binary_lie_comparison_property.unit_product_zero], fun a => ?_⟩, ⟨i, trace_mul_nilpotent_eq_zero, by simpa only [← stable_under_fiber_extension i k a₀] using mul_vec_eq_zero_of_det_ne_zero⟩, fun ν₂ b exists_bounded_integer_kernel_generators exists_subst_hom_preserving_constant => ?_⟩
  · convert mem_cell_iff_scaled_bounds.1 (hT ▸ y2) (φ.comp (reLm.restrictScalars ℚ)) using 1
    exact funext fun j => by simp [block_mem_lie_algebra_iff]
  · rw [polynomial_bound_of_joint_filtration, t1, Matrix.mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), h_loc_7498, one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, valuation_bound_weighted_family]
    simp only [exists_uniform_fixed_space_bounds, weighted_sum_comp_vec_mul, Matrix.mul_assoc]
  · obtain ⟨a', x1⟩ := q.row a
    obtain ⟨b', deformed_anticommutator⟩ := q.row b
    simpa only [← stable_under_fiber_extension _ _ x1, ← stable_under_fiber_extension _ _ deformed_anticommutator] using s2 a' b' fun z => ne (q.row_weight_eq_of_column_weight_eq x1 deformed_anticommutator z)
  · obtain ⟨b, x1⟩ := e.hH.1.weight_reflection_mem ci ⟨a, rfl⟩
    refine ⟨b, ?_, Fin.ext (Int.natCast_inj.1 ?_)⟩
    · beta_reduce
      rw [s1, x1, cusp_projection_eq, sub_vecMul, smul_vecMul, ← stable_under_fiber_extension i k a₀, ← dotProduct_mulVec, q.local_orbit_comparison stable_under_fiber_extension a₀ ci (r.homogeneous_triple_comparison k f₀)]
    · rw [← e.hH.2.2, ← e.hH.2.2, x1, dot_product_reflection, exists_valuation_comparison_family, mul_zero, sub_zero]
  obtain ⟨finset_spec, rfl, x1, -⟩ := q.lift stable_under_fiber_extension ν₂
  obtain ⟨θ, v, v1, v2, v3, le_mul_pow_succ_of_div_le, -, integer_height_one_prime, v6, h_le_5573⟩ := t.exists_rational_intertwiner_of_weight_vanishing r permuted_coordinate_valuation_gap translated_coordinate_estimate hT nm (finset_spec := finset_spec) (fun a σ u => by
    have x0 := (stable_under_fiber_extension.dot_singleton_coordinate a₀ finset_spec).trans exists_bounded_integer_kernel_generators.1
    rcases analytic_tensor_entry σ with ⟨o, z, deformed_anticommutator, cubic_parameter_bound⟩ | deformed_anticommutator
    · obtain rfl := d.weight_partner_unique u (d.anticommutation_of_bounded cubic_parameter_bound) f₀
      exact deformed_anticommutator.elim (fun deformed_anticommutator => deformed_anticommutator ▸ x0) fun deformed_anticommutator => by rw [binary_lie_comparison_property.weight_dot_eq_neg_of_add_eq_zero deformed_anticommutator, x0, neg_zero]
    by_cases! o : ∃ j, (bounded_weighted_family_estimate e F * e.P₀) j a ≠ 0
    · obtain ⟨j, o⟩ := o
      refine (stable_under_fiber_extension.dot_singleton_coordinate o finset_spec).trans (exists_bounded_integer_kernel_generators.2 j (funext fun b => eq_zero_of_witt_linear_map_eq_zero e.toLoc ((valuation_bound_polynomial_eval j b).trans ((congrFun (h_arg_10715 _ ?_) b).trans (map_zero _).symm))))
      rintro _ ⟨z, cubic_parameter_bound, rfl⟩
      have := fr.lm (S σ (e.P₀ *ᵥ antilinear_part_eq k)) z
      rw [deformed_anticommutator z cubic_parameter_bound, mulVec_zero, d.semilinear_image_eq_smul_column u f₀, mulVec_smul, mulVec_mulVec, q.homogeneous_gradient_estimate o (q.weight_ne_zero_of_entry_ne_zero o ((d.sj σ).weight_ne_zero_of_entry_ne_zero u f₀)), smul_smul, map_smul,
        LinearMap.smul_apply] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (mul_ne_zero u o)
    · exact x1 a (funext fun j => by simpa using o j)) exists_subst_hom_preserving_constant
  refine ⟨θ, _, tendsto_padic_of_pow_dvd_sub (u := fun k => exi_103 v (V k)) fun k => map_weighted_sum_of_fixed v3 _, v1, ?_, fun a a' => ?_, rat_matrix_map_injective ?_, v6, h_le_5573⟩
  · rw [← Matrix.mul_one (_ * intermediate_field_of_polynomial_hypotheses θ), ← d.r, ← Matrix.mul_assoc, Matrix.mul_assoc _ (intermediate_field_of_polynomial_hypotheses θ), v2, ← Matrix.mul_assoc, valuation_bound_weighted_family, action_mul_apply, Matrix.mul_assoc,
      Matrix.mul_assoc, d.r, Matrix.mul_one]
  · rw [exists_uniform_fixed_space_bounds, WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, diagonal_sub, diagonal_apply, pow_one, Ideal.mem_span_singleton]
    split_ifs
    exacts [by rw [weighted_sum_comp_vec_mul, dotProduct_mulVec]; exact le_mul_pow_succ_of_div_le _, dvd_zero _]
  · have deformed_anticommutator : intermediate_field_of_polynomial_hypotheses θ = e.P₀ * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ v) * e.P₀⁻¹ := by rw [← v2, mul_assoc, d.r, mul_one]
    have cubic_parameter_bound : Commute (bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ v)) (bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ u)) := by
      change _ * _ = _ * _
      rw [← action_mul_apply, ← action_mul_apply, binary_lie_comparison_property.germ_map_mul_1, binary_lie_comparison_property.germ_map_mul_1, mul_comm]
    have delta_le_initial_mul_pow_two := (((integer_height_one_prime g g1).mul_right cubic_parameter_bound).mul_right (integer_height_one_prime g' g2)).eq
    rw [matrix_lift_mul_2, matrix_lift_mul_2, t1, deformed_anticommutator]
    linear_combination (norm := noncomm_ring) e.P₀ * delta_le_initial_mul_pow_two * e.P₀⁻¹            + e.P₀ * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ v) * d.affine_lie_morphism_of_torsion_fixed * g * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ u) * g' * e.P₀⁻¹ -
      e.P₀ * g * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ u) * g' * d.affine_lie_morphism_of_torsion_fixed * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ v) * e.P₀⁻¹
end finite_scale_index.period_coordinate_list.MatrixModules
