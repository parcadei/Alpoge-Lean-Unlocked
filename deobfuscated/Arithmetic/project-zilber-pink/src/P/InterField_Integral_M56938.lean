import P.BracketQuadraticFormLe_M12900

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.PlaneCurveParametrizationData
open Matrix Complex finite_scale_index.L finite_scale_index.ClosedProjectiveEmbedding W Ab PadicInt IntermediateField
open IntegralExtensions.M hiding map_matrix_ad map_matrix_mul_vec_1
open IntegralExtensions (InvariantTensorStabilizer CompatibleLevelCorrespondences matrix_condition_quadratic_update)
open E (Equ_100)

theorem gen (l1 : SiegelGeometry.coefficientNorm_1) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (base : SiegelGeometry.absolute_value_hypothesis) (a1 : SiegelGeometry.unlikely_intersection_height_bound_2) (pulled_back_operator_condition : SiegelGeometry.finite_place_chordal_distance_properties.integral_extension_condition_3) (c2 : MatrixSubmoduleGeometry.automorphic_period_and_dual_lattice_laws) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy)
    (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (local_condition_of_not_dvd : fib_100.polynomial_analyticity_condition_1) (hk : fib_100.siegel_uniformization_of_galois_compatibility) (zero_free_polydisc_iff_ring_bifiltration : fib_100.ClosedProjectiveEmbedding) (sk : fib_100.valuation_extension_condition_9) (fin : has_prescribed_valuation_exponents.complex_family_condition) (S : DerivationEmbeddingInvariance) : product_locus_dimension_of_prime_valuations S := by
  intro _ _ fx eta_100 pl exists_injective_matrix_extension re sp _ s0 ht rk measure_estimate_of_continuous_graph norm_bound_operator_action D y k l hl P i U 𝔢 d
  have pair_eq_code_of_equality : ∀ c : ℂ, (∀ σ : InvariantTensorStabilizer, σ c = c) → ∃ q : ℚ, (q : ℂ) = c := fun c h => by
    obtain ⟨k', _, -, r, m⟩ := f1 ⊥ Unit (fun _ => c) {fun _ => c} fun σ _ => Finset.mem_singleton.2 (funext fun _ => h σ)
    rw [IntermediateField.finrank_bot, Finset.card_singleton] at r
    exact IntermediateField.mem_bot.1 ((IntermediateField.finrank_eq_one_iff.1 (r.antisymm Module.finrank_pos)).le (m ()))
  obtain ⟨-, m, -, kl⟩ := (exists_injective_matrix_extension D).choose_spec y i.1
  obtain ⟨g₀, -, ρ₀, τ₀, i₀, r, u₀, c₀⟩ := (re D).choose_spec y U 𝔢 d
  obtain ⟨c, measure_estimate_of_continuous_graph⟩ := measure_estimate_of_continuous_graph D g₀
  obtain ⟨g, -, ρ, τ, j, k₁, h, le, f₁, -, int, measure_estimate_of_continuous_graph⟩ := measure_estimate_of_continuous_graph y k U _ ρ₀ τ₀ i₀ r i u₀ c₀ (count_le_succ_height_mul_pi D U y d.2.1.1).1.choose_spec
  refine flat_bound_of_surjective_tests fx pair_eq_code_of_equality d m (kl _ _ d).1 (kl _ _ d).2.1 h (norm_bound_operator_action D y k l P i).2.1 (norm_bound_operator_action D y k l P i).1.1 (fun x p =>
    Set.mem_of_eq_of_mem (comp_rat_cast_eq P.j x).symm (finite_evaluation_comparison P eta_100 (rk D y k 𝔢 i d.1 l x p))) (exc_101 P eta_100 pl fin ht i)
    (fun N B n1 power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power eight_mul_sq_le_add_three_cube mixed_sum_le_cube => ?_) _ rfl
  have mk : ∀ σ ∈ BoundedAnalyticChart k₁, ∃ (a : transform_compatible D.n ℤ_[l]), ∃ u v, CompatibleLevelCorrespondences (S.C D) σ y y a ∧ (S.C D).GaloisLevelCompatibility σ y y u ∧ SiegelGeometry.GaloisLevelCompatibility σ τ τ v ∧
      SiegelGeometry.congruent_at_prime 3 (v 3) 1 ∧ FiltrationPairAgreement U ρ u v := fun σ s => by
    obtain ⟨a, u, p⟩ := exists_compatible_level_endomorphism (p := l) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z m => s z (le m)
    obtain ⟨v, q⟩ := measure_estimate_of_continuous_graph σ u s p.1
    exact ⟨a, u, v, ⟨u, p⟩, p.1, q⟩
  obtain ⟨D', ρ', π, s⟩ := s0 g
  have := adjoin.finiteDimensional ((S.C D').base 3 three_pos dvd_rfl).2.isIntegral
  have unit_equation_ratio_height_le : (S.C D').ζ 3 ∈ k₁ ⊔ ℚ⟮(S.C D').ζ 3⟯ := le_sup_right (a := k₁) (mem_adjoin_simple_self _ _)
  obtain ⟨k₃, f₃, h_loc_13081, -, r₃⟩ := f1 (k₁ ⊔ ℚ⟮(S.C D').ζ 3⟯) (_ × _) (fun p => (S.C D').θ 3 (π τ) p.1 / (S.C D').θ 3 (π τ) p.2) {_}
    fun σ p => Finset.mem_singleton.2 (funext fun q => by
      obtain ⟨-, -, v, -, -, v1, v2, -⟩ := mk σ fun a m => p a (le_sup_left (a := k₁) m)
      obtain ⟨-, ⟨w, m, -⟩, -⟩ := exists_different_witness P s (C := S.C D') hk zero_free_polydisc_iff_ring_bifiltration sk (p _ unit_equation_ratio_height_le) v1 v2 (exists_common_annihilating_polynomial v1).choose_spec
      exact (map_div₀ σ _ _).trans (fib_100.descends_to_subfield.ratio_eq_of_homogeneous_elimination_1 (((S.C D').ex 3 σ three_pos dvd_rfl (p _ unit_equation_ratio_height_le)).2 _ _ w m
        ((S.C D').wf _ _ _ _ m).2.2.1).2.2 q.1 q.2).symm)
  have i' : (S.C D').GeneratedFunctionAlgebra k₃ (π τ) := ⟨s.2.2.2.2.1.1 h.re.2.1, f₃, h_loc_13081 unit_equation_ratio_height_le, fun a b => r₃ (a, b)⟩
  obtain ⟨E, even_coordinate_form, dp⟩ := deep l fin i
  obtain ⟨E', h_loc_19428, h_diff_66⟩ := deep l fin i'
  obtain ⟨k₄, f₄, op⟩ := exists_finite_equivariant_algebra l1 exists_square_decomposition_of_quartic base a1 pulled_back_operator_condition c2 f1 (k := k₁) (τ := τ) ⟨f₁, fun σ p => let ⟨_, _, v, q⟩ := mk σ p; ⟨v, q.2.2.1⟩⟩
    (weighted_derivative_sequence (p := l) (j := 2))
  have admissible_polynomial_family_estimate : ∀ {k k' : Equ_100}, k ≤ k' → BoundedAnalyticChart k' ≤ BoundedAnalyticChart k := fun e _ p a m => p a (e m)
  obtain ⟨t, -, st⟩ := (sp g).choose_spec (k₃ ⊔ k₄ ⊔ (E ⊔ E')) τ (res_100 h.re) ⟨inferInstance, fun σ p =>
    (op σ (admissible_polynomial_family_estimate (le_sup_right.trans le_sup_left) p)).imp fun _ => And.left⟩ (ultrafilter_bounded_restriction l1 h.re) (restrict_representation_le_weighted_submodule count_le_succ_height_mul_pi h ((lie_normalizer_reduction_1 D U y).2 d.2.1).2.1
      ((le_sup_right.trans d.2.2.1.le).trans (le_sup_right.trans m.ge)))
  have k := frobenius_semilinear_generation P l1 exists_square_decomposition_of_quartic (U := U) (ρ := ρ) st (W := B.toSubmodule.restrictScalars P.O) fun σ p _ _ => by
    have p₃ := admissible_polynomial_family_estimate (le_sup_left.trans le_sup_left) p
    have p₁ := admissible_polynomial_family_estimate (le_sup_left.trans h_loc_13081) p₃
    obtain ⟨v, v1, v2, v3⟩ := op σ (admissible_polynomial_family_estimate (le_sup_right.trans le_sup_left) p)
    obtain ⟨b, hb⟩ := exists_common_annihilating_polynomial (l := l) v1
    obtain ⟨e, he⟩ := exists_difference_eq_prime_pow_smul ((hb 2).trans ((SiegelGeometry.finite_place_chordal_distance_properties.congruent_iff_reduction_eq_1.1 v3).trans ((map_one _).trans (map_one _).symm)))
    obtain ⟨Λ, lb⟩ := (eta_100 l _ P.j).1 (b.map Coe.ringHom) fun a a' => by
      rw [← map_one (Coe.ringHom (p := l)).mapMatrix, ← RingHom.mapMatrix_apply, ← map_sub, he]
      change ‖(l : ℤ_[l]) ^ 2 * e a a'‖ ≤ _
      rw [norm_mul, norm_pow, PadicInt.norm_p, inv_pow]
      exact mul_le_of_le_one_right (by positivity) (norm_le_one _)
    obtain ⟨evr_100, -, blm_100⟩ := (eta_100 l _ P.j).2.1 _ _ lb
    obtain ⟨a, u, w, map_tensor_action_1, mu, tez_100, twm_100, integral_projection_criterion⟩ := mk σ p₁
    obtain ⟨x, x1, -, deformed_anticommutator⟩ := exists_adjoint_update P eta_100 map_tensor_action_1 (admissible_polynomial_family_estimate le p₁) (dp σ (admissible_polynomial_family_estimate (le_sup_left.trans le_sup_right) p) a map_tensor_action_1)
    obtain ⟨a', ma', exists_ring_maps_with_nilpotent_images⟩ := exists_different_witness P s (C := S.C D') hk zero_free_polydisc_iff_ring_bifiltration sk (p₃ _ i'.2.2.1) v1 v2 hb
    obtain ⟨x', mixed_anticommutator_eq_scaled_delta, -, y2⟩ := exists_adjoint_update P eta_100 ma' p₃ (h_diff_66 σ (admissible_polynomial_family_estimate (le_sup_right.trans le_sup_right) p) a' ma')
    refine ⟨b, ⟨v, v1, v2, hb⟩, mul_vec_mem_of_mem_adjoin (B := B) (s := {Λ}) P.j (fun _ e => e ▸ mixed_sum_le_cube _ (rational_descent_of_invariant_bounds s pair_eq_code_of_equality v1.src n1 power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power eight_mul_sq_le_add_three_cube ((norm_bound_operator_action D' _ k₃ l P i').1.1 y2)
      (exists_primitive_root_and_splitting P mixed_anticommutator_eq_scaled_delta blm_100 fun z _ => ⟨mem_cell_iff_scaled_bounds.2 fun _ => trivial, exists_ring_maps_with_nilpotent_images z⟩)) _ deformed_anticommutator (exists_primitive_root_and_splitting P x1 blm_100 fun z q => ⟨completion_limit_of_lie_relations P local_condition_of_not_dvd d.2.1 map_tensor_action_1 q,
        lie_map_preserves_pairing P local_condition_of_not_dvd d.2.1 c.factorial_ne_zero int map_tensor_action_1 mu (prime_power_coordinate_bound l1 exists_square_decomposition_of_quartic ⟨v, v1, v2, hb⟩ tez_100 twm_100) integral_projection_criterion z q⟩))
      (evr_100 ▸ Algebra.self_mem_adjoin_singleton _ _)⟩
  refine (polynomial_embedding_mem (W := B.toSubmodule.comap (matrix_lattice_of_coprime_level ρ ℂ))).2 fun a p => ?_
  obtain ⟨A, e⟩ := int a p
  have q := polynomial_embedding_mem.1 le_rfl a p
  have := k _ (Submodule.smul_mem _ (c.factorial : ℂ) q) fun u v => by
    rw [map_smul, ← complex_lift_reduction, complex_coordinates_of_rat, matrix_extension_rat_cast]
    exact Set.mem_of_eq_of_mem (by simpa [SiegelGeometry.exists_derivation_over_algebraic_extension] using (congrArg (fun M => (M u v : ℂ)) e).symm) (intCast_mem P.O (A u v))
  rw [map_smul, smul_smul] at this
  exact (B.toSubmodule.smul_mem_iff (mul_ne_zero (Nat.cast_ne_zero.2 st.1.1.ne') (Nat.cast_ne_zero.2 c.factorial_ne_zero))).1 this

end finite_scale_index.BinaryPolynomial_1.PlaneCurveParametrizationData
