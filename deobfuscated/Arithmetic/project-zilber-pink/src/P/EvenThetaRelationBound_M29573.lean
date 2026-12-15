import P.FieldRangeLeOfRatiosGenerate_M97992
import P.AssembleCoefficientData_M90647
import P.IsIntegralOfPrimeLocalTests_M01271

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.spanning_family_vanishing_criterion
open Matrix finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.dist_le_of_observable_family_close.T
open valuation_polynomial_data_1 (CompatibleLevelOperators ProjectiveRealization Is SurjectiveParabolicLieEndomorphism)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {ε : m.κ ≃ Fin (C.r 3)} {W : LocalEvaluationField D C s K}
  {ψ : W.F ≃+* T.F} {i : Fin (C.r 3)} {M p : ℕ} {b : W.F} {x : T.X} {y y' : complex_coordinate_condition D.n ℝ} {B : Subgroup T.G} {V : ValuationSubring ℂ}
  {l N : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} (A : W.LocalArithmeticCompatibility H N)
theorem even_theta_relation_bound {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (inertia_action_of_finite_order : admissible_weight.valuative_polynomial_condition) (star : admissible_weight.binary_polynomial_valuation_condition) (exists_integral_commutator_expansion : admissible_weight.polynomial_valuation_principle_2) (integral_field_realization_norm_of_coords : IntegralValuations.weighted_residue_transform) (partial_derivative_relations : ValuationLinearAlgebra.repeated_block_matrix) (off : valued_field_generation_condition) (polynomial_bound_of_canonical_heights : form_zero_locus_characterization) (a1 : uniform_lie_comparison)
    (a3 : root_pairing_trichotomy_2) (analytic_integral_condition_holds : integer_exponent_data.analytic_integral_condition_1) (transform_polynomial_pair : PolynomialMethods.M.kernel_vector_polynomial_valuation_condition_1 S) (all : PolynomialMethods.M.even_theta_integrality ℱ S) (admissible_weight_of_valuation : PolynomialMethods.M.polynomial_valuation_condition_12 ℱ) (valuation_bound_of_integrality : PolynomialMethods.M.mv_polynomial_valuation_criterion ℱ S) (sub_one_annihilates_and_commutes_ad : PolynomialMethods.M.parametrization_local_field_condition ℱ S) (small_range_observable : PolynomialMethods.M.padic_subfield_certificate_induction ℱ) (a2 : PolynomialMethods.M.binary_lie_comparison_property ℱ S)
    (nm : PolynomialMethods.M.finite_pair_index_1 ℱ S) (exists_weighted_intertwiner : PolynomialMethods.M.coefficient_data_finite_prime_condition ℱ) (cont_diff_at_smul_fderiv_apply : PolynomialMethods.M.stabilizer_lift_compatibility ℱ S) (iterate_two_pow_le_ack : PolynomialMethods.C.local_arithmetic_projection_conditions ℱ) : PolynomialMethods.M.assemble_coefficient_data (fun R => ℱ (ℱ R)) S := by
  intro D 𝔱 T o m x R exists_common_pullback_ring z₀ xs ε li
  have := pol_113.exi_103 exists_common_pullback_ring.1.1
  have := exists_common_pullback_ring.1.2.1.1
  have exi_138 := exists_common_pullback_ring.2.1
  have is := z₀.is
  have rat := xs.exists_intermediate_field_with_indep_generators
  have g_of_lefschetz_and_symmetric_operators := admissible_weight_of_valuation T m R z₀.lie_comparison_of_root_relations
  have valuation_specialization_of_integral_generator := valuation_bound_of_integrality D _ 3 T o m R z₀
  have al := fun p hp n v => PolynomialMethods.M.subgroup_coefficients_at_large_prime (all D D R exists_common_pullback_ring.1 exists_common_pullback_ring.1) (p := p) hp v n
  have up := small_range_observable T m R z₀.lie_comparison_of_root_relations.1
  replace a2 := a2 D _ 3 T o m R z₀ rfl
  have trace_mul_nilpotent_eq_zero := sub_one_annihilates_and_commutes_ad D _ 3 R exists_common_pullback_ring.1 z₀.arithmetic_function_family_of_intertwining (partial_derivative_relations D _ 𝔱 exi_138).1 exists_common_pullback_ring.2.2.1
  replace transform_polynomial_pair := transform_polynomial_pair D _ 3 T o m R z₀ rfl
  have delta_le_initial_mul_pow_two : m.cartier_image_condition (PolynomialMethods.M.exists_germ_in_orbit R) x := xs.analytic_growth_bound_of_local_estimates
  obtain ⟨s, l, H, ν, 𝒬, E₀, is_semisimple_ad_of_commuting, finite_closure_of_mul_sub_mul⟩ := exists_weighted_intertwiner D R exists_common_pullback_ring.1
  obtain ⟨R', _, N₀, padic_value_prime_zpow, _, -, exists_monic_division_degree_bound, iterate_two_pow_le_ack⟩ := iterate_two_pow_le_ack T D o _ m is _ ε (ℱ R) s l H ν 𝒬 E₀ is li (cont_diff_at_smul_fderiv_apply D _ 3 T o m R z₀) is_semisimple_ad_of_commuting finite_closure_of_mul_sub_mul
    (nm D _ R rfl exists_common_pullback_ring.1 3 z₀.arithmetic_function_family_of_intertwining).ζ
  have sh : scaled_measure_family.weighted_lie_basis_condition s H (-ν) := ⟨is_semisimple_ad_of_commuting.exists_uniformization_lattice.1, is_semisimple_ad_of_commuting.exists_uniformization_lattice.2.1, fun i => by rw [is_semisimple_ad_of_commuting.exists_uniformization_lattice.2.2, dotProduct_neg, neg_add_eq_sub]⟩
  have le : (PolynomialMethods.M.exists_germ_in_orbit R ≤ PolynomialMethods.M.exists_germ_in_orbit R' ∧ PolynomialMethods.M.exists_germ_in_orbit (ℱ R) ≤ PolynomialMethods.M.exists_germ_in_orbit R') ∧ PolynomialMethods.M.exists_germ_in_orbit (ℱ R) ≤ PolynomialMethods.M.exists_germ_in_orbit R' ∧ PolynomialMethods.M.exists_germ_in_orbit R ≤ PolynomialMethods.M.exists_germ_in_orbit R' := ⟨⟨PolynomialMethods.M.valuation_interval_bound, PolynomialMethods.M.valuation_interval_bound⟩, PolynomialMethods.M.valuation_interval_bound, PolynomialMethods.M.valuation_interval_bound⟩
  have k₀ : PolynomialMethods.M.exists_germ_in_orbit R' ≤ PolynomialMethods.M.exists_germ_in_orbit (ℱ (ℱ R)) := PolynomialMethods.M.valuation_interval_bound
  obtain ⟨W, ψ, sz, t, un, iterate_two_pow_le_ack⟩ := iterate_two_pow_le_ack
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, trace_matrix_mul_vec_eq_zero, measure_bound_at_eight⟩ := iterate_two_pow_le_ack id
  obtain ⟨g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups, continuous_polynomial_of_lie_reduction, matrix_bound_of_auxiliary_estimates, local_valuation_bound_holds_2, le_add_left_1, bracket_mem_second_step, transcendence_basis_specialization_step⟩ := a1 D _ s _ T o m ε W ψ l H N₀ t
  obtain ⟨h1, h2⟩ := a2 s _ ε W ψ l H N₀ t le.1.2
  obtain ⟨h3, a3⟩ := a3 D _ s _ T o m ε W ψ l H N₀ t f1 f2
  have A : W.LocalArithmeticCompatibility H N₀ := ⟨f1, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups, continuous_polynomial_of_lie_reduction, matrix_bound_of_auxiliary_estimates, local_valuation_bound_holds_2, le_add_left_1, bracket_mem_second_step, h1, h3, f2, map_ring_bifiltration_exp_mul_exp, h2, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, trace_matrix_mul_vec_eq_zero, measure_bound_at_eight⟩
  clear f1 f2 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine bracket_eq_zero_of_fixed bracket_map_of_fixed_vector trace_matrix_mul_vec_eq_zero measure_bound_at_eight g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration determinant_bounds_of_local_subgroups continuous_polynomial_of_lie_reduction matrix_bound_of_auxiliary_estimates local_valuation_bound_holds_2 le_add_left_1 bracket_mem_second_step h1 h2 h3 iterate_two_pow_le_ack
  have b := exists_integral_commutator_expansion T D D o 1 _ m ⟨1, orbit_approximation_even_scale⟩ is
  have nd : ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → PadicComplexValuation p → (¬ p ∣ 3 * Nat.card (GL (Fin D.n) (ZMod 3)) ∧ ℱ R < p ∧ ℱ R < p) ∧ ℱ R < p ∧ ℱ R < p :=
    fun p hp n v => have q := not_le.1 (mt (fun h => (hp.dvd_factorial.2 h).trans exists_monic_division_degree_bound) n)
      ⟨⟨((PolynomialMethods.M.eventually_mem_of_pos pol_113 R D.n three_pos :) p hp q v.V v.lt).2 3 Nat.prime_three dvd_rfl, q, q⟩, q, q⟩
  have exi_119 : ∀ d, 0 < d → ThresholdIndexedPath (3 * d ^ 2) := fun d h => ⟨by positivity, dvd_mul_right _ _⟩
  refine ⟨s, l, H, -ν, N₀, _, W, sh, ⟨PolynomialMethods.M.projective_field_condition_mono_1 is_semisimple_ad_of_commuting.sz.1 (pol_113.m768693 _), padic_value_prime_zpow, k₀, sz⟩, (Nat.factorial_dvd_factorial (by omega)).trans exists_monic_division_degree_bound, le.1.1, A, fun p hp n v d hd => ?_, transcendence_basis_specialization_step, fun p hp n v r m₀ δ exists_uniform_exponent_for_matrix_coefficients => ?_⟩ <;>
    obtain ⟨⟨p0, p1, p2⟩, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := nd p hp n v
  · obtain ⟨B, L, q, u⟩ := b.2.2.2.2 _ (exi_119 d hd.1).1 (exi_119 d hd.1).2
    exact ⟨a3 _ _ B (exi_119 d hd.1) (valuation_eq_one_of_not_dvd_1 hp v.lt n) L (inertia_action_of_finite_order T m _ p (g_of_lefschetz_and_symmetric_operators p hp p1 _ v.lt) B q (u p hp ⟨(exi_119 d hd.1).1, fun r a c =>
      (a.dvd_mul.1 c).elim (fun e => (Nat.prime_dvd_prime_iff_eq a Nat.prime_three).1 e ▸ p0) fun e => hd.2 r a (a.dvd_of_dvd_pow e)⟩)),
      zeta_ratio_mem A t polynomial_bound_of_canonical_heights fun g k => (valuation_specialization_of_integral_generator p hp p2 _ v.lt v.lt (al p hp projection_eq_of_bracket_eq_zero v).2.1 d (hp.coprime_iff_not_dvd.2 fun e =>
        hd.2 p hp e (dvd_mul_right _ _)).symm (.inl hd) g k g (Subgroup.mem_zpowers g)).1⟩
  have closed_pair_orbit_bound : ¬ p ∣ 3 := mt (·.mul_right _) p0
  have curve_point_vanishing_of_fiber_hypotheses := (hp.coprime_iff_not_dvd.2 closed_pair_orbit_bound).symm
  have exists_unique_adic_variable_lift : ∀ (M : ℕ) B, M.Coprime p → admissible_weight.Sig_100 (D' := D) o 1 M B → m.Ari_100 B → m.SplitInvariantFrame v.V B := fun M B c L q =>
    exists_uniform_exponent_for_matrix_coefficients.bounded_separating_coordinates.exists_unique_adic_variable_lift M B c q.le fun g γ h e => (L g).2 ⟨γ, h, by simpa using e⟩
  have et' : ∀ M, ThresholdIndexedPath M → M.Coprime p → W.SplitInvariantFrame v.V.toSubring M := fun M lv c =>
    let ⟨_, L, q, _⟩ := b.2.2.2.2 M lv.1 lv.2; a3 _ M _ lv (valuation_eq_one_of_not_dvd_1 hp v.lt n) L (exists_unique_adic_variable_lift M _ c L q)
  have pr : ∀ a ∈ PolynomialMethods.M.exists_germ_in_orbit R', a ∈ v.V → ∃ z : ℤ, (a - z) / p ∈ v.V := fun a h k => (exists_integer_of_frobenius_congruent hp v.lt k (exists_uniform_exponent_for_matrix_coefficients.one a h k)).imp fun z =>
    un p v hp n _ (sub_mem h (intCast_mem _ z))
  refine ⟨⟨hp, fun h => (hp.dvd_mul.1 h).elim closed_pair_orbit_bound n, exists_uniform_exponent_for_matrix_coefficients.cartier_operator_of_perfect_field.1, pr⟩, et', fun d c => ⟨et' _ (exi_119 d (Nat.pos_of_ne_zero fun e =>
    hp.ne_one (by simpa [e] using c))) (curve_point_vanishing_of_fiber_hypotheses.mul_left (c.pow_left 2)), zeta_ratio_mem A t polynomial_bound_of_canonical_heights fun g => exists_uniform_exponent_for_matrix_coefficients.bounded_separating_coordinates.iso d g c⟩, isi_100 A t polynomial_bound_of_canonical_heights exists_uniform_exponent_for_matrix_coefficients.bounded_separating_coordinates.g_of_lefschetz_and_symmetric_operators,
    (al p hp projection_eq_of_bracket_eq_zero v).2.1, norm_correction_le_tenth t exists_integral_commutator_expansion polynomial_bound_of_canonical_heights A v, norm_bound_high_imaginary t exists_integral_commutator_expansion polynomial_bound_of_canonical_heights A analytic_integral_condition_holds exists_uniform_exponent_for_matrix_coefficients.bounded_separating_coordinates.g_of_lefschetz_and_symmetric_operators (up p hp transpose_mul_form_eq_form_mul _ v.lt) exists_unique_adic_variable_lift, fun σ M i lv c => ?_,
    fun σ d α β y y' u u' _ => off D _ p v σ d α β y y' _ _ u u' exists_uniform_exponent_for_matrix_coefficients.cartier_operator_of_perfect_field.1, fun b _ => exists_residue_specialization exists_uniform_exponent_for_matrix_coefficients.cartier_operator_of_perfect_field.2 b⟩
  have := A.fin.1
  have fx := fixes_field_of_residue_approximation hp.ne_zero exists_uniform_exponent_for_matrix_coefficients.cartier_operator_of_perfect_field.1 pr i
  obtain ⟨unit_equation_ratio_height_le, ⟨u, mk⟩, -⟩ := trace_mul_nilpotent_eq_zero σ fun a h => fx a (le.2.1 h)
  obtain ⟨_, _, _, _, ⟨⟨pt, -⟩, -⟩, -⟩ := exists_uniform_exponent_for_matrix_coefficients.bounded_separating_coordinates.exists_integral_commutator_expansion
  have cg : ∀ M : ℕ, M.Coprime p → ConjugatePeriodLattice M (u M) 1 := fun M c => ((exists_uniform_exponent_for_matrix_coefficients.weighted_monomial_mem.tower_1 M 0 c).2.1 Alg_100 σ _ u (fun i i' => by
    simpa only [exists_normalized_scalar] using mem_algebraicClosure_iff.2 (((b.2.1 x).2.1 rat).2 i i'))
      (fun a h k => i a h (isIntegral_trans a k.isIntegral).isAlgebraic) (is_algebraic_of_forall_valuation_subrings t exists_integral_commutator_expansion pt) mk).1
  obtain ⟨B, L, q, -⟩ := b.2.2.2.2 M lv.1 lv.2
  obtain ⟨Φ, automorphism_compatible_of_map_constants, finite_of_separating_valuations, co, mv⟩ := transform_polynomial_pair σ _ _ u M B (fun a h => fx a (le.2.2 h)) mk lv.1 L q (cg _ (curve_point_vanishing_of_fiber_hypotheses.mul_left c))
  exact ⟨_, _, u, mk, cg M c, fun Ψ act _ _ => successor_submodule_condition A t polynomial_bound_of_canonical_heights integral_field_realization_norm_of_coords exists_uniform_exponent_for_matrix_coefficients.bounded_separating_coordinates.g_of_lefschetz_and_symmetric_operators lv L q unit_equation_ratio_height_le mk (cg _ (curve_point_vanishing_of_fiber_hypotheses.mul_left c)) automorphism_compatible_of_map_constants mv (fun f h =>
    (star T m _ p exists_uniform_exponent_for_matrix_coefficients.bounded_separating_coordinates.g_of_lefschetz_and_symmetric_operators B σ Φ x q (exists_unique_adic_variable_lift M B c L q) automorphism_compatible_of_map_constants (fun a k h => i a h k) finite_of_separating_valuations co pt rat (mv x x u (by rwa [exists_normalized_scalar])
      (cg _ (curve_point_vanishing_of_fiber_hypotheses.mul_left c)) fun k => (fx _ (le.2.2 (delta_le_initial_mul_pow_two k))).symm) f h).imp_right And.left) pt act⟩
end finite_scale_index.extended_lie_algebra.spanning_family_vanishing_criterion
