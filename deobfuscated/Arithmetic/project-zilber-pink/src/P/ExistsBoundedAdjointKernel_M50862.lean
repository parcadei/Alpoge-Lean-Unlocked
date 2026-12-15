import P.TendstoOfFlatValuationTransfer_M59572
import P.ExistsConjugatesLengthLeFinrank_M14196

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.B
open Matrix NumberField Module L finitary_prime_condition.MatrixAction
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (Equ_100 embedded_point_condition complex_linear_map_of_rational analytic_matrix_condition_17)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (Val SeparatingLevelCoordinates PadicComplexValuation exists_homogeneous_polynomial_over_algebra)
open polynomial_differentiation_condition_1 (com_124)
open Filter Topology
variable {S : DerivationEmbeddingInvariance}
theorem field_extension_of_matrix_lift {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (homogeneous_relation_matrix : intermediate_field_condition_10) (mul_le_small_rpow : number_field_prime_condition) (log : polynomial_relation_condition_18) (h_loc_23459 : valuation_condition_over_number_fields_1) (adjoint_transform_sub_valuation_le : frobenius_intertwining_matrix_criterion) (uniform_bounds_of_certificates : algebraic_ratio_approximation) (prime_ideal_matrix_lift : bounded_product_of_adjoint_comparison)
    (h_loc_12126 : Ext S → number_field_valuation_bound_9 S) (x : Ext S) (rk : number_field_valuation_condition_65 S) {D U₀} (s : Top.hypersurface_root_condition D U₀) {r₀ : ℕ} [Fact r₀.Prime] (r2 : 2 < r₀)
    (exi_138 : ∀ y ∈ D.X, y ∈ derivation_residue_set U₀ → MatrixReduction.WeightedIrreducibilityBounds D r₀ y) {c c' ζ} (_ : c' ≤ valuation_filtration_piece) (transcendence_basis_specialization_step : PolynomialMethods.ArithmeticPolynomial_4.complex_height_condition S D r₀ c c' ζ) (g_of_lefschetz_and_symmetric_operators : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.analytic_number_field_condition_at S D c)
    (id : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.presentation_valuation_specialization D c) : ∃ c ≤ PolynomialMethods.A 12 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_data S D U₀ c r₀ ζ := by
  obtain ⟨c0, az, transcendence_basis_specialization_step⟩ := transcendence_basis_specialization_step
  obtain ⟨c₁, _, g_of_lefschetz_and_symmetric_operators⟩ := g_of_lefschetz_and_symmetric_operators
  obtain ⟨c₂, _, id⟩ := id
  refine ⟨c₁ + (c' + 3).factorial + 1 + (c' + c' + 1 + 1 + 1) * c₂, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, by omega, az, fun y hy k η R hi hh hz => ?_⟩
  obtain ⟨r, tendsto_inv_pow_at_top_zero, r1, g_of_lefschetz_and_symmetric_operators⟩ := g_of_lefschetz_and_symmetric_operators y k η hi hh
  have deformed_anticommutator : (2 : ℝ) ≤ finrank ℚ k + η + 2 := by have := hh.1; simp; positivity
  refine ⟨r * (c' + 3).factorial, by positivity, ?_, fun p w σ i blm_100 par_102 def_100 m top => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact (abs_add_abs_le_pow_succ deformed_anticommutator r1 ((Real.log_le_self (by positivity)).trans (nat_cast_le_self_indexed_pow deformed_anticommutator _))).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
  have projection_eq_of_bracket_eq_zero := lt_prime_of_factorial_dvd w def_100 (dvd_mul_left _ _)
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, transcendence_basis_specialization_step, -, ce, -⟩ := transcendence_basis_specialization_step p w y γ blm_100 (exi_138 y hi.1 hy) ((mem_level_iff_period_congruence (R := R) (by omega) mk).1 m) (by omega)
    (par_102 ▸ mem_stabilizer_iff_1.1 σ.2 _ hz) (g_of_lefschetz_and_symmetric_operators p w (mt (·.mul_right _) def_100) (par_102 ▸ mem_stabilizer_iff_1.1 σ.2)) (par_102 ▸ mk)
  obtain ⟨θ, e1, e2, spe_100, ⟨N, n1, j, power_growth_estimate_of_le_pow⟩, N', polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ := ce x.ar.1
  obtain ⟨pair_eq_code_of_equality, -, d1, d2, ⟨_, -, d3⟩, -⟩ := transcendence_basis_specialization_step.frob
  have finite_of_separating_valuations : exists_positive_trace_ratio δ *ᵥ z = z := mul_vec_mem_of_generators (W := (exists_positive_trace_ratio δ).mulVecLin.eqLocus .id).2 (fun a h => (lifted_matrix_mul_vec δ a).trans (congrArg cartier_operator_of_perfect_field (d2 a h))) transcendence_basis_specialization_step.tor.1.2.2
  obtain ⟨sep, d, d0, dl, id⟩ := id z transcendence_basis_specialization_step.tor.1.1 θ N N' (p ^ j) spe_100.1 (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (mul_vec_mem_of_mem_adjoin (Rat.castHom ℝ) e1) ((map_ad_intertwining (Rat.castHom ℝ) d1.1 z).trans (congrArg (ad D.L ℝ · * _) finite_of_separating_valuations)).symm).eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((h_loc_23459 D).1 𝔱 δ (Submodule.ext fun b =>
      mem_matrix_centralizer_iff.trans (transcendence_basis_specialization_step.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 d3.2.1.isUnit, d1.1⟩ d2 ω h).symm).eq.symm) power_growth_estimate_of_le_pow eight_mul_sq_le_add_three_cube mixed_sum_le_cube
  have t := adjoint_transform_sub_valuation_le D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk transcendence_basis_specialization_step
  obtain ⟨W', -, invariant_period_coefficient, h_le_6298, exponent_table, -⟩ := t 3 (by omega)
  refine ⟨d, (dl.trans ?_).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)), d0, fun l _ v a o eta_100 => ?_⟩
  · have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    exact_mod_cast pow_bound_of_le (abs_add_abs_le_pow_succ p2 (abs_add_abs_le_pow_succ p2 (show (N : ℝ) ≤ p ^ c' by exact_mod_cast n1) (show (N' : ℝ) ≤ p ^ c' by exact_mod_cast polynomial_bound_by_sixth_power))
      (p2.trans_eq (pow_one _).symm)) c₂
  obtain ⟨W, -, tez_100, twm_100, analytic_tensor_entry, -⟩ := t l o
  have u := tez_100.1.1.map v.κ.mapMatrix
  obtain ⟨A, a1, a2⟩ : ∃ A ∈ Algebra.adjoin ℂ {com_124 θ}, SemiconjBy (W.map v.κ) A (ad D.L ℂ (v.κ ∘ a)) := by
    obtain ⟨a, q, -, h_loc_2805, rfl⟩ := exists_scaled_power_log log eta_100 (mul_pos c0 pair_eq_code_of_equality)
    rw [← map_matrix_ad, ad_smul_of_comm_ring]
    refine semiconj_lift_adjoin ?_ _ (mul_vec_mem_of_mem_adjoin v.κ (Subalgebra.smul_mem _ ((log _ _ l _ ⟨_, D.mem⟩ (mem_level_three_of_related R l _)).2 a h_loc_2805).1 q))
    rintro _ rfl
    refine ⟨com_124 δ ^ f, pow_mem (mul_vec_mem_of_mem_adjoin (Rat.castHom ℂ) e2) f, ?_⟩
    rw [← complex_linear_map_eq_complexification v.κ, ← Matrix.map_pow, map_pow]
    exact SemiconjBy.map analytic_tensor_entry v.κ.mapMatrix
  refine ⟨fun π m e => ?_, fun U ex => prime_ideal_matrix_lift D U y _ (uniform_bounds_of_certificates D U y ex.1).1 (mem_extended_span_iff.2 (Submodule.span_mono (Set.image_mono (commutator_stable_iff_exists_lie_element lie_normalizer_reduction_1 ex.1 ex.2.1))
    (mem_extended_span_iff.1 (mem_normalizer_iff_1.2 (mul_vec_mem_of_mem_adjoin_1 (completion_limit_of_lie_relations (valuation_matrix_aeval R mk) (x.transcendence_basis_specialization_step.2.2.2.2.1 D σ y γ _ mk (small_range_sequence_of_det hi.1)) v.κ) (map_matrix_ad v.κ a ▸ mul_vec_mem_of_mem_adjoin v.κ
      ((log _ _ l _ ⟨_, D.mem⟩ (mem_level_three_of_related R l σ)).2 a eta_100).1)))))) (separable_minpoly_of_unit_semiconj (sep.map (f := Rat.castHom ℂ)) ((aeval_matrix_map (Rat.castHom ℂ) θ _).symm.trans
        (by rw [minpoly.aeval]; simp)) a1 u a2) fun ε e b q => (padic_retract_of_log_bound homogeneous_relation_matrix log h_loc_23459 v e (fun τ => h_loc_12126 x D U₀ s y hy k η R i σ hi hh top l v ε τ e)
          (rk D y k U hi ex l) eta_100 b q).trans ?_⟩
  · obtain ⟨π', m', e'⟩ := semiconj_lift_adjoin (W := W.map v.κ) (𝒜 := hypersurface_bound_of_jacobian D (com_124 θ)) (by
      rintro _ (rfl | ⟨ω, h, rfl⟩)
      exacts [⟨A, Algebra.adjoin_mono (by simp) a1, a2⟩, ⟨_, Algebra.subset_adjoin (.inr ⟨ω, h, rfl⟩), (complexification_commutes_with_image v.κ twm_100 ω h).symm⟩]) π m
    have := (SeparatingLevelCoordinates.mul (A := W.map v.κ) (fun a b => (v.nm _).trans_le (tez_100.2.1 a b)) (id v.toVal (by
      rw [← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out w.hp.1).2 o).pow_right j)) π' m'
      (u.mul_left_cancel ((e'.mul_right e').eq.trans (by rw [e]; exact e'.eq.symm)))) one_pos.le one_pos.le).mul (B := W⁻¹.map v.κ)
      (fun a b => (v.nm _).trans_le (tez_100.2.2 a b)) (by positivity) one_pos.le
    rwa [mul_one, mul_one, mul_smul_comm, e'.eq, smul_mul_assoc, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 tez_100.1.1), Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (congruence_index_ne_zero_and_le R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  have o' := mul_pos (mul_pos c0 pair_eq_code_of_equality) o
  rw [← pow_mul] at h
  rw [← coordinate_bound_pow_invariant i mul_le_small_rpow log (show σ ∈ K R (3 ^ 2) from top.1) e o', coordinate_bound_of_automorphism_pow i h_loc_23459 invariant_period_coefficient h_le_6298 exponent_table e, ← coordinate_bound_of_automorphism_pow v.κ h_loc_23459 tez_100 twm_100 analytic_tensor_entry e]
  obtain ⟨a', q, q0, h_loc_2805, e'⟩ := exists_scaled_power_log log eta_100 o'
  refine projected_matrix_complexity_le D.mem (map_matrix_ad v.κ a ▸ mul_vec_mem_of_mem_adjoin v.κ (Algebra.adjoin_le ?_ (representation_mem_adjoin_ad log h h_loc_2805))) (map_ad_intertwining _ (mem_level_three_of_related R l _).1.2)
    ((mem_level_three_of_related R l _).1.1.map v.κ.mapMatrix) e.1 (e.2.1 _)
  rintro _ rfl
  rw [← (inv_smul_eq_iff₀ q0).2 e', ad_smul_of_comm_ring]
  exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
end finite_scale_index.integral_polynomial_hypothesis.B
namespace finite_scale_index.integral_polynomial_hypothesis.coordinate_norm_bound_1
open Matrix NumberField Module L finitary_prime_condition.MatrixAction B Filter Topology
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100 SiegelGeneratorStep)
open E (Equ_100 embedded_point_condition complex_linear_map_of_rational conjugate_orbit_condition subfield_descent_with_bounds intermediate_field_boundedness)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open indexed_polynomial_row.R (valuation_le_one_of_aut norm_embedding_le_mul_height_of_ne_zero witt_level_representation_bound linear_map_mem_of_span mul_vec_mem_of_span commutator_mem_of_ad_mem ex_mem_closed_unit_ball complexify_quadratic_matrix_mul_vec theta_data_image complexify_fixed_by_automorphism)
open finitary_prime_condition (Val SeparatingLevelCoordinates PadicComplexValuation exists_homogeneous_polynomial_over_algebra)
open finite_scale_index.LT (rational_to_complex_linear ad_complexification_1 complexify_ad_mul_vec_2)
open polynomial_differentiation_condition_1 (com_124)
open scoped IntermediateField
variable {S : DerivationEmbeddingInvariance}
theorem generation_bound_of_valuation {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (mixed_monomial_reconstruction : adjoint_centralizer_inclusions) (weierstrass_invariants_and_torsion_mem : local_number_field_bound_1) (log : polynomial_relation_condition_18) (h_loc_9632 : chart_index_and_discriminant_condition) (uniform_bounds_of_certificates : algebraic_ratio_approximation) (base_bound_of_witness : finitary_prime_condition.kernel_generator_valuation_condition_1) (ty : linearized_chart_valuation_condition) {D U₀}
    (gen : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.prime_family_size D c) {r₀ : ℕ} [Fact r₀.Prime] (_ : r₀ ≤ valuation_filtration_piece) (r2 : 2 < r₀) (exi_138 : ∀ y ∈ D.X, y ∈ derivation_residue_set U₀ → MatrixReduction.WeightedIrreducibilityBounds D r₀ y)
    {c c' mm} (_ : c' ≤ valuation_filtration_piece) (transcendence_basis_specialization_step : PolynomialMethods.ArithmeticPolynomial_4.prime_parameter_1 S D r₀ c c' mm) : ∃ c ≤ PolynomialMethods.A 9 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.number_field_polynomial S D U₀ mm c r₀ := by
  obtain ⟨-, transcendence_basis_specialization_step⟩ := transcendence_basis_specialization_step
  obtain ⟨b, _, adjoin_image_eq_top_of_base_change⟩ := gen
  obtain ⟨w⟩ := (base_bound_of_witness r₀).1
  refine ⟨(1 + (1 * b + 1) + 1) * c' + 6 * r₀ + 1, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, by omega, fun y hy k η U t B i o g => ?_⟩
  intro X
  have m := (ty D U y g.eventually_common_zero_condition.1).1
  obtain ⟨g1, ⟨N, n1, power_growth_estimate_of_le_pow⟩, -⟩ := adjoin_image_eq_top_of_base_change y U t B g m
  have n0 := power_growth_estimate_of_le_pow.1
  obtain ⟨r, k₁, _, tendsto_inv_pow_at_top_zero, mul_mem_both, coordinate_bound_of_growth, scaled_product_le, h⟩ := transcendence_basis_specialization_step y k η _ t ((B + 1) * N) (exi_138 y i.1 hy) i o g1 (subalgebra_compatible_of_orthogonal (by positivity) (B + 1) (by simp) fun a =>
    (power_growth_estimate_of_le_pow.2 a).imp fun b h => ⟨((B : ℤ) + 1) • b, funext fun _ => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero], h⟩) fun j => (g.block_perturbation_estimate.2.1 j).trans (by
      exact_mod_cast (Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ n0))
  have eta_pos := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have constantZero_1 : (0 : ℝ) ≤ B := B.cast_nonneg
  have deformed_anticommutator : ∀ p : ℝ, 0 ≤ p → 2 ≤ X + p := fun p q => by simp only [X]; linarith
  have hX : ∀ p : ℝ, 0 ≤ p → (finrank ℚ k + η + ((B + 1) * N : ℕ) + 2 + p) ^ c' ≤ (X + p) ^ ((1 + (1 * b + 1) + 1) * c') := fun p q =>
    pow_bound_of_le (le_of_eq_of_le (by push_cast; ring) (abs_add_abs_le_pow_succ (deformed_anticommutator p q) (analytic_composition_bound (a := finrank ℚ k + η + 2 + p) (by simp only [X]; linarith)) (mul_le_pow_add_of_le (deformed_anticommutator p q)
      (le_trans (a := (N : ℝ)) (by exact_mod_cast n1) (pow_bound_of_le (analytic_composition_bound (a := B + 2) (by simp only [X]; linarith)) b))
        (analytic_composition_bound (a := B + 1) (by simp only [X]; linarith))))) c'
  have x0 := deformed_anticommutator 0 le_rfl
  have h0 := hX 0 le_rfl
  rw [add_zero] at x0
  rw [add_zero, add_zero] at h0
  refine ⟨r * (6 * r₀), k₁, by positivity, commute_of_commute_padic_limit x0 tendsto_inv_pow_at_top_zero (by omega) (mul_mem_both.trans h0) (log_nat_le_pow x0 _), inferInstance,
    coordinate_bound_of_growth.trans (Nat.mul_le_mul_right _ (by nlinarith)), fun q O σ p n => (h_loc_9632 k₁).2 q O σ p fun e => n ((scaled_product_le q p (Int.natCast_dvd.2 e)).mul_right _),
    fun k' R p v σ d l cp e n cn integral_matrix_hypotheses_of_growth => ?_⟩
  obtain ⟨γ, hγ⟩ := R.ex σ
  obtain ⟨A, hA⟩ := (log _ _ r₀ _ ⟨_, D.mem⟩ (mem_level_three_of_related R r₀ σ)).1
  obtain ⟨E, f, z, u, 𝔱, δ₀, δ, a1, -, a2, a3⟩ := h p v γ cp (mt (·.mul_right _) n) (fun a j => e ▸ mem_stabilizer_iff_1.1 σ.2 a (l j)) (e ▸ hγ)
    ((mem_level_iff_period_congruence (by omega) hγ).1 cn) (weierstrass_invariants_and_torsion_mem D r₀ (R.ϱ r₀ σ) γ t (fun j => by simpa using (R.lim σ γ hγ r₀).2 (r₀ ^ j) (by positivity))
      fun a a' p q p' q' => (ad_map_eq_zero_iff w.κ).1 (derivation_frame_base_change mixed_monomial_reconstruction uniform_bounds_of_certificates g m ((integral_matrix_hypotheses_of_growth.2 r₀ w A (fun e => n (e ▸ (dvd_mul_left r₀ 6).mul_left r)) hA).2 U g.eventually_common_zero_condition.1)
        ((ad_map_eq_zero_iff _).2 (ad_mul_vec_eq_zero_of_fixed hA p)) ((ad_map_eq_zero_iff _).2 (ad_mul_vec_eq_zero_of_fixed hA q)) (complex_coordinate_lift w.κ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) ▸ (ad_map_eq_zero_iff _).2 p') (complex_coordinate_lift w.κ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) ▸ (ad_map_eq_zero_iff _).2 q')))
  exact ⟨E, z, u, 𝔱, δ₀, ⟨lt_prime_of_factorial_dvd v n ((dvd_mul_right 6 r₀).mul_left r), r₀, γ, c, f, δ, e ▸ hγ, a1, a3⟩,
    (a2.trans (hX p p.cast_nonneg)).trans (pow_le_pow_right₀ (one_le_two.trans (deformed_anticommutator p p.cast_nonneg)) (by omega))⟩
end finite_scale_index.integral_polynomial_hypothesis.coordinate_norm_bound_1
namespace finite_scale_index.integral_polynomial_hypothesis.level_subgroup
open Matrix finite_scale_index.L finite_scale_index.E.comm_ring_condition Module Filter
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (Equ_100 complex_linear_map_of_rational conjugate_orbit_condition)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (PadicComplexValuation WeightedIrreducibilityBounds)
open polynomial_differentiation_condition_1 (com_124)
open A (recursive_bound_iff_norm_le norm_mul_vec_le_of_norm_le_one integral_automorphism_iff trace_span_of_paired_scalars mem_normalizer_iff_1 norm_sub_le_of_ultrametric norm_add_le_of_ultrametric)
theorem exists_bounded_adjoint_kernel {D : IsHypersurfacePresentation} {c : ℕ} (h : PolynomialMethods.NumberFieldPolynomials_5.root_coroot_witness_predicate D c) : ∀ {C : D.LevelIndexedCoordinateFamily} {y V t p} {v : Pad_200 p} {E x w 𝔱 δ₀}, N.frobenius_family_compatibility C y V t v E x w 𝔱 δ₀ →
    𝔱 ≤ map_aeval_eq_zero_of_ker_le D V ⊔ D.exists_common_valuation_denominator V ∧ ∃ N z f d, N ≤ (E + 2) ^ c ∧ Adj_100 D 𝔱 N z f d := fun ⟨_, _, _, _, _, _, _, k, s⟩ =>
  let ⟨N, p, q⟩ := k.reg.2
  let ⟨z, f, d, u⟩ := h _ _ _ N k.tor.1 (Submodule.ext fun b => mem_matrix_centralizer_iff.trans (k.tor.2.1 b).symm) k.reg.1 q k.tor.2.2
  ⟨s.2.1.trans (sup_le_sup_left inf_le_left _), _, z, f, d, Nat.pow_le_pow_left (by omega) _, u⟩
end finite_scale_index.integral_polynomial_hypothesis.level_subgroup
namespace finite_scale_index.integral_polynomial_hypothesis.fin_orthonormal_basis
open Matrix finite_scale_index.L finite_scale_index.E.comm_ring_condition Finset
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (complex_linear_map_of_rational)
open indexed_polynomial_row (recursive_degree_bound_1 local_bracket_compatibility coordinate_lift_mul_vec map_aeval_eq_zero_of_ker_le)
open finitary_prime_condition (IntegralFieldRealization growth_subalgebra rational_transform_condition_1 admissible_polynomial_family_estimate exists_factorial_unit_threshold_of_std)
open finitary_prime_condition.Ab (lie_matrix_subgroup)
open A (recursive_bound_iff_norm_le norm_mul_vec_le_of_norm_le_one norm_add_le_of_ultrametric norm_sub_le_of_ultrametric exists_ball_differentiable_scaled_chart integral_automorphism_iff)
open level_subgroup (matrix_transform_complexity padic_norm_le_of_pow_dvd norm_and_inv_norm_le_one small_range_measure_transfer)
theorem conjugate_pow_2 {G : Type} [Group G] (u x : G) (k : ℕ) : (u⁻¹ * x * u) ^ k = u⁻¹ * x ^ k * u := by
  simpa using conj_pow (a := u⁻¹) (b := x) (i := k)
theorem eventually_parametric_polynomial_data {n : ℕ} {A : transform_compatible n ℚ} {b : complex_coordinate_condition n ℚ} (h : A *ᵥ b = b) (k : ℕ) : A ^ k *ᵥ b = b := by
  induction k with
  | zero => rw [pow_zero, one_mulVec]
  | succ k i => rw [pow_succ, ← mulVec_mulVec, h, i]
theorem bounded_hypersurface_generation {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (permuted_coordinate_valuation_gap : bounded_padic_conjugation_separation) (transcendence_basis_specialization_step : frobenius_intertwining_matrix_criterion) (adjoin_image_eq_top_of_base_change : product_locus_dimension_bound_1) (st : algebraic_ratio_approximation) (S : DerivationEmbeddingInvariance) (uniform_bound_self_adjoint_integral_matrix : indexed_polynomial_row.number_field_valuation_bounds_1) (ty : indexed_polynomial_row.linearized_chart_valuation_condition) (D : IsHypersurfacePresentation) (hn : D.n ≤ valuation_filtration_piece)
    (hk : (scaled_mul_mem_filtration D.L ℤ).det.natAbs ≤ valuation_filtration_piece) (ta : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.root_coroot_witness_predicate D c) {mm : ℕ} (exists_uniform_fixed_space_bounds : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.minimal_polynomial_data_1 D mm c) : ∃ c ≤ PolynomialMethods.A 12 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.minimal_polynomial_coefficients S D mm c := by
  classical
  obtain ⟨c₁, _, ta⟩ := ta
  obtain ⟨c₂, _, exists_uniform_fixed_space_bounds⟩ := exists_uniform_fixed_space_bounds
  obtain ⟨c₀, hc⟩ : ∃ c₀, c₀ = (2 * D.n + 3).factorial * (scaled_mul_mem_filtration D.L ℤ).det.natAbs := ⟨_, rfl⟩
  refine ⟨c₁ + (c₁ + 2) * c₂ + 1 + c₀ + 2 * D.n, by subst hc; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun k y R U t B _ G p v σ E x w 𝔱 δ₀ abs_sum_le_of_forall_le h => ?_⟩
  obtain ⟨-, N₀, z, f, d₁, n0, ta⟩ := level_subgroup.exists_bounded_adjoint_kernel ta h.padic_complex_valuation_partial_deriv
  have nm := (level_subgroup.N.sup_chart_eq_and_ad_mem st G h.padic_complex_valuation_partial_deriv).2 _ ((ta.ker _).1.2 (ad_mul_vec_self_1 _))
  obtain ⟨projection_eq_of_bracket_eq_zero, r₀, γ, c, e', δ, mk, h_loc_10834, ⟨mp, matrix_reduction_of_auxiliary_bounds⟩, exists_injective_matrix_extension⟩ := h
  rw [abs_sum_le_of_forall_le] at mk
  obtain ⟨d₂, d2, d3, exists_uniform_fixed_space_bounds⟩ := exists_uniform_fixed_space_bounds 𝔱 x _ z f d₁ h_loc_10834.tor.1 ta mp
  obtain ⟨N₁, n1, exi_145⟩ := G.eventually_common_zero_condition.2
  obtain ⟨tg, ce, -⟩ := st D U y G.eventually_common_zero_condition.1.1
  have weyl_element_anticommutes_cartan : ∀ M, Ari_100 p M → exists_factorial_unit_threshold_of_std (w M) ∈ lie_matrix_subgroup D := fun M q => ((canonical_heights D 3).2 _ (((canonical_heights D 3).1 _).1 (h_loc_10834.cyclotomic_exponents_compatible M q).1).1).2.2
  have h1 : ∀ M, Ari_100 p M → ∀ a ∈ map_aeval_eq_zero_of_ker_le D U, pairing_condition_of_abs_det_le (w M).1 *ᵥ a ∈ map_aeval_eq_zero_of_ker_le D U := fun M q => by
    rw [← ((adjoin_image_eq_top_of_base_change D).choose_spec y U t B G (ty D U y G.eventually_common_zero_condition.1).1).2.2.1]
    refine (Submodule.span_le (p := (D.aev_100 _).comap (pairing_condition_of_abs_det_le (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (exists_injective_matrix_extension.2.2.1 M q).2 a i, _, (exists_injective_matrix_extension.2.2.1 M q).2 b j, SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (weyl_element_anticommutes_cartan M q).1 a b⟩
  obtain ⟨𝒢, hG⟩ : ∃ 𝒢 : Submonoid (growth_subalgebra D.n), ∀ g, g ∈ 𝒢 ↔ g ∈ lie_matrix_subgroup D ∧ g.1 *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t :=
    ⟨⟨⟨{g | g ∈ lie_matrix_subgroup D ∧ g.1 *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t}, fun a b => ⟨mul_mem a.1 b.1, by rw [Units.val_mul, ← mulVec_mulVec, b.2, a.2]⟩⟩,
      one_mem _, one_mulVec _⟩, fun _ => Iff.rfl⟩
  obtain ⟨𝔅, hB⟩ : ∃ 𝔅 : Set IntegralFieldRealization, ∀ l, l ∈ 𝔅 ↔ ¬ l.1 ∣ d₁ * d₂ * N₁ * c₀ * p ∧ ∃ W, EventuallyRingHom p w W ∧
    ¬ CanonicalAnticommutationRelations (2 * D.n) (translated_coordinate_estimate l (map_aeval_eq_zero_of_ker_le D U)) ((translated_coordinate_estimate l 𝔱).map W.mulVecLin) (R.ϱ l σ) := ⟨_, fun _ => Iff.rfl⟩
  have exi_138 : ∀ l ∈ 𝔅, 2 * D.n + 3 < l.1 ∧ l.1 ≠ p := fun l m => ⟨not_le.1 fun a => ((hB l).1 m).1
    (((hc ▸ (l.2.dvd_factorial.2 a).mul_right _ : l.1 ∣ c₀).mul_left _).mul_right _), fun a => ((hB l).1 m).1 (a ▸ dvd_mul_left _ _)⟩
  have key : ∀ l ∈ 𝔅, ∀ M : ℕ, 0 < M → M.Coprime l → ∃ u : rational_transform_condition_1 D.n l, (rational_matrix_prime_condition u ∧ ∀ M : ℕ, 0 < M → M.Coprime l → ∃ α ∈ 𝒢, u⁻¹ * admissible_polynomial_family_estimate l α ∈ matrices_over_subring D.n l ∧
        ∀ l' : IntegralFieldRealization, l' ≠ l → admissible_polynomial_family_estimate l' α ∈ matrices_over_subring D.n l' ∧ ‖(admissible_polynomial_family_estimate l' α).1 - 1‖ ≤ ‖(M : ℚ_[l'])‖) ∧
      (∃ s ∈ lie_matrix_subgroup D, ∃ (q : ℕ) (A : _), (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ q.Coprime (l * M) ∧ polynomial_ideal_point_set_condition q s.1 ∧ (q : ℚ) • (s.1 - 1) = (M : ℚ) • pairing_condition_of_abs_det_le A ∧
        s.1 ∈ Algebra.adjoin ℚ {ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z)} ∧ ¬ ‖(u⁻¹ * admissible_polynomial_family_estimate l (s ^ mm) * u).1‖ ≤ 1) ∧ ∀ N, Ari_100 p N → l.1 ^ (2 * D.n) ∣ N →
      ‖u⁻¹.1 * ((admissible_polynomial_family_estimate l (exists_factorial_unit_threshold_of_std (w N)))⁻¹.1 * complex_linear_map_of_rational (pairing_condition_of_abs_det_le (γ N)) * (admissible_polynomial_family_estimate l (exists_factorial_unit_threshold_of_std (w N))).1) * u.1‖ ≤ 1 := fun l m M M0 scaled_observable_family => by
    obtain ⟨nd, W, tez_100, partial_derivative_relations⟩ := (hB l).1 m
    obtain ⟨W', h_loc_14471, twm_100, -, -, analytic_tensor_entry⟩ := transcendence_basis_specialization_step D _ _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ projection_eq_of_bracket_eq_zero mk h_loc_10834 l (exi_138 l m).2
    obtain rfl := tensor_coordinate_mul_vec_1 tez_100 h_loc_14471 v.hp.1 projection_eq_of_bracket_eq_zero (exi_138 l m).2
    have invariant_period_coefficient := level_subgroup.mem_of_rational_bound tez_100 v.hp.1 projection_eq_of_bracket_eq_zero (exi_138 l m).2 _ fun M q => level_subgroup.rational_map_mem_trace_span (h1 M q)
    simp only [hc, l.2.dvd_mul, not_or] at nd
    obtain ⟨s, q, A, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102, sj, dominates_ackermann_of_graded_generators⟩ := exists_uniform_fixed_space_bounds l M nd.1.1.1.2 M0 scaled_observable_family
    obtain ⟨s, rfl⟩ := (isUnit_iff_isUnit_det s).2 determinant_product_equations_of_pos.2.1.isUnit
    have inv_seven_mem_valuation_subring := transfer_of_algebraic_independent_images.1 (show admissible_polynomial_family_estimate l (s ^ mm) ∈ matrices_over_subring D.n l by
      rw [map_pow]; exact pow_mem (mem_subring_matrices_of_not_dvd determinant_product_equations_of_pos (l.2.coprime_iff_not_dvd.1 (mul_vec_eq_zero_of_det_ne_zero.of_dvd_right (dvd_mul_right _ _)).symm)) mm)
    obtain ⟨π, pj⟩ := level_subgroup.weighted_derivative_sequence (l := l) tg.1.2.1 exi_145 nd.1.1.2
    obtain ⟨r1, r2⟩ := R.lim σ γ mk l
    obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := permuted_coordinate_valuation_gap _ D.L l ⟨_, D.mem⟩ (by have := (exi_138 l m).1; omega) (by
        rw [← map_scaled_matrix (Int.castRingHom ℚ_[l]), ← RingHom.map_det, eq_intCast]
        exact (Padic.norm_int_le_one _).antisymm (not_lt.1 fun a => nd.1.2.2 (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 a))))
      _ π _ (W⁻¹ * R.ϱ l σ * W) (admissible_polynomial_family_estimate l (s ^ mm)).1 (level_subgroup.local_condition_of_not_dvd ta nd.1.1.1.1) pj (level_subgroup.lift_mem_spanning_field nm) (level_subgroup.mul_mem_matrix_set (level_subgroup.mul_mem_matrix_set (level_subgroup.inv_mem_matrix_set twm_100) r1) twm_100)
      (integral_automorphism_iff.2 ⟨parabolic_automorphism_map (Rat.castHom ℚ_[l]) (show D.Hom D (s ^ mm).1 from (lie_matrix_subgroup D).pow_mem (x := s) s1 mm).1, inv_seven_mem_valuation_subring.1, _, (admissible_polynomial_family_estimate l (s ^ mm)).mul_inv, inv_seven_mem_valuation_subring.2⟩)
      (level_subgroup.kernel_generators_eq (l := l) ta ▸ level_subgroup.standard_parameter_product_le (S := LinearMap.eqLocus (mulVecLin _) .id ⊓ LinearMap.eqLocus (mulVecLin _) .id) fun b a =>
        ⟨show (W⁻¹ * R.ϱ l σ * W) *ᵥ coordinate_lift_mul_vec b = coordinate_lift_mul_vec b by rw [← mulVec_mulVec, ← mulVec_mulVec, analytic_tensor_entry b a, mulVec_mulVec, (small_range_measure_transfer twm_100.1.1).2, one_mulVec],
          (level_subgroup.coordinate_lift_mul_vec_comm _ b).trans (congrArg coordinate_lift_mul_vec (eventually_parametric_polynomial_data (s2 b a) mm))⟩) (level_subgroup.kernel_generators_eq (l := l) ta ▸ dominates_ackermann_of_graded_generators) fun a => partial_derivative_relations fun b q => by
        obtain ⟨⟨b, q'⟩, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (W.mulVecLin.restrict invariant_period_coefficient) from fun _ _ e =>
          Subtype.ext (mulVec_injective_iff_isUnit.2 twm_100.1.1 (congrArg Subtype.val e))) ⟨b, q⟩
        obtain rfl : W *ᵥ b = _ := congrArg Subtype.val e
        obtain ⟨b₀, evr_100, blm_100⟩ := a b q'
        refine ⟨W *ᵥ b₀, ⟨invariant_period_coefficient _ evr_100.1, _, level_subgroup.kernel_generators_eq (l := l) ta ▸ evr_100.2, rfl⟩, ?_⟩
        rw [← mulVec_sub]
        refine (norm_mul_vec_le_of_norm_le_one (norm_and_inv_norm_le_one twm_100).1 _).trans (blm_100.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (norm_mul_vec_le_of_norm_le_one (norm_and_inv_norm_le_one twm_100).2 _)) (by positivity)))
        rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, (small_range_measure_transfer twm_100.1.1).2, one_mulVec]
    obtain ⟨u, hu⟩ := determinant_product_equations_of_fintype.isUnit_exp
    simp only [← hu, ← coe_units_inv, recursive_bound_iff_norm_le zero_le_one, recursive_bound_iff_norm_le (pow_nonneg l.1.cast_nonneg D.n)] at unit_equation_ratio_height_le
    refine ⟨u, ⟨⟨unit_equation_ratio_height_le.1, unit_equation_ratio_height_le.2.1⟩, fun M M0 scaled_observable_family => ?_⟩, ⟨s, s1, q, A, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102, sj, unit_equation_ratio_height_le.2.2.2⟩, fun N lv exists_monic_division_degree_bound => ?_⟩
    · have analytic_at_of_local_condition : (0 : ℝ) < l.1 ^ D.n := pow_pos (Nat.cast_pos.2 l.2.pos) _
      obtain ⟨α, ⟨a1, ⟨j, a2⟩, i, A', a3⟩, le_one_sub_inv_mul, -, iterate_two_pow_le_ack⟩ := uniform_bound_self_adjoint_integral_matrix D _ y l M Z tg M0 scaled_observable_family map_zeta_ratio_inv_action determinant_product_equations_of_fintype _ (inv_pos.2 analytic_at_of_local_condition)
      obtain ⟨α, rfl⟩ := (isUnit_iff_isUnit_det α).2 a2.2.1.isUnit
      have nd : ∀ l' : IntegralFieldRealization, l' ≠ l → ∀ j, ¬ l'.1 ∣ l.1 ^ j := fun l' a j b =>
        a (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l'.2 l.2).1 (l'.2.dvd_of_dvd_pow b)))
      refine ⟨α, (hG α).2 ⟨a1, le_one_sub_inv_mul _ (ce ▸ G.block_perturbation_estimate.1.1)⟩, mab_100 ?_, fun l' a => ⟨mem_subring_matrices_of_not_dvd a2 (nd l' a j), quadratic_forms_eq_sum_embeddings (by rwa [Nat.cast_pow]) (nd l' a i)⟩⟩
      rw [Units.val_mul, ← u.inv_mul, ← mul_sub, hu]
      exact (norm_mul_le_of_le unit_equation_ratio_height_le.2.1 le_rfl).trans_lt ((lt_inv_mul_iff₀ analytic_at_of_local_condition).1 (by rw [mul_one]; exact (matrix_norm_lt_iff (inv_pos.2 analytic_at_of_local_condition)).2 iterate_two_pow_le_ack))
    · obtain ⟨ω, o⟩ : ∃ ω, ω = admissible_polynomial_family_estimate l (exists_factorial_unit_threshold_of_std (w N)) := ⟨_, rfl⟩
      have def_101 : ‖ω.1‖ ≤ 1 ∧ ‖ω⁻¹.1‖ ≤ 1 ∧ ‖W - ω.1‖ ≤ ‖(N : ℚ_[l])‖ := o ▸ ⟨matrix_transform_complexity _, matrix_transform_complexity _, (recursive_bound_iff_norm_le (norm_nonneg _)).1 (tez_100 N lv)⟩
      rw [← o, show ω⁻¹.1 * complex_linear_map_of_rational (pairing_condition_of_abs_det_le (γ N)) * ω.1 = W⁻¹ * R.ϱ l σ * W + ω⁻¹.1 * ((W - ω.1) * W⁻¹ * R.ϱ l σ * W - (R.ϱ l σ * (W - ω.1) +
        (R.ϱ l σ - complex_linear_map_of_rational (pairing_condition_of_abs_det_le (γ N))) * ω.1)) by
          simp only [sub_mul, mul_sub, mul_add, (small_range_measure_transfer twm_100.1.1).1, ← mul_assoc, Units.inv_mul, one_mul]; abel, mul_add, add_mul]
      exact norm_add_le_of_ultrametric unit_equation_ratio_height_le.2.2.1 (norm_conjugate_le ⟨unit_equation_ratio_height_le.1, unit_equation_ratio_height_le.2.1⟩ (((padic_value_prime_zpow def_101.2.1 _).trans (norm_sub_le_of_ultrametric ((galois_valuation_estimate (norm_and_inv_norm_le_one twm_100).1 _).trans ((galois_valuation_estimate (norm_and_inv_norm_le_one r1).1 _).trans
        ((galois_valuation_estimate (norm_and_inv_norm_le_one twm_100).2 _).trans def_101.2.2))) (norm_add_le_of_ultrametric ((padic_value_prime_zpow (norm_and_inv_norm_le_one r1).1 _).trans def_101.2.2) ((galois_valuation_estimate def_101.1 _).trans
          ((recursive_bound_iff_norm_le (norm_nonneg _)).1 (r2 N lv.1)))))).trans ((padic_norm_le_of_pow_dvd exists_monic_division_degree_bound).trans_eq (mul_one _).symm)))
  have lie_102 : ∀ T : Finset IntegralFieldRealization, ↑T ⊆ 𝔅 → 2 ^ T.card ≤ E := fun T hT => by
    choose! u u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero using fun l (m : l ∈ T) => key l (hT m) (3 * ∏ a ∈ T.erase l, a.1 ^ (2 * D.n + 1))
      (Nat.mul_pos three_pos (prod_pos fun a _ => pow_pos a.2.pos _)) (((Nat.coprime_primes Nat.prime_three l.2).2 (by
        have := (exi_138 l (hT m)).1; omega)).mul_left (eventually_distance_bound_of_rationality (notMem_erase l T) _))
    clear key
    obtain ⟨N, hN⟩ : ∃ N, N = 3 * ∏ a ∈ T, a.1 ^ D.n := ⟨_, rfl⟩
    have lv : Ari_100 p N := hN ▸ level_subgroup.arithmetic_family_of_base v.hp.1 projection_eq_of_bracket_eq_zero (v.hp.1.coprime_iff_not_dvd.1 (eventually_distance_bound_of_rationality (l := ⟨p, v.hp.1⟩) (fun a => (exi_138 _ (hT a)).2 rfl) _).symm)
    have h_loc_6489 : Ari_100 p (N ^ 2) := ⟨pow_pos lv.1 _, lv.2.1.pow two_ne_zero, lv.2.2.pow_left _⟩
    have integral_exponent_matrix : ∀ l ∈ T, l.1 ^ D.n ∣ N := fun l m => hN ▸ (dvd_prod_of_mem (fun a : IntegralFieldRealization => a.1 ^ D.n) m).mul_left _
    obtain ⟨g, g1, g2⟩ := flat_bound_of_surjective_tests 𝒢 u T u1
    obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Submonoid (growth_subalgebra D.n), ∀ s, s ∈ 𝒮 ↔ s ∈ lie_matrix_subgroup D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ polynomial_ideal_point_set_condition d s.1 :=
      ⟨⟨⟨{s | s ∈ lie_matrix_subgroup D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ polynomial_ideal_point_set_condition d s.1}, fun ⟨a, b, _, c, d⟩ ⟨a', b', _, c', d'⟩ =>
        ⟨mul_mem a a', fun x m => by rw [Units.val_mul, ← mulVec_mulVec, b' x m, b x m], _, c.mul_left c', ideal_point_mul_left_right d d'⟩⟩,
        one_mem _, fun _ _ => one_mulVec _, 1, N.coprime_one_left, one_pos, by simp, 1, 1, by simp [pairing_condition_of_abs_det_le], by simp [pairing_condition_of_abs_det_le]⟩, fun _ => Iff.rfl⟩
    obtain ⟨𝒯, hT'⟩ : ∃ 𝒯 : Submonoid (growth_subalgebra D.n), ∀ r, r ∈ 𝒯 ↔ ∃ s ∈ 𝒮, s.1 ∈ Algebra.adjoin ℚ {ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z)} ∧ s ^ mm = r :=
      ⟨⟨⟨{r | ∃ s ∈ 𝒮, s.1 ∈ Algebra.adjoin ℚ {ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z)} ∧ s ^ mm = r}, by
        rintro _ _ ⟨a, a1, a2, rfl⟩ ⟨b, evr_100, blm_100, rfl⟩
        exact ⟨a * b, mul_mem a1 evr_100, mul_mem a2 blm_100, Commute.mul_pow (Units.ext (Algebra.commute_of_mem_adjoin_singleton_of_commute blm_100
          (Algebra.commute_of_mem_adjoin_self a2).symm)) mm⟩⟩, 1, one_mem _, one_mem _, one_pow _⟩, fun _ => Iff.rfl⟩
    have exi_136 := homogeneous_mem_span_of_degree_gt 𝒯 u T fun l m => by
      obtain ⟨s, s1, q, A, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102, sj, dominates_ackermann_of_graded_generators⟩ := mem_subfield_of_algebraic_sequence l m
      have exists_monic_division_degree_bound : ∀ a ∈ T, a ≠ l → a.1 ^ (2 * D.n + 1) ∣ _ := fun a b c =>
        (dvd_prod_of_mem (fun a : IntegralFieldRealization => a.1 ^ (2 * D.n + 1)) (mem_erase.2 ⟨c, b⟩)).mul_left 3
      have cartier_operator_of_perfect_field : ∀ a ∈ T, q.Coprime a := fun a b => mul_vec_eq_zero_of_det_ne_zero.of_dvd_right ((eq_or_ne a l).elim (fun e => e ▸ dvd_mul_right _ _) fun c =>
        ((dvd_pow_self _ (by omega)).trans (exists_monic_division_degree_bound a b c)).mul_left _)
      exact ⟨s ^ mm, (hT' _).2 ⟨s, (hS s).2 ⟨s1, s2, q, hN ▸ (mul_vec_eq_zero_of_det_ne_zero.of_dvd_right ((dvd_mul_right _ _).mul_left _)).mul_right
        (Nat.Coprime.prod_right fun a b => (cartier_operator_of_perfect_field a b).pow_right _), determinant_product_equations_of_pos⟩, sj, rfl⟩, dominates_ackermann_of_graded_generators, fun a b c => by
          rw [map_pow, ← conjugate_pow_2]; exact pow_mem (conjugate_mem_integral_matrices (u1 a b).1 (exists_monic_division_degree_bound a b c) (quadratic_forms_eq_sum_embeddings det_102 (a.2.coprime_iff_not_dvd.1 (cartier_operator_of_perfect_field a b).symm))) mm⟩
    clear mem_subfield_of_algebraic_sequence hB transcendence_basis_specialization_step exists_uniform_fixed_space_bounds ta adjoin_image_eq_top_of_base_change st permuted_coordinate_valuation_gap
    obtain ⟨ω, o⟩ : ∃ ω, ω = exists_factorial_unit_threshold_of_std (w (N ^ 2)) := ⟨_, rfl⟩
    have def_101 : ∀ l : IntegralFieldRealization, admissible_polynomial_family_estimate l ω ∈ matrices_over_subring D.n l := fun l => o ▸ transfer_of_algebraic_independent_images.2 ⟨matrix_transform_complexity _, matrix_transform_complexity _⟩
    have lift_compatibility_of_intertwining := (hG _).1 (mul_mem ((hG ω).2 (o ▸ ⟨weyl_element_anticommutes_cartan _ h_loc_6489, (funext fun i => ((Int.castRingHom ℚ).map_mulVec _ t i).symm).trans
      (congrArg prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (exists_injective_matrix_extension.2.2.1 _ h_loc_6489).1)⟩)) g1)
    have level_subgroup_of_matrix_and_polynomial : ∀ l : IntegralFieldRealization, ‖(N : ℚ_[l])‖ * ‖(admissible_polynomial_family_estimate l (ω * g)).1‖ ≤ 1 ∧ ‖(N : ℚ_[l])‖ * ‖(admissible_polynomial_family_estimate l (ω * g))⁻¹.1‖ ≤ 1 := fun l => by
      rw [map_mul]
      by_cases m : l ∈ T
      · have k : ∀ r : ℝ, 0 ≤ r → r ≤ l.1 ^ D.n → ‖(N : ℚ_[l])‖ * r ≤ 1 := fun r a b => (mul_le_mul (padic_norm_le_of_pow_dvd (integral_exponent_matrix l m)) b a (by positivity)).trans_eq (by
          rw [Padic.norm_p, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 l.2.ne_zero), one_pow])
        exact ⟨k _ (norm_nonneg _) (derivation_bound_of_galois (inv_mem (def_101 l)) (norm_le_of_mul_right_le (inv_mem ((g2 l).1 m)) (by simpa using (u1 l m).1.1))),
          k _ (norm_nonneg _) (norm_le_of_mul_right_le (def_101 l) (derivation_bound_of_galois ((g2 l).1 m) (by simpa only [_root_.mul_inv_rev, inv_mul_cancel_right, mul_inv_cancel_right] using (u1 l m).1.2)))⟩
      · exact (transfer_of_algebraic_independent_images.1 (mul_mem (def_101 l) ((g2 l).2 m))).imp (mul_le_one₀ (finitary_prime_condition.MatrixAction.factorial_exp_bound_le_log_sum N) (norm_nonneg _)) (mul_le_one₀ (finitary_prime_condition.MatrixAction.factorial_exp_bound_le_log_sum N) (norm_nonneg _))
    obtain ⟨A₁, e1⟩ := exists_integer_matrix_of_padic_bounds fun l => (padic_norm_nat_smul N (ω * g).1).trans_le (level_subgroup_of_matrix_and_polynomial l).1
    obtain ⟨A₂, e2⟩ := exists_integer_matrix_of_padic_bounds fun l => (padic_norm_nat_smul N (ω * g)⁻¹.1).trans_le (level_subgroup_of_matrix_and_polynomial l).2
    obtain ⟨A₃, spe_100⟩ := exists_integer_matrix_of_padic_bounds (X := (ω * g)⁻¹.1 * pairing_condition_of_abs_det_le (γ (N ^ 2)) * (ω * g).1) fun l => by
      rw [map_rational_conjugation, map_mul]
      by_cases m : l ∈ T
      · have := (galois_valuation_estimate (transfer_of_algebraic_independent_images.1 ((g2 l).1 m)).1 _).trans ((padic_value_prime_zpow (transfer_of_algebraic_independent_images.1 ((g2 l).1 m)).2 _).trans (triple_sub_one_mul_eq_zero l m _ h_loc_6489 (pow_mul' l.1 _ _ ▸ pow_dvd_pow_of_dvd (integral_exponent_matrix l m) 2)))
        simpa only [← o, _root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left] using this
      · have := transfer_of_algebraic_independent_images.1 (mul_mem (def_101 l) ((g2 l).2 m))
        exact (galois_valuation_estimate this.1 _).trans ((padic_value_prime_zpow this.2 _).trans (matrix_transform_complexity _))
    have := matrix_reduction_of_auxiliary_bounds N _ lv lift_compatibility_of_intertwining.1 lift_compatibility_of_intertwining.2 ⟨lv.1, (ω * g).det_ne_zero, A₁, A₂, e1, coe_units_inv (ω * g) ▸ e2⟩
      ⟨A₃, by rw [spe_100, ← mul_assoc, Units.mul_inv_cancel_left]⟩
    rw [← card_powerset, ← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
    refine le_trans (Set.encard_le_encard fun J m => ?_) ((Set.encard_image_le
      (fun Λ : Set (transform_compatible D.n ℚ) => T.filter fun l => ¬ ∀ B ∈ Λ, ‖(u l)⁻¹.1 * complex_linear_map_of_rational B‖ ≤ 1) _).trans this)
    obtain ⟨s, s1, s2⟩ := exi_136 J (mem_powerset.1 m)
    obtain ⟨s₀, s1, -, eval_sum_smul_basis⟩ := (hT' s).1 s1
    obtain ⟨mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, d, det_102, dominates_ackermann_of_graded_generators⟩ := (hS s₀).1 s1
    have finite_prime_condition_of_max_valuation_diff : s₀.1 ^ mm * pairing_condition_of_abs_det_le (w (N ^ 2))⁻¹.1 * (ω * g).1 = (s * g).1 := congrArg Units.val (show s₀ ^ mm * (exists_factorial_unit_threshold_of_std (w (N ^ 2)))⁻¹ * (ω * g) = s * g by
      rw [eval_sum_smul_basis, ← o, mul_assoc, inv_mul_cancel_left])
    have integral_polynomial_hypothesis_of_aux_conditions : ∀ l, (u l)⁻¹.1 * complex_linear_map_of_rational (s * g).1 = ((u l)⁻¹ * admissible_polynomial_family_estimate l s * u l * ((u l)⁻¹ * admissible_polynomial_family_estimate l g)).1 := fun l =>
      congrArg Units.val (show (u l)⁻¹ * admissible_polynomial_family_estimate l (s * g) = _ by simp [mul_assoc])
    refine ⟨_, ⟨s₀.1, d, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102, dominates_ackermann_of_graded_generators, rfl⟩, Finset.ext fun l => mem_filter.trans ⟨fun a => by_contra fun b => a.2 ?_, fun a =>
      ⟨mem_powerset.1 m a, fun b => (s2 l (mem_powerset.1 m a)).2 a (norm_le_of_mul_right_le ((g2 l).1 (mem_powerset.1 m a)) (integral_polynomial_hypothesis_of_aux_conditions l ▸ b _
        ⟨1, 1, N.coprime_one_left, by rw [finite_prime_condition_of_max_valuation_diff]; simp [pairing_condition_of_abs_det_le]⟩))⟩⟩⟩
    rintro X ⟨d', A, c, e⟩
    obtain n0 | n0 := D.n.eq_zero_or_pos
    · exact (padic_inv_norm_le_of_dvd zero_le_one).2 fun i => (n0 ▸ i).elim0
    have := (galois_valuation_estimate (matrix_transform_complexity A) _).trans (transfer_of_algebraic_independent_images.1 (mul_mem ((s2 l a.1).1 b) ((g2 l).1 a.1))).1
    rwa [← integral_polynomial_hypothesis_of_aux_conditions, mul_assoc, show complex_linear_map_of_rational _ * complex_linear_map_of_rational _ = _ from (map_mul (intermediate_field_of_polynomial_hypotheses ℚ_[l]) _ _).symm, ← finite_prime_condition_of_max_valuation_diff, ← e, Nat.cast_smul_eq_nsmul, map_nsmul, mul_smul_comm,
      ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul, level_subgroup.valuation_eq_one_of_not_dvd_2 (l.2.coprime_iff_not_dvd.1
        (c.of_dvd_right ((dvd_pow_self _ n0.ne').trans (integral_exponent_matrix l a.1))).symm), one_mul] at this
  have fin : 𝔅.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i E
    (lie_102 T a).not_gt (b ▸ Nat.lt_two_pow_self)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B + E + 2 := ⟨_, rfl⟩
  have mixed_anticommutator_eq_scaled_delta : N₀ ≤ Y ^ c₁ := n0.trans (Nat.pow_le_pow_left (by omega) _)
  have y2 : N₀ + 2 ≤ Y ^ (c₁ + 2) := by
    have := Nat.mul_le_mul_left (Y ^ c₁) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 2)
    have := Nat.pow_pos (n := c₁) (show 0 < Y by omega)
    rw [pow_add]; omega
  refine ⟨d₁ * d₂ * N₁ * c₀, fin.toFinset.image (·.1), Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ta.van_200.1 d2) exi_145.1) (hc ▸ Nat.mul_pos
    (Nat.factorial_pos _) (Int.natAbs_pos.2 fun z => killing_det_ne_zero (R := ℚ) D.mem ((Int.cast_det (scaled_mul_mem_filtration D.L ℤ)).symm.trans (by rw [z, Int.cast_zero])))), ?_,
    (Nat.pow_le_pow_right two_pos card_image_le).trans (lie_102 _ fin.coe_toFinset.le), fun l _ W a b c x m => ?_⟩
  · rw [← hY, pow_add, pow_add, pow_add, pow_add, pow_mul, pow_one]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (ta.van_200.2.1.trans mixed_anticommutator_eq_scaled_delta) (d3.trans (Nat.pow_le_pow_left y2 _))) (by omega))
      (Nat.lt_pow_self (by omega)).le).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  · obtain ⟨x₀, p, q⟩ := not_not.1 (fun k => b (mem_image.2 ⟨⟨l, Fact.out⟩, fin.mem_toFinset.2 ((hB _).2 ⟨a, W, c, k⟩), rfl⟩)) x m
    exact ⟨x₀, p, q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) (by omega)) (norm_nonneg _))⟩
end finite_scale_index.integral_polynomial_hypothesis.fin_orthonormal_basis
namespace finite_scale_index.integral_polynomial_hypothesis.level_subgroup
open Matrix finite_scale_index.L finite_scale_index.E.comm_ring_condition Module Filter NumberField
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (Equ_100 complex_linear_map_of_rational conjugate_orbit_condition analytic_matrix_condition_17)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (PadicComplexValuation WeightedIrreducibilityBounds)
open polynomial_differentiation_condition_1 (com_124)
open A (recursive_bound_iff_norm_le norm_mul_vec_le_of_norm_le_one integral_automorphism_iff trace_span_of_paired_scalars mem_normalizer_iff_1 mem_fixed_kernel_iff norm_sub_le_of_ultrametric norm_add_le_of_ultrametric)
open B (mem_stabilizer_iff_1 exists_extension_matrix_data)
theorem field_bound_of_product_dimension {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (ch : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_family_1 c) (h_loc_9632 : chart_index_and_discriminant_condition) (derivative_in_chart : local_valuation_condition_12) (mul_le_small_rpow : number_field_prime_condition) (differentiable_at_jacobian_det : theta_uniformization_of_tensor_stabilizers) (transcendence_basis_specialization_step : frobenius_intertwining_matrix_criterion) (adjoin_image_eq_top_of_base_change : product_locus_dimension_bound_1) (st : algebraic_ratio_approximation) (graded_domain_degree_bound : differential_estimate_1)
    (sl : tagged_matrix_inverse_separation_condition) (valuation_property_of_number_field : padic_matrix_image_of_inf_condition) (S : DerivationEmbeddingInvariance) (ty : linearized_chart_valuation_condition) {f₀ : ℕ} (_ : f₀ ≤ valuation_filtration_piece) (D : IsHypersurfacePresentation) (hn : D.n ≤ valuation_filtration_piece) {mm : ℕ} (mem_of_iterate_smul_relation : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.minimal_polynomial_coefficients S D mm c)
    (tr : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.root_coroot_witness_predicate D c) : ∃ c ≤ PolynomialMethods.A 20 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.minimal_polynomial_degree S D mm f₀ c := by
  obtain ⟨c₁, _, ch⟩ := ch
  obtain ⟨c₂, _, mem_of_iterate_smul_relation⟩ := mem_of_iterate_smul_relation
  obtain ⟨c₃, _, tr⟩ := tr
  obtain ⟨c₄, h₄, wf⟩ := exists_parameter_le_self_pow D.n
  obtain ⟨h_loc_8047, h₅, derivative_transformed_section⟩ := finitary_prime_condition.EventuallyRingHom.valuation_step_of_product_dimension_bound ((D.n + 1) ^ (D.n + 1))
  replace h₄ : c₄ ≤ PolynomialMethods.A 1 valuation_filtration_piece := h₄.trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  replace h₅ : h_loc_8047 ≤ PolynomialMethods.A 6 valuation_filtration_piece := h₅.trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  obtain ⟨c₆, e₆⟩ : ∃ c, c = (c₃ + 1) * h_loc_8047 + c₃ + c₂ + 1 + 1 := ⟨_, rfl⟩
  refine ⟨((D.n + 1) ^ (D.n + 1) * f₀ + c₆ + 4 + 1) * c₁ * (c₂ + 3) * c₄, by subst e₆; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun k y R U t B _ G e K _ p v σ E x w 𝔱 δ₀ F kf s h transform_polynomial_pair => ?_⟩
  have bifiltration_and_deriv_compatibility_of_over := (ty D U y G.eventually_common_zero_condition.1).1
  obtain ⟨s1, -, mul_vec_eq_zero_of_det_ne_zero⟩ := st D U y G.eventually_common_zero_condition.1.1
  obtain ⟨cont_diff_at_smul_fderiv_apply, -, cm, -⟩ := mul_vec_eq_zero_of_det_ne_zero e F
  obtain ⟨le, B', z, f, d, b', T⟩ := exists_bounded_adjoint_kernel tr h.padic_complex_valuation_partial_deriv
  obtain ⟨-, coeff_add_2, -, -, -, sF⟩ := sl D U y e 𝔱 B' z f d G.eventually_common_zero_condition.1.1 F T le
  obtain ⟨fd, fr, definable_coordinate_bounds, st'⟩ := exists_bounded_conjugate_fields T
  generalize hF : IntermediateField.adjoin ℚ (f.rootSet ℂ) = F₁ at *
  haveI := exists_extension_matrix_data F₁
  have pri_104 := derivative_transformed_section F₁ F₁ _ B' fr hF.symm le_rfl fun x m => ⟨⟨f, T.cont_diff_and_polynomial_of_linear_generators.1, Polynomial.aeval_eq_zero_of_mem_rootSet m⟩,
    fun σ => T.cont_diff_and_polynomial_of_linear_generators.2.2.2.2 _ (definable_coordinate_bounds σ x m)⟩
  obtain ⟨d₂, 𝓑, d0, pulled_back_operator_condition, valuation_det_le_of_span, mem_of_iterate_smul_relation⟩ := mem_of_iterate_smul_relation k y R U t B ‹_› G p v σ E x w 𝔱 δ₀ s h
  replace h := h.padic_complex_valuation_partial_deriv
  obtain ⟨h_arg_540, nb, exi_145⟩ := G.eventually_common_zero_condition.2
  obtain ⟨⟨Ω, option_equiv_left_rename_some, def_101, local_orbit_comparison⟩, -⟩ := wf D.L e _ (killing_det_ne_zero D.mem) cont_diff_at_smul_fderiv_apply coeff_add_2
  obtain ⟨r, hr⟩ : ∃ r, r = (discr F₁).natAbs * d * d₂ * p * h_arg_540 := ⟨_, rfl⟩
  have projection_eq_of_bracket_eq_zero := h.1
  have tendsto_inv_pow_at_top_zero : 0 < r := by have := Int.natAbs_pos.2 (discr_ne_zero F₁); have := T.van_200.1; have := exi_145.1; rw [hr]; positivity
  have com_109 := Int.natAbs_pos.2 (discr_ne_zero K)
  choose τ t1 t2 using fun ω : Ω => transform_polynomial_pair _ (def_101 ω.2)
  choose l u _ l1 exists_square_decomposition_of_quartic exi_119 exists_affine_fourth_power_repr using fun ω : Ω => ch (BoundedAnalyticChart F₁ ⊓ BoundedAnalyticChart K) (τ ω) (r * (discr K).natAbs) 𝓑 ⟨F₁ ⊔ K, inferInstance,
    le_inf (integral_polynomial_hypothesis.B.bounded_analytic_chart_antitone le_sup_left) (integral_polynomial_hypothesis.B.bounded_analytic_chart_antitone le_sup_right)⟩ (fun ρ m => ⟨mem_stabilizer_iff_1.2 fun a i => (congrArg (τ ω)
      (mem_stabilizer_iff_1.1 m.1 _ (st' (τ ω)⁻¹ a i))).trans ((τ ω).apply_symm_apply a), (BoundedAnalyticChart K).mul_mem ((BoundedAnalyticChart K).mul_mem (t1 ω) m.2) (inv_mem (t1 ω))⟩)
    (by positivity) fun q O ρ a b c i => ⟨(h_loc_9632 F₁).2 q O ρ a (fun j => b (by rw [hr]; simp only [mul_assoc]; exact j.mul_right _)) c i,
      (h_loc_9632 K).2 q O ρ a (fun j => b (j.mul_left _)) c i⟩
  have exists_monic_division_degree_bound : ∀ ω, l ω ^ (c₂ + 3) ∣ ∏ ω, l ω ^ (c₂ + 3) := fun ω => Finset.dvd_prod_of_mem _ (Finset.mem_univ ω)
  have ne : ∀ ω, l ω ≠ p := fun ω j => l1 ω (by rw [hr, j]; exact ((dvd_mul_left _ _).mul_right _).mul_right _)
  refine ⟨∏ ω, l ω ^ (c₂ + 3), ⟨Finset.prod_pos fun ω _ => pow_pos (u ω).hp.1.pos _, fun p' v' σ' E' x' w' h_arg_1795 δ' s' n' cn h' => ?_⟩, ?_⟩
  · obtain ⟨le', _, z', f', d', -, T'⟩ := exists_bounded_adjoint_kernel tr h'
    obtain ⟨-, ca', -, eval_product_coeff_relation, -⟩ := sl D U y e h_arg_1795 _ z' f' d' G.eventually_common_zero_condition.1.1 F T' le'
    have lv := arithmetic_family_of_base v.hp.1 projection_eq_of_bracket_eq_zero fun j : p ∣ ∏ ω, l ω ^ (c₂ + 3) => let ⟨ω, _, i⟩ := (v.hp.1.prime.dvd_finset_prod_iff fun ω => l ω ^ (c₂ + 3)).1 j
      ne ω ((Nat.prime_dvd_prime_iff_eq v.hp.1 (u ω).hp.1).1 (v.hp.1.dvd_of_dvd_pow i)).symm
    have polynomial_model_element := arithmetic_family_of_base v'.hp.1 h'.1 n'
    generalize ∏ ω, l ω ^ (c₂ + 3) = N at *
    refine fin differentiable_at_jacobian_det (a := com_124 (pairing_condition_of_abs_det_le (w (3 * N)).1)) (a' := (com_124 (pairing_condition_of_abs_det_le (w' (3 * N)).1))⁻¹) cont_diff_at_smul_fderiv_apply coeff_add_2 local_orbit_comparison fun ω m => ?_
    obtain ⟨ω, rfl⟩ : ∃ ω' : Ω, ω'.1 = ω := ⟨⟨ω, m⟩, rfl⟩
    haveI := Fact.mk (u ω).hp.1
    haveI := exists_extension_matrix_data (F₁ ⊔ K)
    obtain ⟨ν, ⟨τ', bounded_polynomial_projection, integral_projection_criterion⟩, -⟩ := derivative_in_chart _ (u ω) (F₁ ⊔ K)
    have h_loc_18215 : ∀ {A : Equ_100}, A ≤ F₁ ⊔ K → (τ ω)⁻¹ * (u ω).σ ∈ BoundedAnalyticChart A → ∀ a ∈ A, τ' a = τ ω a := fun i j a m =>
      (integral_projection_criterion a (i m)).trans ((RingEquiv.symm_apply_eq _).1 (mem_stabilizer_iff_1.1 j a m))
    exact level_subgroup.N.con_101 mul_le_small_rpow transcendence_basis_specialization_step adjoin_image_eq_top_of_base_change st graded_domain_degree_bound valuation_property_of_number_field R G bifiltration_and_deriv_compatibility_of_over F s s' h h' T T' coeff_add_2 ca' eval_product_coeff_relation exi_145 (ne ω) (fun j => n' (by
      rw [← j]; exact (dvd_pow_self _ (by omega)).trans (exists_monic_division_degree_bound ω))) (fun j => l1 ω (by rw [hr]; exact (j.mul_left _).mul_right _))
      (fun j => l1 ω (by rw [hr]; exact ((((j.mul_left _).mul_right _).mul_right _).mul_right _).mul_right _)) (exists_monic_division_degree_bound ω) cn
      (fun W => mem_of_iterate_smul_relation _ W (fun j => l1 ω (by rw [hr, mul_assoc _ d₂]; exact ((j.mul_left _).mul_right _).mul_right _)) (exists_square_decomposition_of_quartic ω)) lv polynomial_model_element bounded_polynomial_projection
      (mem_stabilizer_iff_1.2 fun a m => (h_loc_18215 le_sup_right (exi_119 ω).2 a m).trans (mem_stabilizer_iff_1.1 (t1 ω) a m)) ⟨(t2 ω).1, fun b m =>
        .trans (funext fun i => h_loc_18215 le_sup_left (exi_119 ω).1 _ (by rw [one_mulVec]; exact sF b m i)) ((t2 ω).2 b m)⟩
  · have analytic_at_of_local_condition : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
    have q0 : (1 : ℝ) ≤ p + E := by exact_mod_cast (by omega : 1 ≤ p + E)
    have h_loc_21460 := Real.log_nonneg q0
    have exi_122 : (0 : ℝ) ≤ B := B.cast_nonneg
    have mixed_anticommutator_eq_scaled_delta : Real.log (B + E + p : ℕ) ≤ B + Real.log (p + E) := by
      rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by linarith)]
      push_cast; nlinarith [Real.add_one_le_exp (B : ℝ)]
    have y2 : r ≤ (B + E + p) ^ c₆ := by
      have : B' ≤ (B + E + p) ^ c₃ := b'.trans (Nat.pow_le_pow_left (by omega) _)
      have : 0 < (B + E + p) ^ c₃ := by positivity
      rw [hr, e₆, pow_succ, pow_succ, pow_add, pow_add, pow_mul, pow_succ]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (pri_104.trans (Nat.pow_le_pow_left (by nlinarith) _))
        (T.van_200.2.1.trans ‹_›)) (pulled_back_operator_condition.trans (Nat.pow_le_pow_left (by omega) _))) (by omega)) (by omega)
    have h_le_4472 := Real.log_le_log (Nat.cast_pos.2 tendsto_inv_pow_at_top_zero) (Nat.cast_le.2 y2)
    have distinguished_value_2 := Real.log_le_log (by positivity) (Nat.cast_le.2 (valuation_det_le_of_span.trans (by omega : E ≤ B + E + p)))
    rw [Nat.cast_pow, Real.log_pow] at h_le_4472 distinguished_value_2
    have h_loc_9460 : ((BoundedAnalyticChart F₁ ⊓ BoundedAnalyticChart K).index : ℝ) ≤ ((D.n + 1) ^ (D.n + 1) * f₀ : ℕ) := Nat.cast_le.2 (Subgroup.index_inf_le.trans
      (Nat.mul_le_mul ((h_loc_9632 F₁).1.trans_le fr) ((h_loc_9632 K).1.trans_le kf)))
    rw [Nat.cast_mul r, Real.log_mul (by positivity) (by positivity), Nat.cast_natAbs, Int.cast_abs] at exists_affine_fourth_power_repr
    generalize (D.n + 1) ^ (D.n + 1) * f₀ = I at *
    obtain ⟨X, hX⟩ : ∃ X, X = B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2 := ⟨_, rfl⟩
    have deformed_anticommutator : 2 ≤ X := by linarith
    rw [← hX, Nat.cast_prod, pow_mul]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun ω _ => ?_) ((Finset.prod_const _).trans_le
      (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (by simpa using option_equiv_left_rename_some)))
    rw [Nat.cast_pow, pow_mul, pow_mul, pow_succ X]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((exists_affine_fourth_power_repr ω).trans (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg r; positivity)
      (le_trans ?_ (mul_le_mul_of_nonneg_right (integral_polynomial_hypothesis.B.nat_cast_le_self_indexed_pow deformed_anticommutator _) (by linarith))) _)) _
    push_cast at distinguished_value_2 h_le_4472 mixed_anticommutator_eq_scaled_delta ⊢
    nlinarith [mul_le_mul_of_nonneg_left (show Real.log (B + E + p) ≤ X by linarith) (Nat.cast_nonneg c₆), Real.log_two_gt_d9,
      (Nat.cast_nonneg 𝓑.card : (0 : ℝ) ≤ _), (Nat.cast_nonneg I : (0 : ℝ) ≤ _)]
end finite_scale_index.integral_polynomial_hypothesis.level_subgroup
namespace finite_scale_index.integral_polynomial_hypothesis.coordinate_norm_bound_1
open Matrix NumberField Module L finitary_prime_condition.MatrixAction B Filter Topology
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100 SiegelGeneratorStep)
open E (Equ_100 embedded_point_condition complex_linear_map_of_rational conjugate_orbit_condition subfield_descent_with_bounds intermediate_field_boundedness)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open indexed_polynomial_row.R (valuation_le_one_of_aut norm_embedding_le_mul_height_of_ne_zero witt_level_representation_bound linear_map_mem_of_span mul_vec_mem_of_span commutator_mem_of_ad_mem ex_mem_closed_unit_ball complexify_quadratic_matrix_mul_vec theta_data_image complexify_fixed_by_automorphism)
open finitary_prime_condition (Val SeparatingLevelCoordinates PadicComplexValuation exists_homogeneous_polynomial_over_algebra)
open finite_scale_index.LT (rational_to_complex_linear ad_complexification_1 complexify_ad_mul_vec_2)
open polynomial_differentiation_condition_1 (com_124)
open scoped IntermediateField
open finitary_prime_condition (inv_smul_labelled_row_array ZeroFreePolydisc WeightedIrreducibilityBounds)
open finitary_prime_condition (inv_smul_labelled_row_array ZeroFreePolydisc WeightedIrreducibilityBounds)
open finitary_prime_condition.subspace_weight (inj valuation_bound_polynomial_eval projective_bound_of_coeff_le)
open indexed_polynomial_row.R (invariant_lie_subalgebra_of_reduction exists_local_bound_of_lie_factor_iso)
theorem uniform_product_locus_bound {S : DerivationEmbeddingInvariance} (lv : F.CanonicalHeights_1) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (determinant_equations_of_frame : continuous_measure_bound_1) (val : prime_field_principle) (adjoint_transform_sub_valuation_le : frobenius_intertwining_matrix_criterion) (log : polynomial_relation_condition_18) (wf : AdmissibleHeightParameters) (ta : root_coroot_compatibility_3) (weighted_monomial_mem : tagged_matrix_inverse_separation_condition) (uniform_bounds_of_certificates : algebraic_ratio_approximation)
    (gen : product_locus_dimension_bound_1) (base_bound_of_witness : finitary_prime_condition.kernel_generator_valuation_condition_1) (valuation_specialization_of_integral_generator : MatrixReduction.even_theta_valuation_condition S) (ty : linearized_chart_valuation_condition) (D' D : IsHypersurfacePresentation) (mm : ℕ) : PolynomialMethods.NumberFieldPolynomials_5.minimal_polynomial_data S D D' mm 1 := by
  rintro k y R U t B - gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ ex exists_ring_maps_with_nilpotent_images ev ⟨projection_eq_of_bracket_eq_zero, r₀, γ, c, f, δ₁, mk, transcendence_basis_specialization_step, -, -, exists_subst_hom_preserving_constant, kronecker_mul_vec_apply_1, -⟩ transform_polynomial_pair integral_matrix_hypotheses_of_growth m0 H M exists_uniform_length_of_degree_growth
  rw [ev] at mk
  rw [pow_one]
  have h_mem_1071 := gp.eventually_common_zero_condition.1.1
  obtain ⟨cont_diff_at_smul_fderiv_apply, ae, ce, -, option_elim_comp_1, ge⟩ := (uniform_bounds_of_certificates D U y h_mem_1071).2.2 e exists_ring_maps_with_nilpotent_images.fac.1
  obtain ⟨_, adjoin_image_eq_top_of_base_change⟩ := gen D
  obtain ⟨g1, -, g2, lift_compatibility_of_intertwining⟩ := adjoin_image_eq_top_of_base_change y U t B gp (ty D U y gp.eventually_common_zero_condition.1).1
  have matrix_reduction_of_auxiliary_bounds : D.exists_common_valuation_denominator 𝔱 = 𝔱 := Submodule.ext fun b => mem_matrix_centralizer_iff.trans (transcendence_basis_specialization_step.tor.2.1 b).symm
  obtain ⟨N, prime_power_coordinate_2, exi_145⟩ := transcendence_basis_specialization_step.reg.2
  obtain ⟨_, tt⟩ := ta D
  obtain ⟨_, _, _, T⟩ := tt 𝔱 x δ N transcendence_basis_specialization_step.tor.1 matrix_reduction_of_auxiliary_bounds transcendence_basis_specialization_step.reg.1 exi_145 transcendence_basis_specialization_step.tor.2.2
  obtain ⟨⟨ArithmeticProjectorData⟩, operator_relations_of_anticommutation, -⟩ := weighted_monomial_mem D U y e 𝔱 _ _ _ _ h_mem_1071 exists_ring_maps_with_nilpotent_images.fac.1 T (exists_subst_hom_preserving_constant.trans (sup_le_sup_left inf_le_left _))
  clear adjoin_image_eq_top_of_base_change tt T
  have zero_free_polydisc_iff_ring_bifiltration := projective_bound_of_coeff_le exists_ring_maps_with_nilpotent_images h_mem_1071.1.2.1 (invariant_lie_subalgebra_of_reduction lie_normalizer_reduction_1 h_mem_1071) (invariant_lie_subalgebra_of_reduction lie_normalizer_reduction_1 ex.1)
  have hw : ∀ γ ∈ D.norm_kronecker_eq_mul 3, D.Hom D (pairing_condition_of_abs_det_le γ.1) := fun γ u => ((lv D 3).2 γ (((lv D 3).1 γ).1 u).1).2.2
  have bounded_weighted_family_estimate : ∀ M, Ari_100 p M → Commute (com_124 (pairing_condition_of_abs_det_le (w M).1)) e := fun M u => ge _ (transcendence_basis_specialization_step.cyclotomic_exponents_compatible M u).1 fun a h => g2.le
    (Submodule.span_le (p := (D.aev_100 _).comap (pairing_condition_of_abs_det_le (w M).1).mulVecLin).2 (by
      rintro _ ⟨a, u1, b, mem_subfield_of_algebraic_sequence, rfl⟩
      exact Submodule.subset_span ⟨_, (kronecker_mul_vec_apply_1 M u).2 a u1, _, (kronecker_mul_vec_apply_1 M u).2 b mem_subfield_of_algebraic_sequence, SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (hw _ (transcendence_basis_specialization_step.cyclotomic_exponents_compatible M u).1).1 a b⟩) (g2.ge h))
  have cp : ∀ l : ℕ, [Fact l.Prime] → l ≠ p → l.Coprime p := fun l _ => (Nat.coprime_primes Fact.out v.hp.1).2
  have loc : ∀ (l : ℕ) [Fact l.Prime] (u : PadicComplexValuation l), l ≠ p → ∃ W : transform_compatible D.n ℂ, IsUnit W ∧ Commute W e ∧
      (∀ M, Ari_100 p M → SeparatingLevelCoordinates u.toVal (u.ν M) (W - com_124 (pairing_condition_of_abs_det_le (w M).1))) ∧ ∀ π ∈ Algebra.adjoin ℂ {com_124 δ}, π * π = π →
        ∃ π' : transform_compatible D'.n ℂ, SeparatingLevelCoordinates u.toVal 1 ((d : ℂ) • π') ∧ ψ * W * π = π' * (ψ * W) := fun l _ u lp => by
    obtain ⟨W, ap, kw, -, -, fx⟩ := adjoint_transform_sub_valuation_le D _ k y R σ p v r₀ γ c E f x w 𝔱 δ δ₁ projection_eq_of_bracket_eq_zero mk transcendence_basis_specialization_step l lp
    have eta_100 := log _ _ l _ ⟨_, D.mem⟩ (mem_level_three_of_related R l σ)
    obtain ⟨A, A', a1, a2, a3⟩ := exists_ad_intertwining_of_power_intertwining eta_100.1 (log _ _ l _ ⟨_, D'.mem⟩ (mem_level_three_of_related R' l σ)).1 m0
    obtain ⟨id, weierstrass_invariants_and_torsion_mem⟩ := integral_matrix_hypotheses_of_growth.2 l u A' lp a2
    replace weierstrass_invariants_and_torsion_mem := weierstrass_invariants_and_torsion_mem U' ex
    have cm := commute_map_of_commute u.κ ap (fun j => ⟨mul_pos three_pos (pow_pos (Fact.out : l.Prime).pos j), dvd_mul_right _ _,
      (cp 3 projection_eq_of_bracket_eq_zero.ne).mul_left ((cp l lp).pow_left j)⟩) bounded_weighted_family_estimate
    have hm := map_ad_intertwining u.κ kw.1.2
    have un : IsUnit (W.map u.κ) := kw.1.1.map u.κ.mapMatrix
    have n0 : ∀ {V}, exists_spanning_field_generators D.L (D.subobject_of_weighted_submodule y) ≤ exists_spanning_field_generators D.L V → u.κ ∘ A ∈ exists_spanning_field_generators D.L (exists_uniform_bound_of_small_sq_integral V) := fun h => mem_extended_span_iff.2 (Submodule.span_mono (Set.image_mono h)
      (mem_extended_span_iff.1 (mem_normalizer_iff_1.2 (map_matrix_ad u.κ A ▸ mul_vec_mem_of_mem_adjoin_1 (completion_limit_of_lie_relations (valuation_matrix_aeval R mk) (valuation_specialization_of_integral_generator D _ y γ _ mk (small_range_sequence_of_det h_mem_1071.1.1)) u.κ) (mul_vec_mem_of_mem_adjoin u.κ (eta_100.2 A a1).1)))))
    have evr_100 : ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, ad D'.L ℂ (u.κ ∘ A') *ᵥ com_124 β *ᵥ a = com_124 β *ᵥ ad D.L ℂ (u.κ ∘ A) *ᵥ a :=
      (linear_map_mem_of_span (S := ((ad D'.L ℂ _).mulVecLin ∘ₗ (com_124 β).mulVecLin).eqLocus ((com_124 β).mulVecLin ∘ₗ (ad D.L ℂ _).mulVecLin))).2 fun a h => by
        have := congrArg (u.κ ∘ ·) (a3 (map_mod_principal β) (coordinate_lift_mul_vec a) fun j => (congrArg (_ *ᵥ ·) (finitary_prime_condition.MatrixAction.map_matrix_mul_vec (Rat.castHom ℚ_[l]) β a)).symm.trans (H l j a h))
        simp only [finitary_prime_condition.MatrixAction.map_matrix_mul_vec, map_matrix_ad, complex_coordinate_lift, show (map_mod_principal β).map u.κ = com_124 β from Matrix.ext fun _ _ => map_ratCast u.κ _] at this
        exact this
    have blm_100 : ∀ z, ad D.L ℂ (u.κ ∘ A) *ᵥ z = 0 → ad D'.L ℂ (u.κ ∘ A') *ᵥ ψ *ᵥ z = 0 := fun z h0 => by
      obtain ⟨a, h, q : e *ᵥ a = e *ᵥ z⟩ := option_elim_comp_1.ge ⟨z, rfl⟩
      have power_growth_estimate_of_le_pow := ce _ (n0 (commutator_stable_iff_exists_lie_element lie_normalizer_reduction_1 h_mem_1071 gp.eventually_common_zero_condition.1.2.1))
      rw [← valuation_bound_polynomial_eval exists_ring_maps_with_nilpotent_images.psi.1 q, exists_ring_maps_with_nilpotent_images.psi.2 a h, mulVec_mulVec, ((uniform_bounds_of_certificates D' U' y' ex.1).2.2 e' exists_ring_maps_with_nilpotent_images.fac.2).2.2.1 _ weierstrass_invariants_and_torsion_mem.1, ← mulVec_mulVec, evr_100 a h,
        ← exists_ring_maps_with_nilpotent_images.psi.2 _ (mem_normalizer_iff_1.1 (n0 (weighted_submodule_dimension_le lie_normalizer_reduction_1 h_mem_1071 gp.eventually_common_zero_condition.1.2.1)) a h), ← mulVec_zero ψ, ← h0]
      exact valuation_bound_polynomial_eval exists_ring_maps_with_nilpotent_images.psi.1 (by rw [mulVec_mulVec, mulVec_mulVec, ← power_growth_estimate_of_le_pow, ← mulVec_mulVec, ← mulVec_mulVec, q])
    refine ⟨W.map u.κ, un, cm, fun M h i j => ?_, fun π hπ e2 => (determinant_equations_of_frame _ _ D.L D'.L _ ArithmeticProjectorData e e' (ψ * W.map u.κ) (com_124 δ) _ (killing_det_ne_zero D.mem)
      ⟨cont_diff_at_smul_fderiv_apply, zero_free_polydisc_iff_ring_bifiltration.2.1, ?_, ?_, fun a => ?_⟩ (fun s hs => ⟨ce _ (mem_normalizer_iff_1.2 (commutator_mem_of_ad_mem (fun a u b v => g2.le (Submodule.subset_span
        ⟨a, exists_subst_hom_preserving_constant u, b, le_sup_left (a := map_aeval_eq_zero_of_ker_le D U) v, rfl⟩)) s hs)), (linear_map_mem_of_span (S := (mulVecLin _).eqLocus LinearMap.id)).2 (fun a h =>
          (complexify_quadratic_matrix_mul_vec δ a).trans (congrArg _ ((transcendence_basis_specialization_step.tor.2.2 a).1 h))) hs, weierstrass_invariants_and_torsion_mem.2.2 _ (exists_ring_maps_with_nilpotent_images.fac.2.2.2.prop.2.1 (zero_free_polydisc_iff_ring_bifiltration.2.2.2.1.le ⟨_, mulVec_mulVec s ψ _⟩)) ?_⟩)
      (map_ad_intertwining (Rat.castHom ℂ) transcendence_basis_specialization_step.reg.1.1) π hπ e2).imp fun π' q => ⟨id π' q.1 q.2.1, q.2.2⟩⟩
    · rw [← complex_linear_map_eq_complexification u.κ, ← map_natCast u.κ, u.nm, Matrix.sub_apply, map_apply, map_apply, ← map_sub, u.nm]
      exact ap M h i j
    · rw [Matrix.mul_assoc, cm.eq, ← Matrix.mul_assoc, exists_ring_maps_with_nilpotent_images.psi.1]
    · rw [mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 un)), zero_free_polydisc_iff_ring_bifiltration.2.2.2.1]
    · rw [Matrix.mul_assoc, hm, mulVec_mulVec, cm.eq, ← mulVec_mulVec, ← Matrix.mul_assoc, zero_free_polydisc_iff_ring_bifiltration.2.2.2.2, mulVec_mulVec, Matrix.mul_assoc]
    rw [← mulVec_mulVec]
    refine blm_100 _ ((mulVec_mulVec _ _ _).trans (mul_vec_mem_of_span (V := ⊥) (fun a h => ?_) s hs))
    rw [← mulVec_mulVec, ← complex_coordinate_lift u.κ, ← finitary_prime_condition.MatrixAction.map_matrix_mul_vec]
    exact (ad_map_eq_zero_iff _).2 (ad_mul_vec_eq_zero_of_fixed a1 (fx a h))
  obtain ⟨N₁, n1, map_zeta_ratio_inv_action⟩ := exists_idempotent_of_prime_components transcendence_basis_specialization_step.sep.1
  obtain ⟨N₂, power_growth_estimate_of_le_pow, _, determinant_product_equations_of_fintype⟩ := exists_local_bound_of_lie_factor_iso lie_normalizer_reduction_1 h_mem_1071 ex.1 exists_ring_maps_with_nilpotent_images 1
  rw [one_pow, mul_one] at determinant_product_equations_of_fintype
  obtain ⟨X, N₃, hX, polynomial_bound_by_sixth_power, unit_equation_ratio_height_le⟩ := inv_mem_and_lie_automorphism (inj zero_free_polydisc_iff_ring_bifiltration) (fun i j => is_algebraic_of_constant_image power_growth_estimate_of_le_pow (determinant_product_equations_of_fintype i j)) ae
  obtain ⟨n, hn⟩ : ∃ n, n = N₂ * (1 * (N₁ * (1 * (N₃ * 1)))) := ⟨_, rfl⟩
  have n0 : 0 < n := hn ▸ by positivity
  obtain ⟨j, M₁, pM, leibniz_defect_le_1⟩ := Nat.exists_eq_pow_mul_and_not_dvd (pow_pos n0 3).ne' p (by omega)
  have scaled_observable_family := (v.hp.1.coprime_iff_not_dvd.2 pM).symm
  have h_le_7753 : Ari_100 p (M * M₁) := ⟨mul_pos exists_uniform_length_of_degree_growth.1 (Nat.pos_of_ne_zero fun h => pM (h ▸ dvd_zero p)), exists_uniform_length_of_degree_growth.2.1.mul_right _, exists_uniform_length_of_degree_growth.2.2.mul_left scaled_observable_family⟩
  obtain ⟨hg, cg, st, kronecker_mul_vec_apply_1, lc⟩ := And.intro (transcendence_basis_specialization_step.cyclotomic_exponents_compatible _ h_le_7753).1 (And.intro (bounded_weighted_family_estimate _ h_le_7753) (And.intro (transcendence_basis_specialization_step.step _ h_le_7753) (And.intro (kronecker_mul_vec_apply_1 _ h_le_7753).2
    fun (l : ℕ) [Fact l.Prime] u a => (loc l u a).imp fun _ => And.imp_right (And.imp_right (And.imp_left (· _ h_le_7753))))))
  clear loc bounded_weighted_family_estimate
  generalize w (M * M₁) = g at *
  have e1 : pairing_condition_of_abs_det_le g.1 * pairing_condition_of_abs_det_le g⁻¹.1 = 1 := (lift_mul_inv_and_inv_mul g).1
  have mm : ∀ A B : transform_compatible D.n ℚ, com_124 (A * B) = com_124 A * com_124 B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℂ)
  have spe_100 : com_124 (pairing_condition_of_abs_det_le g.1) * com_124 (pairing_condition_of_abs_det_le g⁻¹.1) = 1 := by rw [← mm, e1]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have invariant_form_functional := IsUnit.of_mul_eq_one _ spe_100
  obtain ⟨mp, t1, t2, matrix_submodule_bound_combined⟩ := fixed_space_ideal_condition (hw _ hg) (hw _ (inv_mem hg)) e1 ⟨transcendence_basis_specialization_step.tor.1, matrix_reduction_of_auxiliary_bounds, transcendence_basis_specialization_step.tor.2.2⟩ exi_145 rfl rfl
  have sum_mul_map_sub_sum : 𝔱.map (pairing_condition_of_abs_det_le g.1).mulVecLin ≤ map_aeval_eq_zero_of_ker_le D U ⊔ scaled_matrix_product_expansion D U t := Submodule.map_le_iff_le_comap.2 fun a h => kronecker_mul_vec_apply_1 a (exists_subst_hom_preserving_constant h)
  rw [← local_approximation_bound.action_matrix_mul_vec] at st
  refine ⟨_, _, _, mp, ⟨t1, ⟨homogenize_mul_2 (homogenize_mul_2 (hw _ hg) transcendence_basis_specialization_step.reg.1) (hw _ (inv_mem hg)), ⟨N, by omega, t2⟩, mp ▸ matrix_submodule_bound_combined ▸ transcendence_basis_specialization_step.sep⟩,
    lift_compatibility_of_intertwining _ ⟨t1.1.1, g1.1.2.1, derivation_residue_set_le_iff.2 sum_mul_map_sub_sum t1.1.2.2⟩, sum_mul_map_sub_sum⟩, ⟨d, by omega, integral_matrix_hypotheses_of_growth.1, j, fun π hπ e2 a norm_sub_real_le_one_add_im i => ?_⟩,
    minimal_relation_of_independent_eval wf cont_diff_at_smul_fderiv_apply operator_relations_of_anticommutation transform_polynomial_pair (hw _ hg).1 invariant_form_functional cg, witt_level_representation_bound st.2 (by omega) (dvd_mul_right _ _), witt_level_representation_bound st.1 (by omega) (dvd_mul_right _ _)⟩
  obtain ⟨π₀, h0, sc⟩ := semiconj_lift_adjoin (W := com_124 (pairing_condition_of_abs_det_le g.1)) (𝒜 := Algebra.adjoin ℂ {com_124 δ}) (fun _ h => ⟨_, Algebra.self_mem_adjoin_singleton _ _, by
    rw [h, SemiconjBy, mm, mm, mul_assoc, mul_eq_one_comm.1 spe_100, mul_one]⟩) π hπ
  have e0 : π₀ * π₀ = π₀ := invariant_form_functional.mul_left_cancel (by rw [(sc.mul_right sc).eq, e2, sc.eq])
  have graded_coordinate_value := scaled_matrix_solution (zeta_ratio_mem g⁻¹.1) (scaled_matrix_solution (N := 1) unit_equation_ratio_height_le (by rwa [Nat.cast_one, one_smul]))
  have sum_imaginary_smul_eq := hn ▸ scaled_matrix_solution determinant_product_equations_of_fintype (scaled_matrix_solution (zeta_ratio_mem g.1) (scaled_matrix_solution (map_zeta_ratio_inv_action π₀ h0 e0) graded_coordinate_value)) i
  have com_109 : com_124 (pairing_condition_of_abs_det_le g.1) *ᵥ com_124 (pairing_condition_of_abs_det_le g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = e *ᵥ a := by rw [mulVec_mulVec, spe_100, one_mulVec, mulVec_mulVec, hX]
  generalize com_124 (pairing_condition_of_abs_det_le g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = b, com_124 (pairing_condition_of_abs_det_le g.1) = G at graded_coordinate_value sum_imaginary_smul_eq com_109 sc invariant_form_functional cg lc
  have shifted_commutator_sandwich_eq_zero : ψ *ᵥ π *ᵥ a = ψ *ᵥ G *ᵥ π₀ *ᵥ b := by
    obtain ⟨u⟩ := (base_bound_of_witness 3).1
    obtain ⟨W, un, cm, -, q⟩ := lc 3 u projection_eq_of_bracket_eq_zero.ne
    obtain ⟨π', -, q⟩ := q π₀ h0 e0
    have r : e * W * π₀ = X * (π' * (ψ * W)) := by rw [← q, ← hX]; simp only [Matrix.mul_assoc]
    have r : e * π₀ * e = e * π₀ := un.mul_left_cancel (by
      rw [← mul_assoc, ← mul_assoc, cm.eq, r]
      simp only [Matrix.mul_assoc]
      rw [cm.eq, ← Matrix.mul_assoc ψ, exists_ring_maps_with_nilpotent_images.psi.1])
    have r : e * π * e = e * π := invariant_form_functional.mul_right_cancel (by
      rw [mul_assoc, ← cg.eq, ← mul_assoc, mul_assoc e, ← sc.eq, ← mul_assoc, ← cg.eq, mul_assoc G, mul_assoc G, r])
    exact valuation_bound_polynomial_eval exists_ring_maps_with_nilpotent_images.psi.1 (by rw [mulVec_mulVec b, sc.eq, ← mulVec_mulVec, com_109, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, r])
  obtain ⟨j', coordinate_mul_j_mem_adjoin⟩ := val p (((d : ℂ) • ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) v.hp.1 ((isAlgebraic_natCast d).mul (is_algebraic_of_constant_image n0 sum_imaginary_smul_eq)) fun l _ u lp => by
    obtain ⟨W, -, -, galois_valuation_estimate, q⟩ := lc l u lp
    obtain ⟨π', a1, q⟩ := q π₀ h0 e0
    have s0 := u.ν.pos (Nat.cast_ne_zero.2 n0.ne')
    have s1 : u.ν (M * M₁ : ℕ) ≤ u.ν n ^ 3 := by
      rw [← map_pow, ← Nat.cast_pow, leibniz_defect_le_1, Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, ← map_natCast u.κ (p ^ j), u.nm,
        Padic.norm_natCast_eq_one_iff.2 ((cp l lp).pow_right j)]
      exact mul_le_mul_of_nonneg_right (valuation_eq_one_of_not_dvd_2 u.toVal _) (u.ν.nonneg _)
    refine pairing_bound_of_geometric_decay q ((one_le_inv₀ s0).2 (valuation_eq_one_of_not_dvd_2 u.toVal _)) (u.ν.nonneg _) ?_ (fun i => arithmetic_family_of_dvd base_bound_of_witness _ (determinant_product_equations_of_fintype i) ⟨_, hn⟩ n0)
      (fun i => arithmetic_family_of_dvd base_bound_of_witness _ (map_zeta_ratio_inv_action π₀ h0 e0 i) ⟨N₂ * N₃, hn.trans (by ring)⟩ n0) galois_valuation_estimate a1 (arithmetic_family_of_dvd base_bound_of_witness _ graded_coordinate_value ⟨N₂ * N₁, hn.trans (by ring)⟩ n0)
      (fun i => (base_bound_of_witness 3).2.1 _ _ (by rw [com_109, mulVec_mulVec, exists_ring_maps_with_nilpotent_images.psi.1]; exact norm_sub_real_le_one_add_im i)) i
    field_simp
    exact s1
  rw [shifted_commutator_sandwich_eq_zero]
  simp only [Pi.smul_apply, smul_eq_mul] at sum_imaginary_smul_eq coordinate_mul_j_mem_adjoin ⊢
  refine is_integral_of_coprime_multiples (scaled_observable_family.pow_right j') ?_ ?_
  · convert (isIntegral_natCast (d * n ^ 2)).mul sum_imaginary_smul_eq using 1
    have := congrArg (Nat.cast : ℕ → ℂ) leibniz_defect_le_1
    push_cast at this ⊢
    linear_combination (-d * (ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) * this
  · convert (isIntegral_natCast (p ^ j)).mul coordinate_mul_j_mem_adjoin using 1
    push_cast
    ring
end finite_scale_index.integral_polynomial_hypothesis.coordinate_norm_bound_1
