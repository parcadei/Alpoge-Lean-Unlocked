import P.ExistsFractionOfAdjoinEq_M20963

set_option autoImplicit false
open PolynomialMethods.FiniteCoordinates (bounded_range_condition is_compatible_lie_extension add_le_pow_add_succ mul_le_pow_add_of_le_pow_3 pow_le_pow_mul_of_le_pow coordinate_field_condition_var centralizer_commute_image)
variable {R₀ : ℕ} (B₀ : PolynomialMethods.ContainsSpecialLinear_1 R₀)
include B₀

section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.Ab
open Matrix finite_scale_index.L finite_scale_index.ClosedProjectiveEmbedding finite_scale_index.IntegralExtensions.M
open SiegelGeometry (upper_half_plane_relation exists_derivation_over_algebraic_extension power_series_order_ideal)
open E (Equ_100)
variable {g : ℕ} {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {y : complex_coordinate_condition D.n ℝ} {U V : RootCorootAxioms D.n} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {τ : SiegelGeometry.WittCoordinateLift g} {k k' : Equ_100}
  {O : ValuationSubring ℂ}
theorem prime_reduction_of_trace_nondegeneracy (l1 : SiegelGeometry.coefficientNorm_1) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (base : SiegelGeometry.absolute_value_hypothesis) (a1 : SiegelGeometry.unlikely_intersection_height_bound_2) (pulled_back_operator_condition : SiegelGeometry.finite_place_chordal_distance_properties.integral_extension_condition_3) (c2 : MatrixSubmoduleGeometry.automorphic_period_and_dual_lattice_laws) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy)
    (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (t1 : polynomial_family_property_1) {S : DerivationEmbeddingInvariance} (pl : valuation_conditions_comap_iff) (local_condition_of_not_dvd : fib_100.polynomial_analyticity_condition_1) (ge : product_locus_dimension_bound_1 S) {D : IsHypersurfacePresentation} {U₀ : RootCorootAxioms D.n} {c₀ nat_matrix_to_real block_matrix_complexity_bound eq_zero_of_forall_lie_eq_zero cF R₁ : ℕ}
    (exists_injective_matrix_extension : PolynomialMethods.FiniteCoordinates.analytic_matrix_condition_at D c₀) (re : PolynomialMethods.FiniteCoordinates.absolute_value_extension_8 D nat_matrix_to_real) (eval_sum_smul_basis : PolynomialMethods.FiniteCoordinates.arithmetic_valuation_witness_predicate S D block_matrix_complexity_bound) (tor : PolynomialMethods.FiniteCoordinates.valued_field_embedding_2 S D U₀ eq_zero_of_forall_lie_eq_zero) (fl : PolynomialMethods.FiniteCoordinates.intermediate_field_norm S D U₀ cF)
    (measure_estimate_of_continuous_graph : ∀ g ≤ nat_matrix_to_real, is_compatible_lie_extension R₁ (PolynomialMethods.FiniteCoordinates.subfield_absolute_value S D g)) (sp : ∀ g ≤ R₁, is_compatible_lie_extension R₀ (PolynomialMethods.FiniteCoordinates.restricted_absolute_value g)) (lc : ∀ g ≤ R₁, is_compatible_lie_extension R₀ (PolynomialMethods.FiniteCoordinates.absolute_value_threshold D g c₀))
    (r₀ : R₁ ≤ R₀) (_ : block_matrix_complexity_bound ≤ R₀) (_ : eq_zero_of_forall_lie_eq_zero ≤ R₀) (_ : cF ≤ R₀) (_ : (scaled_mul_mem_filtration D.L ℤ).det.natAbs ≤ R₀) : bounded_range_condition 30 R₀ (PolynomialMethods.FiniteCoordinates.valued_field_embedding_1 S D U₀) := by
  classical
  choose! isa_101 A₀ measure_estimate_of_continuous_graph using measure_estimate_of_continuous_graph
  choose! cS S₀ sp using sp
  choose! extension_set_of_finset L₀ lc using lc
  obtain ⟨E, E₀, hE⟩ : ∃ E ≤ PolynomialMethods.A 20 R₀, ∀ p ≤ nat_matrix_to_real, ∀ q ≤ isa_101 p, ((extension_set_of_finset q).factorial + (eq_zero_of_forall_lie_eq_zero + eq_zero_of_forall_lie_eq_zero + (1 + isa_101 p +
      (cF + 2) * isa_101 p + (q + q + 1) + 2) * cS q + (isa_101 p).factorial + ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + block_matrix_complexity_bound))) * extension_set_of_finset q ≤ E :=
    ⟨_, le_rfl, fun p p₀ q q₀ => by
      have := (A₀ p p₀).trans r₀
      have := q₀.trans this
      have := S₀ q (q₀.trans (A₀ p p₀))
      have := L₀ q (q₀.trans (A₀ p p₀))
      exact (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide))⟩
  refine ⟨E * 2 + (4 ^ E + 1) ^ (4 ^ E + 1), (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide)), fun y hy k η i h U V d => ?_⟩
  have ex := (count_le_succ_height_mul_pi D U y d.2.1.1).1
  have exi_145 := Nat.find_spec ex
  have exi_136 := fun M => Nat.find_min' ex (m := M)
  generalize Nat.find ex = N at exi_145 exi_136
  have log_product_ratio_le_matrix_bound : (2 : ℝ) ≤ Module.finrank ℚ k + η + 2 := le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) h.1)
  refine ⟨N, exi_145, has_normalized_inverse_data.fin log_product_ratio_le_matrix_bound exi_145.1 ?_⟩
  obtain ⟨g₀, symmetric_shear_conjugation, ρ₀, τ₀, i₀, -, u₀, -⟩ := re y U V d
  obtain ⟨r, r1, r2⟩ := fl y hy k η i h U V g₀ ρ₀ τ₀ d u₀.re
  obtain ⟨g, g1, ρ, τ, i', k', u, le, f, dg, hm, measure_estimate_of_continuous_graph⟩ := measure_estimate_of_continuous_graph g₀ symmetric_shear_conjugation y k U N ρ₀ τ₀ i₀ r i u₀ r1 exi_145
  obtain ⟨N', n1, power_growth_estimate_of_le_pow⟩ := eval_sum_smul_basis y k η V i h d.1
  obtain ⟨p, t, _, p1, -, t0, t2, -, matrix_submodule_bound_combined⟩ := tor y hy k η i h 0
  obtain ⟨p', t', _, p2, pp, h_loc_14697, h_loc_18714, -, h_loc_17035⟩ := tor y hy k η i h p
  have := Fact.mk p1
  replace measure_estimate_of_continuous_graph : ∀ σ ∈ BoundedAnalyticChart k', ∃ u v, (S.C D).GaloisLevelCompatibility σ y y u ∧ SiegelGeometry.GaloisLevelCompatibility σ τ τ v ∧ SiegelGeometry.congruent_at_prime 3 (v 3) 1 ∧ FiltrationPairAgreement U ρ u v := fun σ m => by
    obtain ⟨_, u, q, -⟩ := exists_compatible_level_endomorphism (p := p) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z q => m z (le q)
    exact ⟨u, (measure_estimate_of_continuous_graph σ u m q).imp fun _ h => ⟨q, h⟩⟩
  have exists_invariant_of_bounded_degree : ∀ k₂, k' ≤ k₂ → FiniteDimensional ℚ k₂ → Over k₂ τ := fun k₂ l f => ⟨f, fun σ m =>
    (measure_estimate_of_continuous_graph σ fun z q => m z (l q)).elim fun _ h => h.imp fun _ h => h.2.1⟩
  obtain ⟨-, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_injective_matrix_extension y i.1
  have lm : V ⊔ U ≤ D.subobject_of_weighted_submodule y := d.2.2.1.trans_le (le_sup_right.trans s1.ge)
  have key : ∀ l : N.primeFactors, ∃ (H : Subgroup (BoundedAnalyticChart k')) (k₁ : Equ_100), H.index ≠ 0 ∧ H.index ≤ g + g + 1 ∧ CutOutInWeight_1 H k₁ ∧
      ∃ (_ : Fact l.1.Prime) (P : PadicComplexValuation l), ∀ k₂ b, k' ≤ k₂ → CutOutInWeight_1 H k₂ → b ≤ (Module.finrank ℚ k' * (g + g + 1) ^ N.primeFactors.card + 2) ^ cS g →
        GermExpressionBound U ρ τ k₂ b → EquivariantThetaMap D.L P.O (((extension_set_of_finset g).factorial * (t * t' * b * (isa_101 g₀).factorial * ((scaled_mul_mem_filtration D.L ℤ).det.natAbs * N') : ℕ)) ^ extension_set_of_finset g)
          (exists_uniform_bound_of_small_sq_integral U) := fun l => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors l.2)
    obtain ⟨P⟩ := (pl l).1
    obtain ⟨evr_100, -, blm_100, -⟩ := ge D y k l P i U V d
    obtain ⟨t₁, e, d1, tr⟩ : ∃ t₁ : ℕ, ∃ e, t₁ ∣ t * t' ∧ Gal_100 D.L P.O t₁ (exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y)) (is_semisimple_ad_of_commuting (S.C D) k y P) e := by
      by_cases c : l.1 = p
      exacts [(h_loc_17035 l P (c.trans_ne pp.symm)).elim fun e h => ⟨t', e, dvd_mul_left _ _, h.1⟩,
        (matrix_submodule_bound_combined l P c).elim fun e h => ⟨t, e, dvd_mul_right _ _, h.1⟩]
    obtain ⟨H, k₁, h1, h2, h3, h4⟩ := exists_column_choice_for_det_product l1 exists_square_decomposition_of_quartic local_condition_of_not_dvd t1 P i le d u.re (Nat.factorial_ne_zero _) hm measure_estimate_of_continuous_graph
      (fun N => exists_finite_equivariant_algebra l1 exists_square_decomposition_of_quartic base a1 pulled_back_operator_condition c2 f1 (exists_invariant_of_bounded_degree _ le_rfl f)) (lc g (g1.trans (A₀ _ symmetric_shear_conjugation)) P.O) ⟨⟨(mul_vec_eq_zero_of_det_ne_zero V U d).1, (mul_vec_eq_zero_of_det_ne_zero V U d).2.1, evr_100,
        inf_le_left.trans (by rw [← d.2.2.1, mem_sup_iff_sub_mem])⟩, ⟨fun a m b q => ad_vanishes_on_extended_subspaces inf_le_right a m b (by
          rwa [s1, ← d.2.2.1, mem_sup_iff_sub_mem, mem_sup_iff_sub_mem, ← sup_assoc]), ad_vanishes_on_extended_subspaces d.2.2.2.1⟩, s2, blm_100⟩ tr n1 _
    exact ⟨H, k₁, h1, h2, h3, this, P, fun k₂ b bracket_quadratic_form_le definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data => h4 k₂ b _ bracket_quadratic_form_le definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data (((d1.mul_right _).mul_right _).mul_right _)
      (((dvd_mul_left _ _).mul_right _).mul_right _) ((dvd_mul_left _ _).mul_right _) (dvd_mul_left _ _)⟩
  choose H k₁ h1 h2 h3 h4 using key
  have := fun l => (h3 l).1
  obtain ⟨k₂, le', matrix_reduction_of_auxiliary_bounds, graded_family_intertwining⟩ := exists_cut_out_extension f1 (k₁ := ⨆ l, k₁ l) (Subgroup.index_iInf_ne_zero h1) ⟨inferInstance, fun σ m =>
    Subgroup.mem_iInf.2 fun l => (h3 l).2 σ fun z q => m z (le_iSup k₁ l q)⟩
  replace graded_family_intertwining := graded_family_intertwining.trans (Nat.mul_le_mul_left _ ((Subgroup.index_iInf_le H).trans (Finset.prod_le_pow_card _ _ _ fun l _ => h2 l)))
  rw [Finset.card_univ, Fintype.card_coe] at graded_family_intertwining
  obtain ⟨b, evr_100, blm_100⟩ := sp g (g1.trans (A₀ _ symmetric_shear_conjugation)) k₂ τ _ (exists_invariant_of_bounded_degree _ le' matrix_reduction_of_auxiliary_bounds.1) (ultrafilter_bounded_restriction l1 u.re) (restrict_representation_le_weighted_submodule count_le_succ_height_mul_pi u ((lie_normalizer_reduction_1 D U y).2 d.2.1).2.1 (le_sup_right.trans lm))
  replace evr_100 := evr_100.trans (Nat.pow_le_pow_left (Nat.add_le_add_right graded_family_intertwining 2) _)
  have exi_122 := blm_100.1.1
  have d0 := (Int.natAbs_pos (a := (scaled_mul_mem_filtration D.L ℤ).det)).2 fun z => killing_det_ne_zero (R := ℚ) D.mem (by rw [exists_unimodular_congr_lower_bound_of_diag ℚ, ← RingHom.map_det, z, map_zero])
  have n0 := n1.1
  have o : (1 : ℝ) ≤ 2 ^ N.primeFactors.card := one_le_pow₀ one_le_two
  have binary_component := le_mul_of_one_le_right (zero_le_two.trans log_product_ratio_le_matrix_bound) o
  have DedekindArithmetic_10 := log_product_ratio_le_matrix_bound.trans binary_component
  have exists_approximation_of_norm_lt : has_normalized_inverse_data _ (2 ^ N.primeFactors.card) 1 := (Nat.cast_pow _ _).trans_le ((le_mul_of_one_le_left (by positivity)
    (one_le_two.trans log_product_ratio_le_matrix_bound)).trans_eq (pow_one _).symm)
  have bp : ∀ a, has_normalized_inverse_data _ (a ^ N.primeFactors.card) a := fun a => (one_mul a ▸ exists_approximation_of_norm_lt.pow a :).reindex_bounded_family (by
    rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left a.lt_two_pow_self.le _)
  have up : ∀ {x e : ℕ}, (x : ℝ) ≤ _ ^ e → has_normalized_inverse_data _ x e := fun h => h.trans (pow_le_pow_left₀ (zero_le_two.trans log_product_ratio_le_matrix_bound) binary_component _)
  refine le_trans (has_normalized_inverse_data.reindex_bounded_family (((has_normalized_inverse_data.algebraic_relation_of_cofinite_specializations DedekindArithmetic_10 _).mul (((((up (x := p * t) ((Nat.cast_mul p t).trans_le t2)).reindex_bounded_family (Nat.le_mul_of_pos_left _ p1.pos)).mul
    ((up (x := p' * t') ((Nat.cast_mul p' t').trans_le h_loc_18714)).reindex_bounded_family (Nat.le_mul_of_pos_left _ p2.pos))).mul (((((((up (e := 1) (by
      linarith [h.1, pow_one (Module.finrank ℚ k + η + 2)])).mul (bp _)).mul (((up r2).exists_rescaled_parameter_bounds DedekindArithmetic_10).pow _)).reindex_bounded_family dg).mul (bp _)).exists_rescaled_parameter_bounds DedekindArithmetic_10).pow _ |>.reindex_bounded_family evr_100)).mul
        (has_normalized_inverse_data.algebraic_relation_of_cofinite_specializations DedekindArithmetic_10 _) |>.mul ((has_normalized_inverse_data.algebraic_relation_of_cofinite_specializations DedekindArithmetic_10 _).mul (up power_growth_estimate_of_le_pow)))).pow _) (exi_136 _ (matrix_specialization_of_nonzero_coord exi_145 (by positivity) fun l m => ?_)))
    (pow_le_pow_right₀ (one_le_two.trans DedekindArithmetic_10) (hE g₀ symmetric_shear_conjugation g g1))
  obtain ⟨_, P, q⟩ := h4 ⟨l, m⟩
  exact ⟨_, P, by
    rw [Nat.cast_pow, Nat.cast_mul]
    exact q k₂ b le' ⟨matrix_reduction_of_auxiliary_bounds.1, fun σ s => Subgroup.mem_iInf.1 (matrix_reduction_of_auxiliary_bounds.2 σ s) _⟩ evr_100 blm_100⟩
end finite_scale_index.BinaryPolynomial_1.Ab
end
end
