import P.ArithmeticFunctionFamilyOfIntertwining_M40825
import P.CoordinateDerivativeOfSimpleRoot_M87072
import P.ExistsExponentialCountingParameters_M18145
import P.LinearDifferentialOperatorIdentity_M80873
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P.Bou_100
open Module NumberField
open w_arith.AbelianHeights_1 (AbelianVariety_1 AffineFunctionFieldModel)

theorem number_field_evaluation_estimate (he : CanonicalHeights_1.weighted_polynomial_atlas_transform) (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) : DifferentialWeierstrassCoordinates fun {g} _ W ε θ => ∀ (R : ℕ) (H : ℝ), GradedVanishingFiltration (is_dependent_over_set.exists_homogeneous_polynomial_over_algebra 4 ε θ) H → ∀ (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : ComplexArithmetic.K.FiniteRelationWitnesses (Fin g) R → L), NumberFieldEmbeddings_1.is_etale_polynomial_presentation i y (NumberFieldEmbeddings_1.theta_coefficient R W) → Height.logHeight y ≤ finrank ℚ L * H := by
  intro g e W c ε θ dyadic_quadratic_valuation_bound R H tendsto_diagonal_of_uniform L _ _ i y hy
  obtain ⟨κ, h_ne_zero_319, hy⟩ := hy
  obtain ⟨j, hj⟩ := NumberFieldIntegers_4.evaluation_field_hom e i
  have integral_generator_mod_prime : ∀ b : ComplexArithmetic.K.FiniteRelationWitnesses (Fin g) R, ComplexArithmetic.K.field_range_le_of_ratios_generate b = is_dependent_over_set.chain_of_injective_reindexing (is_dependent_over_set.exists_coordinate_slice_degree_lt_three b) := fun b =>
    Prod.ext (funext fun i => by simp [ComplexArithmetic.K.field_range_le_of_ratios_generate, is_dependent_over_set.chain_of_injective_reindexing, is_dependent_over_set.exists_coordinate_slice_degree_lt_three]) (funext fun i => by simp [ComplexArithmetic.K.field_range_le_of_ratios_generate, is_dependent_over_set.chain_of_injective_reindexing, is_dependent_over_set.exists_coordinate_slice_degree_lt_three])
  have eq : ∀ b, κ * i (y b) = ComplexArithmetic.K.EvenAutomorphicFunctionConditions W (ComplexArithmetic.K.field_range_le_of_ratios_generate b) := fun b => (congrFun hy b).symm
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin (ComplexArithmetic.K.FiniteRelationWitnesses (Fin g) R)
  have val : ∀ b, is_dependent_over_set.exists_homogeneous_polynomial_over_algebra 4 ε θ ((1 / 4 : ℚ) • is_dependent_over_set.exists_coordinate_slice_degree_lt_three (σ.symm (σ b))) 0 = 1 * θ (is_dependent_over_set.exists_coordinate_slice_degree_lt_three b) := fun b => by
    have p0 : is_dependent_over_set.exists_coordinate_slice_degree_lt_three (0 : ComplexArithmetic.K.FiniteRelationWitnesses (Fin g) 4) = 0 := Prod.ext (funext fun i => by simp [is_dependent_over_set.exists_coordinate_slice_degree_lt_three]) (funext fun i => by simp [is_dependent_over_set.exists_coordinate_slice_degree_lt_three])
    have e0 : ε 0 = 1 := e.injective (by rw [dyadic_quadratic_valuation_bound.ex]; simp [ComplexArithmetic.K.ex])
    have e1 : (4 : ℕ) • (1 / 4 : ℚ) • is_dependent_over_set.exists_coordinate_slice_degree_lt_three b = is_dependent_over_set.exists_coordinate_slice_degree_lt_three b := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num
    have e2 : is_dependent_over_set.auxiliary_polynomial_substitution_1 0 (is_dependent_over_set.exists_coordinate_slice_degree_lt_three b) = 0 := by simp [is_dependent_over_set.auxiliary_polynomial_substitution_1]
    rw [σ.symm_apply_apply, is_dependent_over_set.exists_homogeneous_polynomial_over_algebra, p0, e1, add_zero, e2, e0]
  have hz : CanonicalHeights_1.ht (fun b : ComplexArithmetic.K.FiniteRelationWitnesses (Fin g) R => θ (is_dependent_over_set.exists_coordinate_slice_degree_lt_three b)) ≤ H :=
    ((hk (Fin n × ComplexArithmetic.K.FiniteRelationWitnesses (Fin g) 4) _ (fun p => is_dependent_over_set.exists_homogeneous_polynomial_over_algebra 4 ε θ ((1 / 4 : ℚ) • is_dependent_over_set.exists_coordinate_slice_degree_lt_three (σ.symm p.1)) p.2) fun b => θ (is_dependent_over_set.exists_coordinate_slice_degree_lt_three b)).2.2.2.2.2.1
      fun b => .inr ⟨(σ b, 0), 1, isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, one_pow 1⟩,
        (one_mul _).symm.trans ((val b).symm.trans (one_mul _).symm)⟩).trans (tendsto_diagonal_of_uniform n fun k => (1 / 4 : ℚ) • is_dependent_over_set.exists_coordinate_slice_degree_lt_three (σ.symm k))
  have hy' : CanonicalHeights_1.ht (j ∘ y) ≤ H := by
    rcases NumberFieldIntegers_4.exists_bounded_integral_realization e (y := j ∘ y) (z := fun b => θ (is_dependent_over_set.exists_coordinate_slice_degree_lt_three b)) (c := c) h_ne_zero_319
      (fun b => by rw [Function.comp_apply, hj, eq, integral_generator_mod_prime, dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing]; try ring) with q | q
    · exact ((hk _ _ (fun b : ComplexArithmetic.K.FiniteRelationWitnesses (Fin g) R => θ (is_dependent_over_set.exists_coordinate_slice_degree_lt_three b)) (j ∘ y)).2.2.2.2.2.1 fun b => .inl (congrFun q b)).trans hz
    · exact ((hk _ _ (j ∘ y) (j ∘ y)).2.1 _ q).trans_le hz
  rw [he _ L j y] at hy'
  exact (div_le_iff₀' (Nat.cast_pos.2 finrank_pos)).1 hy'

theorem mono {K : Ground_1} [NumberField K] {A : AbelianVariety_1 K} {ω : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim} {H H' : ℝ} (l : H ≤ H')
    (h : w_arith.AbelianHeights_1.RelativeForm_1.lang_silverman_height_bound_1 K A ω H) : w_arith.AbelianHeights_1.RelativeForm_1.lang_silverman_height_bound_1 K A ω H' :=
  ⟨h.1.imp fun _ q => ⟨q.1, q.2.1, q.2.2.trans l⟩, fun 𝒩 n => (h.2 𝒩 n).imp fun _ q => ⟨q.1, q.2.1, q.2.2.trans l⟩⟩

end CanonicalHeights_1.P.Bou_100

open Module NumberField CanonicalHeights_1.P.Bou_100 in
theorem CanonicalHeights_1.P.rel (canonical_height_of_dual_embedding : CanonicalHeights_1.fixes_field_of_fixes_torsion_and_roots) (canonical_height_integral_bound : CanonicalHeights_1.canonical_height_local_condition) (integrality_of_measure_bound : CanonicalHeights_1.intertwining_dedekind_field_condition) (local_orbit_comparison : CanonicalHeights_1.matrix_growth_condition_1) (canonical_height_of_integral_form : CanonicalHeights_1.graded_vanishing_filtration_height_bound) (reduction_of_canonical_height_hypotheses : CanonicalHeights_1.dedekind_field_hypothesis_7) (height_estimate_of_dual_data : CanonicalHeights_1.dedekind_field_criterion) (can : CanonicalHeights_1.small_integral_dedekind_field_condition)
    (reg : CanonicalHeights_1.independent_multiples_small_span_bound) (canonical_height_property : CanonicalHeights_1.dedekind_field_estimate_4) (canonical_height_bound : CanonicalHeights_1.uniform_height_difference_bound) (canonical_heights_of_absolute_bound : CanonicalHeights_1.ackermann_growth_inequalities) (he : CanonicalHeights_1.weighted_polynomial_atlas_transform) (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) (homogeneous_system_of_integral_extension : CanonicalHeights_1.etale_solution_specialization_lift) (exists_generators_and_derivations : CanonicalHeights_1.exists_compatible_level_operators)
    (fd : NumberFieldEmbeddings_1.RelativeForm_1.arithmetic_geometry_condition_5) : CanonicalHeights_1.siegel_family_number_field_valuation_condition := by
  intro h_arg_7846 field_tower_derivation_property_of_uniformity K _ A m c symmetric_shear_conjugation
  obtain ⟨s, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := canonical_height_of_dual_embedding K A m c
  have := s.fd.1
  have : NumberField s.k := ⟨⟩
  have d0 : 0 < finrank ℚ K := finrank_pos
  have gp := Nat.pos_of_ne_zero symmetric_shear_conjugation
  have M0 : 0 < arithmetic_function_family_of_intertwining (8 * A.dim) := Nat.mul_pos four_pos (Nat.factorial_pos _)
  obtain ⟨⟨f, free⟩, dep⟩ := @fd s.e.toAlgebra _ _ s.k _ z determinant_product_equations_of_fintype M0.ne' dvd_rfl
  obtain ⟨n, n0, ln, law, exists_polynomial_relations_of_integral⟩ := @integrality_of_measure_bound s.e.toAlgebra _ _ s.k _ z determinant_product_equations_of_fintype M0.ne' dvd_rfl f free
  have rep := z.torsion_subgroup_reduction
  rw [map_zeta_ratio_inv_action] at free dep law exists_polynomial_relations_of_integral rep
  obtain ⟨commuting_span_involution_bound⟩ := local_orbit_comparison K A m c s f n n0 free dep law exists_polynomial_relations_of_integral
  obtain ⟨-, T, _, x, τ, ρ, pt⟩ := homogeneous_system_of_integral_extension _ s.e s.W s.κ s.ε s.θ s.dyadic_quadratic_valuation_bound
  obtain ⟨Z, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2, h_loc_9460, h_loc_14151, h_loc_15686, h_le_2392, h_loc_4826⟩ := linear_differential_operator_identity canonical_height_bound.1 canonical_height_bound.2.1 canonical_height_bound.2.2.1 canonical_height_bound.2.2.2.2.1 gp d0 s.fd.2
    (exists_generators_and_derivations K A m c s T x τ ρ pt symmetric_shear_conjugation).le.1 (CoprimeTripleSequence.ack_lower_bounds A.dim) ((canonical_heights_of_absolute_bound A.dim).1 gp).2.1 ((canonical_heights_of_absolute_bound A.dim).2 _ d0)
  have last : ∀ t : ℝ, projective_polynomial_condition {P | c.iff_exists_bounded_block_data P ≤ t} → Poly.Over A (((2 * finrank ℚ K) ^ ack 32 A.dim : ℕ) * t) := fun t G => by
    obtain ⟨a1, J⟩ := canonical_height_of_integral_form K A m c s symmetric_shear_conjugation t G
    rw [show (2 * finrank ℚ K : ℝ) ^ ack 11 A.dim = ((2 * finrank ℚ K) ^ ack 11 A.dim : ℕ) by push_cast; rfl] at a1 J
    have t0 : 0 ≤ t := le_of_not_gt fun h =>
      absurd (a1.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.le)) (not_le.2 one_pos)
    obtain ⟨S, g1, g2⟩ := reduction_of_canonical_height_hypotheses K A m c s symmetric_shear_conjugation t _ t0 G J
    have valuation_eq_uniformizer_pow_2 : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 K), 0 < Ideal.absNorm w.asIdeal := fun w =>
      Nat.pos_of_ne_zero fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    have bounded_polynomial_projection := canonical_height_integral_bound K s.k (arithmetic_function_family_of_intertwining (8 * A.dim) * ∏ w ∈ S, Ideal.absNorm w.asIdeal) s.le (Nat.mul_pos M0 (Finset.prod_pos fun w _ => valuation_eq_uniformizer_pow_2 w))
      fun w γ hw hγ ⟨p, hp, e, h1, h2⟩ => by
        obtain ⟨v, v1, v2, v3⟩ := CoprimeTripleSequence.height_data_reindex e
        have h_loc_15792 : w ∉ S := fun q => hw (w.asIdeal.mem_of_dvd (Nat.cast_dvd_cast
          ((Finset.dvd_prod_of_mem (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => Ideal.absNorm w.asIdeal) q).mul_left _))
          (Ideal.absNorm_mem _))
        have nd : ∀ n : ℕ, (n : 𝓞 K) ∉ w.asIdeal → ¬ p ∣ n := fun n a d => a ((h1 _).2 (by simpa using (v3 n).1 d))
        have exi_145 : ∀ n : ℕ, ¬ p ∣ n → (n : 𝓞 K) ∉ w.asIdeal := fun n a q => by
          have bracket_quadratic_form_le : ‖e n‖ < 1 := by simpa using (h1 _).1 q
          rw [← v2, (v3 n).2 a] at bracket_quadratic_form_le
          exact lt_irrefl _ bracket_quadratic_form_le
        exact unit_equation_ratio_height_le (exists_independent_descent le_rfl (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) hγ)) p hp.out (fun q => nd _ hw (q.mul_right _))
          (fun n P a b => g1 w h_loc_15792 γ hγ ⟨p, hp, e, h1, h2⟩ n P (exi_145 n a) b) fun n ζ a b =>
            roots_of_unity_eq_of_dist_lt_one v v1 ((v3 n).2 a) (η := γ ζ) b (by rw [← map_pow, b, map_one]) fun q => by
              rw [v2] at q ⊢
              exact h2 ζ q
    refine ⟨a1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.mul_pos two_pos d0)
      (ack_mono_left A.dim (by norm_num : 11 ≤ 32)))) t0), fun ω r => mono ?_
        (@h_arg_7846 s.e.toAlgebra K s.k _ _ A _ _ _ _ _ _ n commuting_span_involution_bound symmetric_shear_conjugation ω _ r (height_estimate_of_dual_data K A m c s symmetric_shear_conjugation _ J ω r))⟩
    exact fin mixed_anticommutator_eq_scaled_delta y2 h_le_4472 distinguished_value_2 h_loc_9460 h_loc_14151 h_loc_15686 h_le_2392 h_loc_4826 t0 a1 g2 (valuation_bound_of_eval S (fun w => Ideal.absNorm w.asIdeal) valuation_eq_uniformizer_pow_2 M0) bounded_polynomial_projection
      (number_field_evaluation_estimate he hk _ s.e s.W s.κ s.ε s.θ s.dyadic_quadratic_valuation_bound _ _ J s.k z.i z.y rep) ln
  refine ⟨fun P G => last _ (canonical_height_property K A _ _ 1 one_ne_zero (fun P' h => ?_) G), last, fun r P l G => ?_⟩
  · rw [one_smul, Set.mem_singleton_iff.1 h]
    exact AddSubgroup.subset_closure (le_refl (c.iff_exists_bounded_block_data P))
  · obtain ⟨-, t, N, is_compatible_lie_extension, b, h⟩ := reg _ c.iff_exists_bounded_block_data _ r P (can K A m c s).1.2 (Nat.pow_pos (Nat.mul_pos two_pos d0)) (field_tower_derivation_property_of_uniformity K A m c).1 l
    obtain ⟨def_101, ist_100⟩ := last t (canonical_height_property K A _ _ N is_compatible_lie_extension (by
      rintro _ ⟨i, rfl⟩
      exact h i) G)
    exact ⟨def_101.trans b, fun ω q => mono b (ist_100 ω q)⟩
