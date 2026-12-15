import P.RationalSymplecticTransport_M52160
import P.PowMulMemOfSpanMulLe_M63123
import P.ArithmeticCompatibility_M13139
import P.MatrixMeasureMulLe_M94434

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.J
open finite_scale_index ArithmeticMatrix.L PeriodDomainRepresentation SiegelGeometry.F
open is_admissible_matrix (bounded_doubled_coordinates laurent_series_compatible)
open is_admissible_matrix.N (closed_subset)
open PolynomialMethods (HeightGrowthBounds ContainsSpecialLinear_1)
open PolynomialMethods.K (product_coordinate_model_of_automorphic_norm o097893)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {R R' : ℕ}
theorem is_dependent_over_set_mono {K : Type} [CommRing K] {z : K} (h : PolynomialMethods.is_dependent_over_set R z) (l : R ≤ R') : PolynomialMethods.is_dependent_over_set R' z :=
  h.imp fun _ p => ⟨p.1, p.2.1.trans l, fun i => (p.2.2.1 i).trans (Int.ofNat_le.2 l), p.2.2.2⟩
theorem height_growth_bounds_mono {D : IsHypersurfacePresentation} (h : HeightGrowthBounds D R) (l : R ≤ R') : HeightGrowthBounds D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j => is_dependent_over_set_mono (h.2.2 j) l⟩
theorem polynomial_expression_bound_of_height_growth {D : IsHypersurfacePresentation} (h : HeightGrowthBounds D R) : PolynomialMethods.NumberFieldPolynomials_5.PolynomialExpressionBound D R :=
  ⟨h.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h.2.1.2 i j k))⟩
theorem valuative_approximation_mono_1 {g : ℕ} {B : PeriodDomainRepresentation g} (h : ArithmeticAlgebra.valuative_approximation B R) (l : R ≤ R') : ArithmeticAlgebra.valuative_approximation B R' :=
  ⟨height_growth_bounds_mono h.1 l, height_growth_bounds_mono h.2.1 l, height_growth_bounds_mono h.2.2.1 l, fun i j k => is_dependent_over_set_mono (h.2.2.2 i j k) l⟩
theorem representation_bound_mono {g M : ℕ} {ι : FiniteRelationWitnesses g M} (h : ArithmeticAlgebra.rep_top_eq_smul ι R) (l : R ≤ R') : ArithmeticAlgebra.rep_top_eq_smul ι R' :=
  ⟨⟨⟨h.1.1.1.trans l, h.1.1.2.trans l⟩, h.1.2.1.trans l, fun i => (h.1.2.2.1 i).trans l, h.1.2.2.2.trans (Submodule.span_mono
    fun _ ⟨u, b, v, w⟩ => ⟨u, b, fun i j => (v i j).trans (Int.ofNat_le.2 l), w⟩)⟩, valuative_approximation_mono_1 h.2 l⟩
theorem reduction_compatible_mono {D : IsHypersurfacePresentation} {y} (h : PolynomialMethods.ReductionCompatible D R y) (p : 0 < R) (l : R ≤ R') : PolynomialMethods.ReductionCompatible D R' y := h.imp fun _ u =>
  ⟨fun i j => ⟨(u.1 i j).1.trans (Int.ofNat_le.2 l), (u.1 i j).2.trans (Int.ofNat_le.2 l)⟩,
    PolynomialMethods.AnalyticCoordinates.compatible_valuation_antitone u.2 (one_div_le_one_div_of_le (Nat.cast_pos.2 p) (Nat.cast_le.2 l))⟩

theorem fiber_height_bound_of_embedding_weights (a : EmbeddingWeightHypotheses) (x₀ : LieHeightHypotheses) (y₀ : FiberAnalyticHypotheses) (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (exists_square_decomposition_of_quartic : analytic_hypothesis_2) (exi_119 : relation_witness_polynomial_condition) (two : filtration_integrability_condition_1) (h_loc_2298 : analytic_on_complex_ball.analytic_matrix_hypothesis) (weighted_product_pos_and_bound : SiegelGeometry.N.reduced_period_matrix_criterion)
    {infinite_place_bounds_1 : ℕ} (hκ : infinite_place_bounds_1 ≤ 7) (g_of_lefschetz_and_symmetric_operators : is_admissible_matrix.arithmetic_level_condition infinite_place_bounds_1) (local_congruence_of_intertwining : AlgebraicPolynomials.arithmetic_degree_compatibility infinite_place_bounds_1) (period_lattice_transform : AlgebraicPolynomials.arithmetic_height_compatibility infinite_place_bounds_1) (al : AlgebraicPolynomials.arithmetic_polynomial_degree_condition_2 infinite_place_bounds_1) (ju : AlgebraicPolynomials.arithmetic_degree_bound_at_level infinite_place_bounds_1) : ArithmeticAlgebra.polynomial_reduction_principle_1 := by
  rintro Φ 𝒮 base_bound_of_witness ⟨pd, exists_ring_maps_with_nilpotent_images, cn, modular_divisibility_of_parabolic_product⟩ g M lv ⟨r, 𝔲, D, B⟩ φ R exists_common_period_mod_ideal
  have transcendence_basis_specialization_step : differentiable_function_integral_estimate.Ari_100 infinite_place_bounds_1 g M := lv.mono hκ le_rfl
  have height_succ_le_pow_two : differentiable_function_integral_estimate.Ari_100 6 g M := lv.mono (by norm_num) le_rfl
  have M0 := lv.1
  have h3 : 3 ∣ M := (Nat.dvd_factorial three_pos (le_trans (by omega) (PolynomialMatrix_4.le_expansion 7 (g + 65536)))).trans lv.2
  obtain ⟨c₀, 𝒯, hg⟩ := g_of_lefschetz_and_symmetric_operators g M transcendence_basis_specialization_step
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hg.field_tower_polynomial_criterion.2.1
  have uniform_bound_self_adjoint_integral_matrix : ArithmeticAlgebra.valuative_approximation B R := exists_common_period_mod_ideal.2
  have conjugate_orbit_condition : M ≤ R := (PolynomialMatrix_4.le_expansion 95 M).trans exists_common_period_mod_ideal.1.1.1
  have transfer_invariant_valuation_predicate : g + r ≤ R := exists_common_period_mod_ideal.1.1.2
  obtain ⟨𝔰, s0, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ : ∃ 𝔰 : PolynomialMethods.K.Sc, R = 𝔰.arithmetic_function_family_of_intertwining 0 ∧ (∀ j, Φ (𝔰.arithmetic_function_family_of_intertwining j) = 𝔰.arithmetic_function_family_of_intertwining (j + 1)) ∧ (∀ j, PolynomialMethods.A 30 (𝔰.arithmetic_function_family_of_intertwining j) ≤ 𝔰.arithmetic_function_family_of_intertwining (4 + j)) ∧
      𝔰.arithmetic_function_family_of_intertwining 99 = PolynomialMethods.mem_succ_of_bounded_iteration Φ R := ⟨product_coordinate_model_of_automorphic_norm base_bound_of_witness.transfer_invariant_valuation_predicate.toGradedFractionGenerators uniform_bound_self_adjoint_integral_matrix.1.1, rfl, fun j => ((product_coordinate_model_of_automorphic_norm base_bound_of_witness.transfer_invariant_valuation_predicate.toGradedFractionGenerators uniform_bound_self_adjoint_integral_matrix.1.1).resolution_step_of_smooth j).symm, fun j =>
    (PolynomialMethods.K.generated_subring_le base_bound_of_witness.transfer_invariant_valuation_predicate.toGradedFractionGenerators (n := 4) (by norm_num) _).trans_eq (Function.iterate_add_apply Φ 4 j R).symm, rfl⟩
  have i : ∀ {c}, c ≤ R → PolynomialMethods.K.ScaleDominates 𝔰 c 0 := fun h => ⟨h.trans_eq s0⟩
  have up : ∀ j, R ≤ 𝔰.arithmetic_function_family_of_intertwining j := fun j => s0.trans_le (𝔰.up j.zero_le)
  obtain ⟨ist_101, ite_101, ite_102, fou_104, iterate_five_apply⟩ := And.intro (i le_rfl) (And.intro (i conjugate_orbit_condition) (And.intro (i (le_self_add.trans transfer_invariant_valuation_predicate))
    (And.intro (i (le_add_self.trans transfer_invariant_valuation_predicate)) (i uniform_bound_self_adjoint_integral_matrix.1.2.1.1))))
  obtain ⟨k₀, -, bs⟩ := (base_bound_of_witness.nm.nm B.D M R uniform_bound_self_adjoint_integral_matrix.1 ⟨M0, h3, conjugate_orbit_condition⟩).bs
  have hb := ((𝒮.C B.D).base M M0 h3).1
  obtain ⟨r1, -, r2⟩ := base_bound_of_witness.red B.D _ (height_growth_bounds_mono uniform_bound_self_adjoint_integral_matrix.1 (up 0))
  replace r2 := (r2 M M0 (conjugate_orbit_condition.trans (up 0))).2
  rw [s1] at r1 r2
  have red : ∀ z ∈ B.X r, ∃ γ, laurent_series_compatible γ ∧ ∃ δ ∈ B.D.norm_kronecker_eq_mul 3, complex_evaluation_subring (𝔰.arithmetic_function_family_of_intertwining 20) (aeval_preserves_congruence γ δ z) := fun z h =>
    let ⟨γ, u, v⟩ := is_admissible_matrix.period_coordinate_list.hypersurface_polynomial_bound a.G.f.matrix_nondegenerate a.l.scalar_field_condition a.l.group_field_condition a.l.continuous_group_condition weighted_product_pos_and_bound h.1
    let ⟨δ, d, w⟩ := r1 _ h.2
    ⟨γ, u, δ, d, v, reduction_compatible_mono w (M0.trans_le (conjugate_orbit_condition.trans (up _))) 𝔰.up⟩
  obtain ⟨Γ, h_ne_zero_969, hΓ⟩ := (is_admissible_matrix.MultivariatePolynomialRelations.exists_block_matrix_of_scale_conditions a.G a.l a.b).exists_bounded_laurent_representatives (g := g) (r := r) M0 h2
  obtain ⟨T, eq_zero_of_forall_lie_eq_zero, hT⟩ := PolynomialMethods.AnalyticCoordinates.exists_bounded_orbit_finset B.D.n (𝔰.arithmetic_function_family_of_intertwining (0 + 1))
  obtain ⟨x₁, _, ex⟩ : ∃ x, PolynomialMethods.K.ScaleDominates 𝔰 x 2 ∧ Fintype.card (SiegelGeometry.FiniteRelationWitnesses g M) = x := ⟨M ^ (g + g), ⟨o097893 𝔰 _ _⟩, by simp⟩
  obtain ⟨x₂, _, specialize_coefficients⟩ : ∃ x, PolynomialMethods.K.ScaleDominates 𝔰 x 2 ∧ Fintype.card (is_admissible_matrix.analytic_index_space r) = x := ⟨_, ⟨le_trans (by
    rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (o097893 𝔰 (r * r + 1) _)⟩, rfl⟩
  replace h_ne_zero_969 : Γ.card ≤ x₁.factorial * (4 * M) ^ (x₂ * x₁) := by rw [← ex, ← specialize_coefficients, ← Fintype.card_prod]; exact h_ne_zero_969
  have iterate_six_apply : PolynomialMethods.K.ScaleDominates 𝔰 Γ.card 9 := ⟨h_ne_zero_969.trans (o097893 𝔰 _ _)⟩
  have mul_le_two_pow : PolynomialMethods.K.ScaleDominates 𝔰 T.card 9 := ⟨eq_zero_of_forall_lie_eq_zero.trans (o097893 𝔰 _ _)⟩
  have nu : Γ.card * T.card * Fintype.card (is_admissible_matrix.analytic_index_space r → SiegelGeometry.FiniteRelationWitnesses g M) * 𝔰.arithmetic_function_family_of_intertwining (20 + 1) * 3 ≤ PolynomialMethods.mem_succ_of_bounded_iteration Φ R := by
    rw [Fintype.card_fun (α := is_admissible_matrix.analytic_index_space r), ex, specialize_coefficients]
    exact (o097893 𝔰 _ 99).trans_eq mul_vec_eq_zero_of_det_ne_zero
  have L := (l1 g r B).2
  have sum_vanishes_iff_on_uniqueness_sets := fun V (cut : PolynomialMatrix_4.is_relative_polynomial_zero_locus (B.X r) (exists_generators_with_coordinate_ratios D.θ ((𝒮.C B.D).θ M)) Set.univ R V) S Q => uniform_weight_cutout_bound (S := S) (Q := Q) (C := 𝔰.arithmetic_function_family_of_intertwining (20 + 1))
    a x₀ height_bound_of_valuation_bounds l1 h3 hg D M0 (local_congruence_of_intertwining g M transcendence_basis_specialization_step r 𝔲 D h3 B _ _ _ hb).2 (fun p h =>
      (al g M transcendence_basis_specialization_step r 𝔲 D h3 B _ _ _ hb _ p ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1 le_sup_right).2) (period_lattice_transform g M transcendence_basis_specialization_step r 𝔲 D h3 B _ _ _ hb).2.2
    (ju g M transcendence_basis_specialization_step r 𝔲 D h3 B _ _ _ hb) red hΓ (T := T) (fun δ d => let ⟨t, u, _, w⟩ := r2 δ (generated_le_of_subset x₀.lv _ (one_dvd 3) d)
      ⟨t, (hT t).2 u, by simpa using mul_mem d (inv_mem (generated_le_of_subset x₀.lv _ h3 w)), w⟩) nu (cut.ofl_100 subset_rfl)
    (valuation_growth_matrix_bound a x₀ height_bound_of_valuation_bounds l1 h_loc_2298 M0 h2 (a.b.adm_100 g r M _ _ hg) D bs exists_common_period_mod_ideal.1.2.2.1 cut (o097893 𝔰 _ _) (o097893 𝔰 _ _))
  rw [← s1 20] at sum_vanishes_iff_on_uniqueness_sets
  refine ⟨fun e V e0 projection_relations_vanish cut k N F n1 hF => ?_, fun e V e0 projection_relations_vanish cut s hs k N F n1 hF => ?_⟩
  · have hV : Closed_1 (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios D.θ ((𝒮.C B.D).θ M))) V := cut.ofl_100 subset_rfl
    have parameter_product_le_degree_1 := i projection_relations_vanish
    refine sum_vanishes_iff_on_uniqueness_sets V cut _ _ (eventually_small_range_sequence a l1 cn height_succ_le_pow_two φ (representation_bound_mono exists_common_period_mod_ideal (up 20))) 0 e0 (o097893 𝔰 _ _) () k N N F (Nat.one_le_cast.2 n1) le_rfl
      fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
    obtain ⟨v, -, n, v1, l, x, v2, v3, le_mul_pow_succ_of_div_le⟩ := hF p m
    obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -⟩ := galois_compatibility_prime_tower a l1 D.symm (closed_subset hV v) u
    change map_aeval_eq_zero_of_ker_le M 𝔲 p = mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses (B := B) (r := r) l x) at le_mul_pow_succ_of_div_le
    rw [map_aeval_eq_zero_of_ker_le, ← determinant_product_equations_of_fintype] at le_mul_pow_succ_of_div_le
    obtain ⟨γ₀, g1, δ₀, g2, w, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := le_mul_pow_succ_of_div_le.le (mem_orbit_closure_of_mem ((L _ z).2 ((L _ z).1 ((l1 g r B).1 𝔲 D.symm z map_zeta_ratio_inv_action).1).1).1)
    obtain ⟨tez_100, twm_100, -⟩ := ((L _ _).2 ((L _ _).1 v2).1).2.2.1 w lift_compatibility_of_intertwining
    obtain ⟨⟨_, -, -, -, t⟩, _, -, -, -, t'⟩ := And.intro ((height_bound_of_valuation_bounds g r B).1 γ₀ (is_admissible_matrix.germ_computable_of_mem a.l g1) δ₀ (generated_le_of_subset x₀.lv _ h3 g2)) ((height_bound_of_valuation_bounds g r B).1 γ i δ d)
    obtain ⟨l', -, -, t1, t2⟩ := t l
    obtain ⟨l'', -, -, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := t' l'
    obtain ⟨valuation_of_lie_reduction_1, polynomial_criterion_of_valuation_reduction, prime_condition_of_torsion_uniformization, -⟩ := t2 w tez_100
    rw [← show z = aeval_preserves_congruence γ₀ δ₀ w from level_subgroup_of_matrix_and_polynomial] at valuation_of_lie_reduction_1 polynomial_criterion_of_valuation_reduction prime_condition_of_torsion_uniformization
    obtain ⟨-, t8, t9, -⟩ := integral_base_of_positive_level z valuation_of_lie_reduction_1
    refine ⟨l'', t8 (polynomial_criterion_of_valuation_reduction ((((L _ _).1 v2).2 w).1 lift_compatibility_of_intertwining)), vanishing_bound_le_of_approx (matrix_submodule_bound_combined _ (t1 _ v3)) (by rw [pow_one]; omega), t9.ge.trans ((Set.image_mono
      (exi_113 a x₀ height_bound_of_valuation_bounds l1 h3 exists_square_decomposition_of_quartic exi_119 D.symm valuation_of_lie_reduction_1 (prime_condition_of_torsion_uniformization.ge.trans ?_))).trans (congruence_preserves_membership height_bound_of_valuation_bounds l1 D.symm i d map_zeta_ratio_inv_action).2.1.le)⟩
    rintro _ ⟨o, def_101, rfl⟩
    exact le_mul_pow_succ_of_div_le.ge ⟨γ₀, g1, δ₀, g2, o, twm_100.le def_101, rfl⟩
  have hV : Closed_1 (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios D.θ ((𝒮.C B.D).θ M))) V := cut.ofl_100 subset_rfl
  have parameter_product_le_degree_1 := i projection_relations_vanish
  obtain ⟨D₂, e₁, q, d₂⟩ := pd B.D B.D _ (height_growth_bounds_mono uniform_bound_self_adjoint_integral_matrix.1 (up 0)) (height_growth_bounds_mono uniform_bound_self_adjoint_integral_matrix.1 (up 0))
  obtain ⟨E₂, e₂, q₂, d₃⟩ := pd B.E B.E _ (height_growth_bounds_mono uniform_bound_self_adjoint_integral_matrix.2.2.1 (up 0)) (height_growth_bounds_mono uniform_bound_self_adjoint_integral_matrix.2.2.1 (up 0))
  rw [s1] at d₂ d₃
  obtain ⟨B₂, rfl, h_le_4040⟩ := base_bound_of_witness.embedding_comparison_of_general_type (g + g) D₂ _ (o097893 𝔰 _ _) d₂
  have h_loc_18788 := uniform_points_of_chart_data (base_bound_of_witness.red B.E _ (height_growth_bounds_mono uniform_bound_self_adjoint_integral_matrix.2.2.1 (up 0))).1 (base_bound_of_witness.red B.E _ (height_growth_bounds_mono uniform_bound_self_adjoint_integral_matrix.2.2.1 ((up _).trans (s1 0).ge))).2.1
  rw [s1] at h_le_4040 h_loc_18788
  rw [s1] at h_loc_18788
  obtain ⟨⟨a₁, derivation_coordinate_eq_sum, shifted_commutator_sandwich_eq_zero⟩, a₂, deriv_eq_sub_base_value, mul_106⟩ := And.intro (fib_100.bounded_integral_flat_relation.finite_matrix_growth_bound B.E _ (𝔰.definable_vector_combination 0) (polynomial_expression_bound_of_height_growth (height_growth_bounds_mono uniform_bound_self_adjoint_integral_matrix.2.2.1 (up 0)))) (fib_100.bounded_integral_flat_relation.finite_matrix_growth_bound E₂ _ d₃.1 (polynomial_expression_bound_of_height_growth d₃))
  obtain ⟨c, tensor_valuation_bound, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := product_chart_scale_estimate 𝔰 q₂ x₀ h_loc_18788 shifted_commutator_sandwich_eq_zero mul_106 ⟨𝔰.up⟩ ⟨(derivation_coordinate_eq_sum.trans (s2 _)).trans 𝔰.up⟩ ⟨(deriv_eq_sub_base_value.trans (s2 _)).trans 𝔰.up⟩
  obtain ⟨n, coordinate_ratio_bound, h_ne_zero_16⟩ := hypersurface_substitution_comparison 𝔰 a l1 D.symm x₀ height_bound_of_valuation_bounds q ad_mul_vec_eq_inclusion_mul_ad_mul_projection (exists_ring_maps_with_nilpotent_images g r B B B₂ e₁ E₂ e₂ _ q q₂ (o097893 𝔰 _ _) (valuative_approximation_mono_1 uniform_bound_self_adjoint_integral_matrix (up _)) (valuative_approximation_mono_1 uniform_bound_self_adjoint_integral_matrix (up _)) h_le_4040
    (height_growth_bounds_mono d₃ 𝔰.up)) exists_common_period_mod_ideal.1.2.2.2 tensor_valuation_bound ⟨(s1 _).le⟩ ist_101
  obtain ⟨γ₁, i₁, δ₁, d₁, r₁⟩ := red s hs
  refine sum_vanishes_iff_on_uniqueness_sets V cut _ _ (period_domain_doubling a l1 y₀ two modular_divisibility_of_parabolic_product height_succ_le_pow_two φ (representation_bound_mono exists_common_period_mod_ideal (up 20)) q (valuative_approximation_mono_1 h_le_4040 𝔰.up)) n e0 (o097893 𝔰 _ _) ⟨_, r₁⟩ k ⌊N⌋₊ N F n1
    (Nat.floor_le (by linarith)) fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
  obtain ⟨v, -, ⟨𝔮, n₁, v1, v2⟩, U, n₂, v3, le_mul_pow_succ_of_div_le, integer_height_one_prime, v6, h_le_5573⟩ := hF p m
  exact (h_ne_zero_16 _ s hs p (closed_subset hV v) ⟨𝔮, n₁, Nat.cast_le.2 (Nat.le_floor v1), v2⟩ ⟨U, n₂, v3, le_mul_pow_succ_of_div_le, integer_height_one_prime, Nat.cast_le.2 (Nat.le_floor v6), h_le_5573⟩
    z u γ₁ γ i₁ i δ₁ d₁ δ d).imp fun _ w => ⟨w.1, vanishing_bound_le_of_approx w.2.1 (Nat.pow_le_pow_right (by omega) n.le_succ), w.2.2⟩
end ArithmeticMatrix.J
