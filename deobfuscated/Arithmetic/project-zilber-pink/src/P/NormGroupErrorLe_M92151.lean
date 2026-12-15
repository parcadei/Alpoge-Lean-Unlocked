import P.IsIntegralOfPrimeLocalTests_M51744
import P.IsTermBinaryApply_M34373
import P.AdjointOrbitApproximation_M71761

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix finite_scale_index.L finite_scale_index.indexed_polynomial_row finite_scale_index.E finite_scale_index.E.ArithmeticCoordinates_2 finite_scale_index.Top.U Module finite_scale_index.fib_100 IsUltrametricDist Filter Topology
open finite_scale_index.E.comm_ring_condition hiding map_matrix_ad map_matrix_mul_vec_1
open scoped finite_scale_index.E.comm_ring_condition
open W (bounded_presentation_embedding aeval_eq_zero_iff_of_prime_relation valuative_differential_condition)
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition)
open Algebra (adjoin)
section
variable {l : ℕ} [Fact l.Prime] {D₀ D : IsHypersurfacePresentation} {ι : ThetaOrbitSeparation D₀ D} {C : D₀.LevelIndexedCoordinateFamily} {k : Equ_100} {y : complex_coordinate_condition D₀.n ℝ} {g : transform_compatible D₀.n ℚ_[l]}
theorem exists_adjoint_generator (eta_100 : polynomial_relation_condition_18) (n : ∀ u, compatible_group_actions C k y u → ConjugatePeriodLattice (l ^ 2) (u (l ^ 2)) 1) (m : g ∈ eventual_transform_set l C k y) :
    ∃ a, RationalMatrixFamilyBounds D₀.L g a ∧ g ∈ adjoin ℚ_[l] {ad D₀.L ℚ_[l] a} :=
  let ⟨⟨a, p⟩, q⟩ := eta_100 _ D₀.L l g ⟨_, D₀.mem⟩ (local_bracket_of_eventual_transform m)
  ⟨a, p, (q a p).2.2 (cubic_ne_zero_on_polydisc (j := 0) (entry_sub_one_norm_le (fun u v => ⟨_, derivation_finset_prod 2, dvd_rfl, n u v⟩) m))⟩
theorem exists_residue_subgroup_extension (x : IntegralMatrixLift ι) {u : prime_power_residue_ring D₀.n l} (a : u ∈ matrices_over_subring l D₀.L ⊓ residue_subgroup l D₀.L) : ∃ u' ∈ matrices_over_subring l D.L ⊓ residue_subgroup l D.L, u'.1 = x.ex _ u.1 :=
  let ⟨u', p, q⟩ := exists_subring_matrix_lift_1 (x.extension_preserves_bracket_compatibility a.2.2 (mem_matrices_over_subring_iff.1 a.1))
  ⟨u', ⟨p, p.1, q ▸ x.extension_mem_base_change a.2.2⟩, q⟩
theorem exists_integral_residue_lift_1 (a : local_bracket_compatibility D₀.L g) (b : ParameterIdentities D₀ g) : ∃ u ∈ matrices_over_subring l D₀.L ⊓ residue_subgroup l D₀.L, u.1 = g :=
  let ⟨u, p, q⟩ := exists_subring_matrix_lift_1 a
  ⟨u, ⟨p, p.1, q ▸ graded_frame_matrix_comparison.1 b⟩, q⟩
theorem conjugate_period_lattice_of_compatible_actions (eta_100 : polynomial_relation_condition_18) (t1 : polynomial_family_property_1) (x : IntegralMatrixLift ι) {𝔱} (a : D₀.SmallRangeSequence 𝔱 y) (c : D₀.exists_common_valuation_denominator 𝔱 = 𝔱) {t : transform_compatible D.n ℚ} (h : SurjectiveParabolicLieEndomorphism D.L t)
    (f : ∀ a ∈ 𝔱, t *ᵥ ι *ᵥ a = ι *ᵥ a) (n : ∀ u, compatible_group_actions C k y u → ConjugatePeriodLattice (l ^ 2) (u (l ^ 2)) 1) (m : g ∈ eventual_transform_set l C k y) :
    Commute (x.ex _ g) (complex_linear_map_of_rational t) := by
  obtain ⟨b, p, q⟩ := exists_adjoint_generator eta_100 n m
  have u := mem_span_base_change (U := 𝔱) (y := b) fun s v => LT.A.K.ad_mul_vec_eq_zero_symm (ad_eq_zero_of_fixed p (mul_coordinate_lift_eq_self t1 m (centralizes_of_mem_fixed_subspace c a.2.2) v))
  rw [c] at u
  have e : complex_linear_map_of_rational t *ᵥ minpoly_eq_of_monic_irreducible ℚ_[l] ι *ᵥ b = minpoly_eq_of_monic_irreducible ℚ_[l] ι *ᵥ b := (Submodule.span_le (p := LinearMap.eqLocus ((minpoly_eq_of_monic_irreducible ℚ_[l] t).mulVecLin ∘ₗ
    (minpoly_eq_of_monic_irreducible ℚ_[l] ι).mulVecLin) (minpoly_eq_of_monic_irreducible ℚ_[l] ι).mulVecLin)).2 (Set.image_subset_iff.2 fun s v => show minpoly_eq_of_monic_irreducible ℚ_[l] t *ᵥ minpoly_eq_of_monic_irreducible ℚ_[l] ι *ᵥ exists_homogeneous_polynomial_over_algebra _ s = minpoly_eq_of_monic_irreducible ℚ_[l] ι *ᵥ exists_homogeneous_polynomial_over_algebra _ s by
      rw [rat_matrix_mul_vec_scalar_extension, rat_matrix_mul_vec_scalar_extension, f s v]) u
  exact (Algebra.commute_of_mem_adjoin_singleton_of_commute (x.extension_mem_adjoint_algebra q) ((parabolic_automorphism_map (Rat.castHom ℚ_[l]) h _).trans
    (congrArg (ad D.L _ · * _) e))).symm
theorem norm_group_error_le {n : ℕ} {L : IntegralLieBracket n} {γ w g g₀ W : prime_power_residue_ring n l} {r : ℝ} (a : g ∈ matrices_over_subring l L) (b : g₀ ∈ matrices_over_subring l L) (c : w ∈ matrices_over_subring l L) (d : W ∈ matrices_over_subring l L)
    (p : ‖g.1 * γ.1 - g₀.1‖ ≤ r) (q : ‖W.1 - w.1‖ ≤ r) : ‖(γ * w * (g⁻¹ * W * (w⁻¹ * (g₀ * w)))⁻¹).1 - 1‖ ≤ r := by
  have k := inv_mem (mul_mem (mul_mem (inv_mem a) d) (mul_mem (inv_mem c) (mul_mem b c)))
  have e : (γ * w).1 - (g⁻¹ * W * (w⁻¹ * (g₀ * w))).1 = g⁻¹.1 * ((g.1 * γ.1 - g₀.1) * w.1 - (W.1 - w.1) * (w⁻¹ * (g₀ * w)).1) := by
    simp only [Units.val_mul, mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv_cancel_left]
    abel
  rw [Units.val_mul, ← (g⁻¹ * W * (w⁻¹ * (g₀ * w))).mul_inv, ← sub_mul, e]
  refine (galois_valuation_estimate k.2.1 _).trans ((padic_value_prime_zpow a.2.2 _).trans (exi_200 (b := 0) ?_ ?_))
  · rw [sub_zero]; exact (galois_valuation_estimate c.2.1 _).trans p
  · rw [zero_sub, norm_neg]; exact (galois_valuation_estimate (mul_mem (inv_mem c) (mul_mem b c)).2.1 _).trans q
end

set_option maxHeartbeats 1000000 in
theorem matrix_bound_of_differential_estimates (norm_sq_mul_pow_le_sum_of_squares : analytic_matrix_data.MatrixNorms_1.compact_domain_coordinate_bound) (pow_100 : SiegelGeometry.valuation_reduction_principle) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (sp : tagged_matrix_inverse_separation_condition) (transform_polynomial_pair : galois_level_hom_compatibility) (t1 : polynomial_family_property_1) (tendsto_padic_of_pow_dvd_sub : polynomial_approximation_condition) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (m0 : integer_exponent_data)
    (uniform_bound_self_adjoint_integral_matrix : E.graded_fraction_analytic_polynomial_bound) (ul : period_isogeny_commutes_with_congruence) (exists_maximal_ideal_of_valuation : iterate_continuity_condition) (lie_102 : intermediate_field_valuation_extension_property) (eta_100 : polynomial_relation_condition_18) (invariant_eq_prod_one_sub_sq : number_field_minpoly_condition_3) (norm_bound_operator_action : finitary_prime_condition.polynomial_field_descent_condition) {S : DerivationEmbeddingInvariance} (twm_100 : polynomial_differentiation_condition_1.even_theta_size_condition S) (hm : arithmetic_point_bound_under_hom S) :
    prime_minimal_polynomial_condition S := by
  intro D₀ U₀ y k l _ p v E x w 𝔱 W st D ι ε t W' 𝔥 𝔰 h Z M base_le_threshold _ ad_cube_apply_eq_ad_apply com_124 scaled_det_eq_of_mem_span
  classical
  obtain ⟨⟨cont_diff_at_smul_fderiv_apply, ⟨Y, eval_eq_zero_of_aeval_eq_zero_of_indep⟩, pl, frobenius_semilinear_generation⟩, ⟨ht, submodule_estimate_of_analytic_bounds, lt, exists_common_period_mod_ideal, h_loc_556, lw', differential_subsystem_condition⟩, ⟨⟨ε', determinant_equations_of_special_linear, option_elim_comp_1, h_arg_1719⟩, h_arg_5776, h_arg_9979⟩, exists_support_pairing, fs, map_zeta_ratio_inv_action, -, unit_equation_ratio_height_le, tendsto_coeff_sum_smul⟩ := base_le_threshold
  obtain ⟨matrix_lattice_of_coprime_level⟩ := nonempty_integral_matrix_lift eval_eq_zero_of_aeval_eq_zero_of_indep frobenius_semilinear_generation
  have hι : D₀.Hom D ι := ⟨eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1, eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.1⟩
  obtain ⟨W, kw, rfl⟩ := exists_integral_residue_lift_1 (bracket_compatible_of_approximation st) (parameter_identities_of_local_approximation tendsto_padic_of_pow_dvd_sub st)
  obtain ⟨W', -, rfl⟩ := exists_subring_matrix_lift_1 h_loc_556
  have hlo_145 : matrix_lattice_of_coprime_level.ex _ W.1 = W'.1 := matrix_lattice_of_coprime_level.exp_ad_and_neg_eq kw.2.2 (graded_frame_matrix_comparison.1 lw') differential_subsystem_condition
  obtain ⟨t, rfl⟩ := submodule_estimate_of_analytic_bounds.isUnit
  rw [show W'.1 * complex_linear_map_of_rational t.1 * W'.1⁻¹ = (W' * finitary_prime_condition.admissible_polynomial_family_estimate l t * W'⁻¹).1 by rw [← coe_units_inv]; rfl] at h_arg_5776 h_arg_9979 fs
  have definable_chart_fiber_condition : t ∈ finitary_prime_condition.Q D := ex_mem_closed_unit_ball ht (base_change_iff_commutes.2 fun ω u => Matrix.map_injective (Rat.cast_injective (α := ℚ_[l]))
    ((map_rational_matrix_mul_1 _ _).trans ((lt ω u).trans (map_rational_matrix_mul_1 _ _).symm)))
  have hw : W' ∈ residue_subgroup l D.L := ⟨h_loc_556.1.2, graded_frame_matrix_comparison.1 lw'⟩
  have hT := mul_mem (mul_mem hw (prime_estimate_mem_residue_subgroup definable_chart_fiber_condition)) (inv_mem hw)
  have h_loc_20641 : IsOfFinOrder (W' * finitary_prime_condition.admissible_polynomial_family_estimate l t * W'⁻¹).1 := by
    obtain ⟨N, is_compatible_lie_extension, e⟩ := isOfFinOrder_iff_pow_eq_one.1 submodule_estimate_of_analytic_bounds
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨N, is_compatible_lie_extension, ?_⟩
    rw [← Units.val_pow_eq_pow_val, conj_pow, ← map_pow, show t ^ N = 1 from Units.ext e, map_one, mul_one, mul_inv_cancel, Units.val_one]
  have t0 : t ≠ 1 := fun z => h_arg_9979.elim fun a u => u (by simp [z])
  obtain ⟨d, dt⟩ : ∃ d, polynomial_ideal_point_set_condition d t.1 := let ⟨d, A, B, p, q⟩ := exists_common_positive_denominator t.1 t.1⁻¹
    ⟨d, p, ((isUnit_iff_isUnit_det _).1 t.isUnit).ne_zero, A, B, q⟩
  obtain ⟨h_loc_19286, reindex_sigma_of_admissible, affine_relation_system_and, matrix_reduction_of_auxiliary_bounds⟩ := st.pt
  obtain ⟨k₁, shifted_commutator_sandwich_eq_zero, ist_101, n1⟩ := invariant_eq_prod_one_sub_sq D₀ _ k y _ h_loc_19286 (derivation_finset_prod (l := l) 2)
  obtain ⟨k₂, mul_106, ite_101, power_growth_estimate_of_le_pow⟩ := invariant_eq_prod_one_sub_sq D₀ _ k₁ x _ (valuation_le_one_of_aut reindex_sigma_of_admissible shifted_commutator_sandwich_eq_zero ist_101.2.1) (derivation_finset_prod (l := l) 2)
  obtain ⟨η, hη⟩ := exists_arithmetic_point (valuation_le_one_of_aut ist_101 mul_106 ite_101.2.1)
  obtain ⟨k', ad_mul_vec_eq_inclusion_mul_ad_mul_projection, -, ite_102, -⟩ := (hm D₀ D ι hι).choose_spec y k₂ η (valuation_le_one_of_aut ist_101 mul_106 ite_101.2.1) hη
  have transfer_of_algebraic_independent_images := shifted_commutator_sandwich_eq_zero.trans (mul_106.trans ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
  refine ⟨k', transfer_of_algebraic_independent_images, ite_102, fun c X₀ => ?_⟩
  have not_countable_image_ball := PrimePeriodMatrices.not_countable_image_ball sp cont_diff_at_smul_fderiv_apply
  have h_loc_14838 := (Fact.out : l.Prime).two_le
  have root_system_element : ∀ β ∈ PeriodIsogenyData D l M, β ∈ homogeneous_gluing_base_change D.L ℚ := fun β u => base_change_iff_commutes.2 (ul D l M Fact.out ad_cube_apply_eq_ad_apply com_124 β u)
  have h_le_8372 := chain_matrix_conditions_iff_descends.2 pl.1.2.1
  have c' := chain_matrix_conditions_iff_descends.2 determinant_equations_of_special_linear.1.2.1
  have b' := (PrimePeriodMatrices.padic_matrix_bound_iff_norm one_pos.le).1 determinant_equations_of_special_linear.2
  have h_mem_1809 : ∀ a ∈ 𝔥, ε' *ᵥ a = a := fun a u =>
    (mem_idempotent_range_iff_fixed determinant_equations_of_special_linear.1.1).1 ((h_arg_1719.trans_le ((Submodule.span_le (p := LinearMap.range ε'.mulVecLin)).2 fun _ ⟨_, _, _, _, r⟩ => ⟨_, r.symm⟩)) u)
  have valuation_specialization_of_integral_generator : ∀ g ∈ eventual_transform_set l (S.C D₀) k' y, ∀ a ∈ 𝔥, matrix_lattice_of_coprime_level.ex _ g *ᵥ a ∈ 𝔥 := fun g u => h_arg_1719.trans_le ((Submodule.span_le
    (p := 𝔥.comap (matrix_lattice_of_coprime_level.ex _ g).mulVecLin)).2 fun _ ⟨ω, q, a, m, r⟩ => h_arg_1719.ge (Submodule.subset_span ⟨ω, q, _, mul_vec_mem_lie_retract tendsto_padic_of_pow_dvd_sub (exists_shifted_power_bound transfer_of_algebraic_independent_images u) a m, by
      have e := graded_frame_matrix_comparison.1 (parameter_identities_of_eventual_transform tendsto_padic_of_pow_dvd_sub u)
      rw [r, mulVecLin_apply, mulVec_mulVec, exists_coeff_norm_iff_branched_fiber.1 (matrix_lattice_of_coprime_level.extension_mem_base_change e) _ c', ← mulVec_mulVec, mulVec_mulVec _ (matrix_lattice_of_coprime_level.ex _ g),
        graded_frame_matrix_comparison.2 (matrix_lattice_of_coprime_level.extension_mem_base_change e) ω q, ← mulVec_mulVec, mulVec_mulVec a, show matrix_lattice_of_coprime_level.ex ℚ_[l] g * indexed_polynomial_row.map_mod_principal (l := l) ι = indexed_polynomial_row.map_mod_principal (l := l) ι * g from matrix_lattice_of_coprime_level.extension_intertwines_inclusion e, ← mulVec_mulVec]⟩))
  have off : ∀ b, ε *ᵥ b = b → ∀ v, ε *ᵥ v = 0 → ad D.L _ b *ᵥ v = 0 := fun b u v z => by rw [← u, centroid_ad_apply h_le_8372, z, mulVec_zero]
  have pa : ∀ g ∈ eventual_transform_set l (S.C D₀) k' y, matrix_lattice_of_coprime_level.ex _ g ∈ adjoin ℚ_[l] (ad D.L ℚ_[l] '' ↑(wt D.L h 0 ⊓ exists_spanning_field_generators D.L 𝔰 ⊔ ⨆ i > 0, wt D.L h i)) :=
    fun g u => by
      obtain ⟨a, p, q⟩ := exists_adjoint_generator eta_100 n1 (exists_shifted_power_bound (mul_106.trans ad_mul_vec_eq_inclusion_mul_ad_mul_projection) u)
      refine Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ ?_)) (matrix_lattice_of_coprime_level.extension_mem_adjoint_algebra q)
      have z : ε *ᵥ (minpoly_eq_of_monic_irreducible _ ι *ᵥ a - ε *ᵥ minpoly_eq_of_monic_irreducible _ ι *ᵥ a) = 0 := by rw [mulVec_sub, mulVec_mulVec _ ε ε, pl.1.1, sub_self]
      rw [← add_sub_cancel (ε *ᵥ minpoly_eq_of_monic_irreducible _ ι *ᵥ a) (minpoly_eq_of_monic_irreducible _ ι *ᵥ a)]
      exact add_mem (tendsto_coeff_sum_smul a (lie_mem' (exists_shifted_power_bound transfer_of_algebraic_independent_images u) p)) (Submodule.mem_sup_left ⟨exists_definable_point.2 (off _ (fs h (.inl rfl)).1 _ z),
        lie_compatible_iff_le_normalizer.2 fun b m => LT.A.K.ad_mul_vec_eq_zero_symm (off _ (fs b (.inr m)).1 _ z) ▸ zero_mem _⟩)
  obtain ⟨lam, cl, h_loc_24045, e, e0, rel_index_eq_map_mul_ker, wl⟩ := exists_lattice_element_of_top norm_sq_mul_pow_le_sum_of_squares pow_100 exists_square_decomposition_of_quartic not_countable_image_ball (by omega) com_124 exists_support_pairing
  obtain ⟨c₁, sg⟩ := sig uniform_bound_self_adjoint_integral_matrix not_countable_image_ball ⟨com_124, pl, ul D l M Fact.out ad_cube_apply_eq_ad_apply com_124⟩ (by omega) scaled_det_eq_of_mem_span cl rel_index_eq_map_mul_ker (fun v z => ⟨by
    simpa using wl 0 v (exists_definable_point.2 (off _ (fs h (.inl rfl)).1 v z)), off _ (fs Z (.inr map_zeta_ratio_inv_action)).1 v z⟩) unit_equation_ratio_height_le
  obtain ⟨C₁, evr_100⟩ := exists_maximal_ideal_of_valuation _ D.L l h Z 𝔰 _ lam e e0 exists_support_pairing wl ⟨Units.isUnit _, hT.1⟩ (fun a u => (fs a u).2) map_zeta_ratio_inv_action unit_equation_ratio_height_le
  obtain ⟨C₂, blm_100⟩ := exists_maximal_ideal_of_valuation _ D.L l h Z 𝔰 _ lam e e0 exists_support_pairing wl ⟨Units.isUnit _, (inv_mem hT).1⟩ (fun a u =>
    (congrArg _ (fs a u).2).symm.trans (by rw [mulVec_mulVec, Units.inv_mul, one_mulVec])) map_zeta_ratio_inv_action unit_equation_ratio_height_le
  obtain ⟨s₀, hs⟩ := pow_unbounded_of_one_lt (max C₁ C₂) (PrimePeriodMatrices.exists_quartic_decomposition (l := l))
  obtain ⟨r, lie_representation_of_not_dvd, h_loc_2788⟩ := exists_common_coordinate_indexing l norm_sq_mul_pow_le_sum_of_squares not_countable_image_ball
  obtain ⟨d₀, c₄, cn⟩ := lie_102 _ D.L l 𝔥 _ ⟨_, D.mem⟩ ⟨Units.isUnit _, hT.1⟩ h_loc_20641 h_arg_5776 h_arg_9979 r lie_representation_of_not_dvd
  obtain ⟨c₀, rr, z, exists_norm_reduction⟩ := twm_100 D₀ st.exists_limit_polynomial_system.2.1 D.n
  obtain ⟨⟨w₀, em, -⟩, -⟩ := exists_norm_reduction D ι (Y + 3) 3 cont_diff_at_smul_fderiv_apply le_rfl (bounded_presentation_mono eval_eq_zero_of_aeval_eq_zero_of_indep (by omega) (by omega)) three_pos dvd_rfl (by omega)
  obtain ⟨C, complex_structure_intertwine⟩ := exists_bound_of_commuting_projection norm_bound_operator_action ul em (d * l ^ s₀) c' determinant_equations_of_special_linear.1.1 b' h_mem_1809 (exists_coeff_norm_iff_branched_fiber.1 hT.2 _ c')
  obtain ⟨J, complex_sequence_estimate⟩ : ∃ J, J = c₁ * (6 * c + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨m, m0', hn⟩ := exists_exponential_counting_parameters (Fact.out : l.Prime).one_lt (c₄ * c₄ * C + 1) (15 + J * l + ⌈X₀⌉₊ + (Y + 1)) (c + 1)
  obtain ⟨α₀, a0, A, A1, A2, root_pairing_trichotomy_2⟩ := sg ((6 * c + 1) * m) _ (pow_pos (tendsto_inv_pow_at_top_zero (l := l)) m) padic_norm_prime_pow_le_one
  obtain ⟨⟨s₁, s1, s1'⟩, s₂, s2, s2'⟩ := cn m
  have analytic_bound_of_sum : c₁ * ((6 * c + 1) * m + 1) ≤ J * m ∧ m ≤ J * m := by
    have := Nat.mul_le_mul_left c₁ m0'
    constructor <;> nlinarith [Nat.zero_le (c₁ * c * m)]
  have definable_of_reindexed_polynomials : 15 + J * m * l + ⌈X₀⌉₊ + (Y + 1) ≤ (15 + J * l + ⌈X₀⌉₊ + (Y + 1)) * m := by
    nlinarith [Nat.mul_le_mul_left ⌈X₀⌉₊ m0', Nat.mul_le_mul_left Y m0']
  generalize (15 + J * l + ⌈X₀⌉₊ + (Y + 1)) * m = X at hn definable_of_reindexed_polynomials
  generalize J * m = j at analytic_bound_of_sum definable_of_reindexed_polynomials
  have exists_uniform_length_of_degree_growth : Real.log ((15 * l ^ j : ℕ) : ℝ) ≤ X := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    refine (add_le_add (Real.log_le_self (by positivity)) (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity))
      (by positivity))).trans ?_
    exact_mod_cast (by omega : 15 + j * l ≤ X)
  have analytic_comparison_of_trace : ∀ β ∈ A, polynomial_ideal_point_set_condition (l ^ j) β := fun β u => ideal_point_of_dvd (A2 β u).2.1 (pow_dvd_pow l analytic_bound_of_sum.1) (derivation_finset_prod j)
  have p1 : 0 < 15 * l ^ j := Nat.mul_pos (by decide) (derivation_finset_prod j)
  refine ⟨X, (Nat.le_ceil X₀).trans (Nat.cast_le.2 (by omega)), map_111 m 𝔥, 15 * l ^ m, j, A.image (· * ι), _, s₂.card * C, α₀, a0,
    ⟨cont_diff_at_smul_fderiv_apply, le_rfl, signed_level_set_realization_of_le analytic_bound_of_sum.2, by exact_mod_cast (by omega : 2 ≤ X), exists_uniform_length_of_degree_growth, le_trans ?_ exists_uniform_length_of_degree_growth, ι, Y + 1, bounded_presentation_mono eval_eq_zero_of_aeval_eq_zero_of_indep (by omega) (by omega),
      Nat.cast_le.2 (by omega), fun α u => ?_⟩, signed_level_set_realization_of_le le_rfl, mul_dvd_mul_left 15 (pow_dvd_pow l analytic_bound_of_sum.2), isi_100 m0 (fun g u => ?_)
      (Nat.mul_pos (by decide) (derivation_finset_prod m)) (Dvd.dvd.mul_right (by decide) _) (dvd_mul_left _ _), complex_structure_intertwine m s₂ _ s2' ?_, ?_, ?_, fun s α u v q =>
        let ⟨γ, g, β, b, e⟩ := root_pairing_trichotomy_2 s α u v q; ⟨γ, g, _, Finset.mem_image_of_mem _ b, by rw [e, Matrix.mul_assoc]⟩⟩
  · have := (Finset.card_image_le (f := (· * ι))).trans (A1.trans (Nat.pow_le_pow_right (by omega) analytic_bound_of_sum.1))
    exact Real.log_le_log (Nat.cast_pos.2 (Finset.card_pos.2 (Finset.insert_nonempty _ _)))
      (Nat.cast_le.2 ((Finset.card_insert_le _ _).trans (by omega)))
  · obtain ⟨β, evr_100, blm_100, rfl⟩ : ∃ β ∈ PeriodIsogenyData D l M, polynomial_ideal_point_set_condition (l ^ j) β ∧ α = β * ι := (Finset.mem_insert.1 u).elim (fun e => ⟨_, mem_period_isogeny_data PrimePeriodMatrices.derivation_finset_prod
      (one_mem _), ideal_point_of_dvd (factorial_lift_level_one 1) (one_dvd _) (derivation_finset_prod j), e.trans ((congrArg (· * ι) matrix_lift_one).trans (Matrix.one_mul ι)).symm⟩) fun u =>
        let ⟨β, b, e⟩ := Finset.mem_image.1 u; ⟨β, (A2 β b).1, analytic_comparison_of_trace β b, e.symm⟩
    exact integral_lift_of_bounded_presentation matrix_lattice_of_coprime_level (bounded_presentation_mono eval_eq_zero_of_aeval_eq_zero_of_indep le_rfl Y.le_succ) frobenius_semilinear_generation evr_100.1 (root_system_element β evr_100) (ideal_point_of_dvd blm_100 (dvd_mul_left _ _) p1)
  · obtain ⟨g, u', rfl⟩ := exists_eventual_transform_lift transform_polynomial_pair tendsto_padic_of_pow_dvd_sub integral_base_of_positive_level matrix_lattice_of_coprime_level hι (st.exists_limit_polynomial_system.2.2.1 ▸ st.exists_limit_polynomial_system.1.1) (valuation_le_one_of_aut h_loc_19286 transfer_of_algebraic_independent_images ite_102.2.1) u
    exact valuation_specialization_of_integral_generator g u'
  · rintro _ ⟨_, transform_germ_index, γ₀, symmetric_shear_conjugation, u, u₀, ⟨σ, f, mu⟩, ⟨σ₀, f₀, h_arg_12807⟩, cg, rfl⟩
    obtain ⟨β, ub, rfl⟩ := Finset.mem_image.1 transform_germ_index
    obtain ⟨h_loc_22413, -, s, κ, exists_subst_hom_preserving_constant, h_mem_1338, h_le_5430, h_le_157⟩ := A2 β ub
    have pulled_back_operator_condition := analytic_comparison_of_trace β ub
    obtain ⟨b, rfl⟩ := (isUnit_iff_isUnit_det β).2 pulled_back_operator_condition.2.1.isUnit
    have cone_coordinate_coefficient := (st.transcendence_basis_specialization_step (3 * j)).1
    obtain ⟨γ', h_mem_1711, h_loc_19751, h_arg_6844⟩ := exists_congruent_reduction_lift l ul matrix_lattice_of_coprime_level hι (mul_mem symmetric_shear_conjugation cone_coordinate_coefficient)
    obtain ⟨g, tg⟩ := exists_two_point_test_function (l := l) mu
    obtain ⟨g₀, h_arg_6244⟩ := exists_two_point_test_function (l := l) h_arg_12807
    have scaled_observable_preserves_invariant_tensors : g ∈ eventual_transform_set l (S.C D₀) k' y := ⟨u, ⟨σ, f, mu⟩, tg⟩
    have h_mem_527 : g₀ ∈ eventual_transform_set l (S.C D₀) k' _ := ⟨u₀, ⟨σ₀, f₀, h_arg_12807⟩, h_arg_6244⟩
    obtain ⟨g, group_preserves_bilinear_form, rfl⟩ := exists_integral_residue_lift_1 (local_bracket_of_eventual_transform scaled_observable_preserves_invariant_tensors) (parameter_identities_of_eventual_transform tendsto_padic_of_pow_dvd_sub scaled_observable_preserves_invariant_tensors)
    obtain ⟨g₀, h_arg_5613, rfl⟩ := exists_integral_residue_lift_1 (local_bracket_of_eventual_transform h_mem_527) (parameter_identities_of_eventual_transform tendsto_padic_of_pow_dvd_sub h_mem_527)
    have m768693 : g⁻¹.1 ∈ eventual_transform_set l (S.C D₀) k' y := let ⟨_, a, b⟩ := eventual_transform_exists_left_inv scaled_observable_preserves_invariant_tensors; Units.inv_eq_of_mul_eq_one_left b ▸ a
    have mv := frobenius_mul_mem_eventual_transform cone_coordinate_coefficient affine_relation_system_and.1 h_mem_527
    rw [← reduction_mod_prime_val, ← reduction_mod_prime_val, map_inv, ← Units.val_mul, ← Units.val_mul] at mv
    have kl : ∀ γ ∈ D₀.norm_kronecker_eq_mul 3, reduction_mod_prime l γ ∈ matrices_over_subring l D₀.L ⊓ residue_subgroup l D₀.L := fun γ u =>
      ⟨reduction_mem_matrix_subring u, prime_estimate_mem_residue_subgroup (ex_mem_closed_unit_ball (g := finitary_prime_condition.exists_factorial_unit_threshold_of_std γ) (mem_period_isogeny_data two_pos u).1 (determinant_bound_mem_base_change ul u))⟩
    have exists_monic_division_degree_bound : l ^ (3 * j) ∣ (15 * l ^ j) ^ 3 := by rw [mul_pow, ← pow_mul, mul_comm j]; exact dvd_mul_left _ _
    have p0 : 0 ≤ ‖(l : ℚ_[l])‖ ^ (3 * j) := by positivity
    have h_loc_13917 := norm_group_error_le (γ := reduction_mod_prime l γ₀) group_preserves_bilinear_form.1 h_arg_5613.1 (kl _ cone_coordinate_coefficient).1 kw.1 (exi_200 (exi_200 (by
      rw [reduction_mod_prime_val, frobenius_lift_mul, ← sub_mul]
      exact (galois_valuation_estimate (nz γ₀.1) _).trans ((padic_inv_norm_le_of_dvd p0).2 (norm_sub_frobenius_lift_le mu tg (pow_pos p1 3) exists_monic_division_degree_bound conjugate_period_lattice_refl))) ((padic_inv_norm_le_of_dvd p0).2 (lattice_congruence_iff_entry_norm_bound.1 (conjugate_period_lattice_of_dvd_1 exists_monic_division_degree_bound cg))))
        ((norm_sub_rev _ _).trans_le ((padic_inv_norm_le_of_dvd p0).2 (norm_sub_frobenius_lift_le h_arg_12807 h_arg_6244 (pow_pos p1 3) exists_monic_division_degree_bound conjugate_period_lattice_refl))))
      (by rw [reduction_mod_prime_val]; exact (padic_inv_norm_le_of_dvd p0).2 ((coordinate_transform_of_approximation st).mab_100 (congruent_of_successive_congruences (fun j => (st.transcendence_basis_specialization_step j).2.1) _)))
    have kronecker_mul_vec_apply_1 := mul_mem (inv_mem (kl _ cone_coordinate_coefficient)) (mul_mem h_arg_5613 (kl _ cone_coordinate_coefficient))
    generalize (reduction_mod_prime l (w (3 * j)))⁻¹ * (g₀ * reduction_mod_prime l (w (3 * j))) = v₀ at mv h_loc_13917 kronecker_mul_vec_apply_1
    have coordinate_evaluation_condition := inv_mem group_preserves_bilinear_form
    have h_loc_2783 := mul_mem (mul_mem (kl _ symmetric_shear_conjugation) (kl _ cone_coordinate_coefficient)) (inv_mem (mul_mem (mul_mem coordinate_evaluation_condition kw) kronecker_mul_vec_apply_1))
    rw [← reduction_mod_prime_val, map_mul, ← inv_mul_cancel_right (reduction_mod_prime l γ₀ * _) (g⁻¹ * W * v₀)] at h_arg_6844
    generalize reduction_mod_prime l γ₀ * reduction_mod_prime l (w (3 * j)) * (g⁻¹ * W * v₀)⁻¹ = finset_spec at h_loc_13917 h_loc_2783 h_arg_6844
    obtain ⟨ν, denominator_ne_zero_and_spec, h_loc_23940⟩ := exists_residue_subgroup_extension matrix_lattice_of_coprime_level h_loc_2783
    obtain ⟨g', g1, g2⟩ := exists_residue_subgroup_extension matrix_lattice_of_coprime_level coordinate_evaluation_condition
    obtain ⟨v', -, v2⟩ := exists_residue_subgroup_extension matrix_lattice_of_coprime_level kronecker_mul_vec_apply_1
    rw [Units.val_mul, matrix_lattice_of_coprime_level.exp_mul_of_sq_mul_eq_zero h_loc_2783.2.2 (mul_mem (mul_mem coordinate_evaluation_condition kw) kronecker_mul_vec_apply_1).2.2, Units.val_mul, matrix_lattice_of_coprime_level.exp_mul_of_sq_mul_eq_zero (mul_mem coordinate_evaluation_condition kw).2.2 kronecker_mul_vec_apply_1.2.2,
      Units.val_mul, matrix_lattice_of_coprime_level.exp_mul_of_sq_mul_eq_zero coordinate_evaluation_condition.2.2 kw.2.2, hlo_145, ← h_loc_23940, ← g2, ← v2, ← mul_assoc, ← mul_assoc] at h_arg_6844
    have eval_tensor_polynomial : ∀ x ∈ ({g'.1, g'.1⁻¹} : Set _), x ∈ adjoin ℚ_[l] (ad D.L ℚ_[l] '' ↑(wt D.L h 0 ⊓ exists_spanning_field_generators D.L 𝔰 ⊔ ⨆ i > 0, wt D.L h i)) := by
      rintro _ (rfl | rfl)
      · exact g2 ▸ pa _ m768693
      · rw [g2, inv_eq_right_inv (matrix_lattice_of_coprime_level.exp_neg_mul_exp coordinate_evaluation_condition.2.2 g.inv_mul)]
        exact pa _ scaled_observable_preserves_invariant_tensors
    have valuation_bound_polynomial_eval : aeval_eq_zero_iff_of_prime_relation (b.1 * ι) (arithmeticAction_1 γ₀ (arithmeticAction_1 (w (3 * j)) x)) = aeval_eq_zero_iff_of_prime_relation (b * finitary_prime_condition.exists_factorial_unit_threshold_of_std γ').1 (aeval_eq_zero_iff_of_prime_relation ι x) := by
      rw [← local_approximation_bound.matrix_mul_action_eq_comp_apply, ← determinant_lift_action, ← rational_action_mul, ← rational_action_mul, Matrix.mul_assoc, ← h_loc_19751, ← Matrix.mul_assoc, Units.val_mul]
    refine ⟨rational_action_mul b.1 ι _ ▸ h_loc_22413.1.2 _ (hι.2 _ (matrix_action_mem_of_maps_le symmetric_shear_conjugation (matrix_action_mem_of_maps_le cone_coordinate_coefficient affine_relation_system_and.1))), _, orthogonal_relation_expansion c' determinant_equations_of_special_linear.1.1 b' h_mem_1809 (ex_mem_closed_unit_ball h_loc_22413.1 (root_system_element _ h_loc_22413)) definable_chart_fiber_condition h_mem_1711 t0 pulled_back_operator_condition
      ((PrimePeriodMatrices.ideal_point_iff_norm_bounds h_loc_22413).1 pulled_back_operator_condition) dt m0' analytic_bound_of_sum.2 h_mem_1338 h_le_5430 (ext_iff_mulVec.2 fun v => by
        rw [← mulVec_mulVec, h_le_157 _ (by rw [mulVec_mulVec, option_elim_comp_1, zero_mulVec]), mulVec_mulVec]) (Units.ext h_arg_6844) denominator_ne_zero_and_spec.2 (by
          rw [h_loc_23940, ← matrix_lattice_of_coprime_level.exists_int_of_ex_eq_one_1, ← map_sub]; exact (matrix_lattice_of_coprime_level.norm_exp_partial_sum_le _).trans h_loc_13917) g1.2 ⟨g1.1, lie_coordinate_transform_of_stable (g2 ▸ valuation_specialization_of_integral_generator _ m768693)⟩
      (Units.ext (show Commute v'.1 (complex_linear_map_of_rational t.1) from v2 ▸ conjugate_period_lattice_of_compatible_actions eta_100 t1 matrix_lattice_of_coprime_level affine_relation_system_and matrix_reduction_of_auxiliary_bounds ht.1 exists_common_period_mod_ideal power_growth_estimate_of_le_pow (exists_shifted_power_bound ad_mul_vec_eq_inclusion_mul_ad_mul_projection mv))) ?_, ?_⟩
    · rintro _ (rfl | rfl)
      · exact (padic_inv_norm_le_of_dvd (by positivity)).2 fun i i' => (evr_100 _ (mem_matrices_over_subring_iff.1 g1.1) eval_tensor_polynomial _ s exists_subst_hom_preserving_constant i i').trans ((le_max_left _ _).trans hs.le)
      · exact (padic_inv_norm_le_of_dvd (by positivity)).2 fun i i' => (blm_100 _ (mem_matrices_over_subring_iff.1 g1.1) eval_tensor_polynomial _ s exists_subst_hom_preserving_constant i i').trans ((le_max_right _ _).trans hs.le)
    · rw [valuation_bound_polynomial_eval, ← rational_action_mul, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, rational_action_mul, ← rational_action_mul t.1]
      exact congrArg _ ((mul_vec_mem_of_generators (W := LinearMap.eqLocus (exists_positive_trace_ratio (t.1 * ι)).mulVecLin (exists_positive_trace_ratio ι).mulVecLin)).2 (fun b u => (lifted_matrix_mul_vec _ b).trans
        ((congrArg cartier_operator_of_perfect_field ((mulVec_mulVec _ _ _).symm.trans (exists_common_period_mod_ideal b u))).trans (lifted_matrix_mul_vec _ b).symm)) affine_relation_system_and.2.2)
  · have q : c₄ * c₄ * C * X ^ c < l ^ m := (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right (by omega) c.le_succ)).trans_lt hn
    have : c₄ * (s₂.card * C * X ^ c) < c₄ * (map_111 m 𝔥).relIndex (D.norm_kronecker_eq_mul 3) :=
      calc c₄ * (s₂.card * C * X ^ c) ≤ c₄ * (c₄ * l ^ (m * d₀) * C * X ^ c) := by gcongr
        _ = c₄ * c₄ * C * X ^ c * l ^ (m * d₀) := by ring
        _ < l ^ m * l ^ (m * d₀) := Nat.mul_lt_mul_of_pos_right q (derivation_finset_prod _)
        _ = l ^ (m * (d₀ + 1)) := by ring
        _ ≤ _ := s1.trans (Nat.mul_le_mul_left _ (h_loc_2788 𝔥 m s₁ s1'))
    exact_mod_cast Nat.lt_of_mul_lt_mul_left this
  · have q : X < l ^ m := ((Nat.le_self_pow c.succ_ne_zero X).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans_lt hn
    have q' : 15 * l ^ m + X + 2 ≤ l ^ (m + 5) := by
      have := Nat.mul_le_mul_left (l ^ m) (Nat.pow_le_pow_left h_loc_14838 5)
      rw [pow_add]
      omega
    have : (15 * l ^ m + X + 2) ^ c < l ^ ((6 * c + 1) * m) := (Nat.pow_le_pow_left q' c).trans_lt (by
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right h_loc_14838 (by nlinarith [Nat.mul_le_mul_left c m0']))
    exact_mod_cast this
end finite_scale_index.E7
