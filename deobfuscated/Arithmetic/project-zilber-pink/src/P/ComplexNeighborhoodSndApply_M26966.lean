import P.PeriodMapEqOfNormalized_M55184
import P.NaturalScalarFamilyCondition_M31695
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le not_mem_of_residue_relations finite_witness_condition Isr_100 has_normalized_inverse_data Pol_100 complexify_polynomial_1 rename_option_variables bounded_weighted_family_estimate bounded_orbit_condition PolynomialIdentityWitness difference_eq_sum_self_pairings IsFractionFieldImage exists_residue_specialization complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition reindex_fin_succ_apply mem_of_nat_mul_mem)
variable {g r M m n : ℕ}
open SiegelGeometry.weighted_degree_sequence_condition.R (algebraic_independent_iff_monomials_1 tendsto_imaginary_ray tendsto_zero_of_positive_growth drop_nonpos_of_zero_direction eventually_matrix_compatible)

theorem uniform_inverse_bound_on_compact (l : ComplexMatrixIdentities) {K : Set (WittCoordinateLift (g + r))} (h : K ⊆ theta_coordinate_value_pow_four_transform g r) (hK : IsCompact K) : ∃ B, ∀ T ∈ K, has_normalized_inverse_data B (transfer_invariant_valuation_predicate T) := by
  have c1 : ∀ a j, Continuous fun T : WittCoordinateLift (g + r) => stacked_period_matrix T a j := by
    rintro (a | a) j
    exacts [continuous_apply_apply a j, continuous_const]
  have c2 : Continuous (exists_homogeneous_of_bounded_polynomial (g := g) (r := r)) := continuous_matrix (by
    rintro a (j | j)
    · exact c1 a j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [exists_homogeneous_of_bounded_polynomial, fromCols_apply_inr, of_apply, Fin.addCases_left]; exact (c1 _ _).star
      · simp only [exists_homogeneous_of_bounded_polynomial, fromCols_apply_inr, of_apply, Fin.addCases_right]; exact continuous_const)
  have curve_point_vanishing_of_fiber_hypotheses : ContinuousOn (transfer_invariant_valuation_predicate (g := g) (r := r)) K := fun T hT => ((c2.continuousAt.mul continuousAt_const).mul
    (ContinuousAt.comp (f := exists_homogeneous_of_bounded_polynomial) (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (l.analytic_matrix_condition_20 g r T (h hT)).1)) c2.continuousAt)).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (E := power_series_order_ideal (g + r) → power_series_order_ideal (g + r) → ℂ) (f := fun T => transfer_invariant_valuation_predicate T) curve_point_vanishing_of_fiber_hypotheses
  exact ⟨B, fun T hT i j => ((norm_le_pi_norm (transfer_invariant_valuation_predicate T i) j).trans
    (norm_le_pi_norm (G := fun _ => power_series_order_ideal (g + r) → ℂ) (transfer_invariant_valuation_predicate T) i)).trans (hB T hT)⟩
theorem finite_witness_curve_estimate (local_section_compatible : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯) (hq : ∀ U, U ∈ 𝒯 ↔ finite_witness_condition U)
    {U : Finset (is_admissible_complex_matrix g r M)} (hU : admissible_matrix_set_condition U) {c₀ : FiniteRelationWitnesses g M} {β : ℂ → WittCoordinateLift (g + r)} {B : ℝ}
    (h : ∀ᶠ t : ℝ in atTop, β (t * I) ∈ theta_coordinate_value_pow_four_transform g r ∧ (∀ c, ‖F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) (β (t * I)) c‖ ≤ B) ∧
      ∃ x : ℂ, ‖x‖ ≤ B ∧ x * ∏ c ∈ U, F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) (β (t * I)) c = 1) : period_curve_condition β := by
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := combine_algebra_blocks.proper (closedBall 0 B ∩ {x | 1 ≤ B * ‖∏ c ∈ U, x c‖})
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))) fun x hx => by
      have : ∀ c ∈ U, x c ≠ 0 := Finset.prod_ne_zero_iff.1 fun e => by
        have := hx.2
        rw [Set.mem_setOf_eq, e, norm_zero, mul_zero] at this
        linarith
      obtain ⟨⟨U₀, u1, mem_subfield_of_algebraic_sequence⟩, triple_sub_one_mul_eq_zero⟩ := hU
      exact ⟨⟨U₀, (hq _).2 u1, Finset.prod_ne_zero_iff.2 fun c hc => this _ (mem_subfield_of_algebraic_sequence c hc)⟩,
        fun o => (triple_sub_one_mul_eq_zero o).imp fun c hc => this _ hc⟩
  obtain ⟨B', hB⟩ := uniform_inverse_bound_on_compact l shifted_commutator_sandwich_eq_zero mul_106
  refine ⟨B', (h.mono fun t ⟨h1, h2, x, h3, h4⟩ => ?_).frequently⟩
  have e : (is_admissible_matrix.co M (β (t * I)) (none, c₀))⁻¹ • is_admissible_matrix.co M (β (t * I)) = F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) (β (t * I)) :=
    funext fun c => (div_eq_inv_mul _ _).symm
  obtain ⟨γ, g1, T', g2, lift_compatibility_of_intertwining⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ h1 (is_admissible_matrix.co M (β (t * I)) (none, c₀))⁻¹ (by
    rw [e]
    exact ⟨mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h3)).2 h2), by
      rw [Set.mem_setOf_eq, ← norm_one (α := ℂ), ← h4, norm_mul]
      exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)⟩)
  refine ⟨γ⁻¹, admissible_inv l (germ_computable_of_mem l g1), ?_⟩
  rw [lift_compatibility_of_intertwining, inverse_action_action local_section_compatible l (germ_computable_of_mem l g1) (shifted_commutator_sandwich_eq_zero g2)]
  exact hB _ g2
theorem tendsto_witness_at_imaginary_infinity (evr_100 : vector_submodule_of_matrix) {β : ℂ → WittCoordinateLift (g + r)} {b : WittCoordinateLift (g + r)} (h : witt_curve_condition β b) (y : power_series_order_ideal (g + r) → ℚ) :
    Tendsto (fun t : ℝ => exists_bounded_rational_witness (β (t * I)) y) atTop (𝓝 (exists_bounded_rational_witness b y)) :=
  (((evr_100 g r).1 _ h.1).2.2.1 y).continuousAt.tendsto.comp h.2
theorem hypersurface_function_comparison (evr_100 : vector_submodule_of_matrix) {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯) {c₀ : FiniteRelationWitnesses g M} {β : ℂ → WittCoordinateLift (g + r)}
    {b : WittCoordinateLift (g + r)} (hb : witt_curve_condition β b) {x : ℝ → is_admissible_complex_matrix g r M → ℂ} {a : is_admissible_complex_matrix g r M → ℂ}
    (hx : ∀ c, Tendsto (fun t => x t c) atTop (𝓝 (a c))) (h : ∀ᶠ t : ℝ in atTop, is_admissible_matrix.co M (β (t * I)) (none, c₀) ≠ 0 ∧
      ∀ c, x t c = F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) (β (t * I)) c) :
    is_admissible_matrix.co M b (none, c₀) ≠ 0 ∧ ∀ c, is_admissible_matrix.co M b c = is_admissible_matrix.co M b (none, c₀) * a c := by
  have h1 : ∀ c, is_admissible_matrix.co M b c = is_admissible_matrix.co M b (none, c₀) * a c := fun c =>
    tendsto_nhds_unique_of_eventuallyEq (tendsto_witness_at_imaginary_infinity evr_100 hb _) ((tendsto_witness_at_imaginary_infinity evr_100 hb _).mul (hx c)) (h.mono fun t ht => by
      change is_admissible_matrix.co M _ c = is_admissible_matrix.co M _ (none, c₀) * x t c
      rw [ht.2, F.exists_intermediate_field_with_indep_generators, mul_div_cancel₀ _ ht.1])
  refine ⟨fun h0 => ?_, h1⟩
  obtain ⟨c, hc⟩ := (combine_algebra_blocks.off _ hb.1).2 none
  exact hc (by rw [h1, h0, zero_mul])
theorem homogeneous_elimination_comparison_1 (local_section_compatible : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (h_le_83 : 64 ∣ M) {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯) {T T' : WittCoordinateLift (g + r)}
    (h : T ∈ theta_coordinate_value_pow_four_transform g r) (h' : T' ∈ theta_coordinate_value_pow_four_transform g r) (e : HomogeneousEliminationData (is_admissible_matrix.co M T) (is_admissible_matrix.co M T')) : ∃ κ, RationalBoxApproximation M κ ∧ T' = arithmeticAction_1 κ.1 T := by
  obtain ⟨γ, hγ, e⟩ := combine_algebra_blocks.sep _ h _ h' e
  have d : 32 ∣ 2 * M := Dvd.dvd.mul_left (Dvd.dvd.trans (by norm_num) h_le_83) 2
  rcases (combine_algebra_blocks.symplectic_phase_eq γ hγ).1 with c | ⟨rfl, c⟩
  · exact ⟨γ, ⟨hγ, number_field_prime_condition_16.ConjugatePeriodLattice.integral_condition_of_dvd c d⟩, e⟩
  let ε : GermExpressionBound (g + 0) := ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩
  have q : exists_derivation_over_algebraic_extension ε.1 = -1 := by ext i j; simp [ε, exists_derivation_over_algebraic_extension, one_apply]
  have a : ∀ x, arithmeticAction_1 ε.1 x = x := fun x => by rw [(local_section_compatible.f.matrix_nondegenerate _).1, q]; exact ((local_section_compatible.f.matrix_nondegenerate _).2.2.1 x).2
  have i : laurent_series_compatible ε := fun j => j.elim0
  refine ⟨γ * ε, ⟨mul_mem hγ ((combine_algebra_blocks.mem ε).2 ⟨i, fun x _ => ⟨1, one_ne_zero, by rw [a, one_smul]⟩⟩), ?_⟩,
    by rw [matrix_mul_action_eq_comp_apply local_section_compatible l i (germ_computable_of_mem l hγ) h, a, e]⟩
  have : algebraic_descent_of_valuation_tests (γ * ε).1 = -algebraic_descent_of_valuation_tests γ.1 := by rw [Submonoid.coe_mul, show ε.1 = -1 from rfl, mul_neg, mul_one]; rfl
  rw [this]
  exact number_field_prime_condition_16.conjugate_period_lattice_iff_local.2 (by rw [map_neg, number_field_prime_condition_16.conjugate_period_lattice_iff_local.1 (number_field_prime_condition_16.ConjugatePeriodLattice.integral_condition_of_dvd c d), map_neg, neg_neg])

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : ExtendedLieSubalgebraData g r M m} {c₀ : FiniteRelationWitnesses g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
  {c Y : ℕ} {LieBracketRetractConditions : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (GermExpressionBound (configuration_permutation_subgroup g r))}
  {ρ : Bool → Γ →* GermExpressionBound (g + r)} {C' X Z N : ℕ} {t : coordinate_transform_condition g r M} {S : Fin m → ℂ} {ev : divisor_section_space_1 T →+* ℂ} {s : ℝ} {y : Fin n → ℂ}
  {β : ℂ → EquivariantFiltrationFamily (configuration_permutation_subgroup g r) (Fin m)}
theorem complex_neighborhood_snd_apply (D : IsHypersurfacePresentation I C' t S X Z T ξ ev N) (C : ExtendedAuxiliaryPolynomialBounds I c₀ T ξ c Y LieBracketRetractConditions 𝒮 Γ ρ) (B : PolynomialIdentityWitness 𝒮 s y β) (i : Fin m) :
    complex_neighborhood_condition s y fun u => (β u).2 i :=
  algebraic_independent_iff_monomials_1.2 ⟨fun u hu => analyticAt_pi_iff.1 (analyticAt_snd.comp (B.1 u hu)) i, fun u hu => (exists_divisor_section_obstruction D C (B.2 u hu)).2.1 i⟩
theorem exists_polynomial_identity_parameter (evr_100 : vector_submodule_of_matrix) (pu : SiegelGeometry.weighted_degree_sequence_condition.valued_intermediate_field_condition_1) {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯) (D : IsHypersurfacePresentation I C' t S X Z T ξ ev N)
    (C : ExtendedAuxiliaryPolynomialBounds I c₀ T ξ c Y LieBracketRetractConditions 𝒮 Γ ρ) (B : PolynomialIdentityWitness 𝒮 s y β) : ∃ a : Fin m → ℂ,
    (∀ i, Tendsto (fun x : ℝ => (β (x * Complex.I)).2 i) atTop (𝓝 (a i))) ∧ ∀ j b, witt_curve_condition (fun u => affine_row_derivative j (β u).1) b →
      is_admissible_matrix.co M b (none, c₀) ≠ 0 ∧ ∀ k, is_admissible_matrix.co M b k = is_admissible_matrix.co M b (none, c₀) * a (cond j (I.u' k) (I.u k)) := by
  choose a ha using fun j => tendsto_imaginary_ray pu (complex_neighborhood_snd_apply D C B j)
  exact ⟨a, ha, fun j b hb => hypersurface_function_comparison evr_100 combine_algebra_blocks hb (fun k => ha _)
    ((drop_nonpos_of_zero_direction.eventually eventually_matrix_compatible).mono fun x hx => (frame_representative_eq C j (B.2 _ hx)).2)⟩
end

theorem field_finite_condition (local_section_compatible : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (evr_100 : vector_submodule_of_matrix) (hM : admissible_weight) (pu : SiegelGeometry.weighted_degree_sequence_condition.valued_intermediate_field_condition_1) : branch_neighborhood_and_monodromy := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C' t S X Z T ξ ev N c Y LieBracketRetractConditions 𝒮 Γ ρ s y k β eve_101 R D C P i
  refine ⟨complex_neighborhood_snd_apply D C (P.exists_integral_commutator_expansion i), fun ⟨q, hq, hz⟩ => ?_⟩
  obtain ⟨c', 𝒯, g_of_lefschetz_and_symmetric_operators, hT⟩ := lw.2.1 g (.inl rfl)
  have combine_algebra_blocks := hM g r M c' 𝒯 g_of_lefschetz_and_symmetric_operators
  obtain ⟨a, ha, lc⟩ := exists_polynomial_identity_parameter evr_100 pu combine_algebra_blocks D C (P.exists_integral_commutator_expansion i)
  have z0 : a I.z = 0 := tendsto_nhds_unique (ha _) (tendsto_zero_of_positive_growth hz hq)
  have pt : ∀ᶠ x : ℝ in atTop, (difference_eq_sum_self_pairings s y (x * Complex.I), β i (x * Complex.I)) ∈ 𝒮 :=
    (drop_nonpos_of_zero_direction.eventually eventually_matrix_compatible).mono fun x hx => (P.exists_integral_commutator_expansion i).2 _ hx
  have ty : ∀ᶠ x : ℝ in atTop, Is I C' X (β i (x * Complex.I)).2 t := pt.mono fun x hx => (exists_divisor_section_obstruction D C hx).1
  rcases t with ⟨U, c₁⟩ | ⟨Z₀, o, c₁⟩
  · have norm_sq_mul_pow_le_sum_of_squares : ∀ᶠ x : ℝ in atTop, ∀ j, ‖(β i (x * Complex.I)).2 j‖ ≤ ‖a‖ + 1 :=
      (((tendsto_pi_nhds.2 ha).norm).eventually_le_const (lt_add_one ‖a‖)).mono fun x hx j =>
        (norm_le_pi_norm _ j).trans hx
    have ex : ∀ j, ∃ b, witt_curve_condition (fun u => affine_row_derivative j (β i u).1) b := fun j => (P.lim i j).1 (finite_witness_curve_estimate local_section_compatible l combine_algebra_blocks hT D.ty.1 (c₀ := c₀)
      (((pt.and ty).and norm_sq_mul_pow_le_sum_of_squares).mono fun x ⟨⟨p, q⟩, w⟩ => by
        obtain ⟨p1, -, projection_eq_of_bracket_eq_zero⟩ := frame_representative_eq C j p
        refine ⟨p1, fun c => (congrArg norm (projection_eq_of_bracket_eq_zero c)).symm.trans_le (w _), _, w (cond j I.χ' I.χ),
          (congrArg _ (Finset.prod_congr rfl fun c _ => (projection_eq_of_bracket_eq_zero c).symm)).trans ?_⟩
        cases j
        exacts [q.2.1, q.2.2.1]))
    obtain ⟨b, hb⟩ := ex false
    obtain ⟨b', hb'⟩ := ex true
    obtain ⟨e1, e2⟩ := lc _ b hb
    obtain ⟨f1, f2⟩ := lc _ b' hb'
    have spe_100 : ∀ c, a (I.u c) = a (I.u' c) := fun c => by
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).sub (ha (I.u' c))) ((ha I.z).mul (ha (I.ρ c)))
        (ty.mono fun x hx => hx.2.2.2.2 c)
      rwa [z0, zero_mul, sub_eq_zero] at this
    obtain ⟨κ, shifted_commutator_sandwich_eq_zero, mul_106⟩ := homogeneous_elimination_comparison_1 local_section_compatible l lw.1 combine_algebra_blocks hb.1 hb'.1 ⟨_, div_ne_zero f1 e1, funext fun c => by
      rw [Pi.smul_apply, smul_eq_mul, e2 c, f2 c, cond_false, cond_true, spe_100, ← mul_assoc, div_mul_cancel₀ _ e1]⟩
    exact ⟨κ, shifted_commutator_sandwich_eq_zero, b, hb, mul_106 ▸ hb'⟩
  · refine ⟨1, fun h1 => ?_⟩
    obtain ⟨b, hb, tb⟩ := (P.lim i true).2 h1
    obtain ⟨-, def_101, -, -, -, -, -, -, ⟨b₀, hb₀⟩, -⟩ := D.ty
    obtain ⟨U, u1, mem_subfield_of_algebraic_sequence⟩ := g_of_lefschetz_and_symmetric_operators.base.exists_bounded_eliminant_of_invariant_family b hb
    obtain ⟨c, triple_sub_one_mul_eq_zero, u4⟩ := ((hT U).1 u1).2 b₀
    have e0 : a (I.u (none, c)) = 0 := by
      by_cases int_109 : (none, c) ∈ Z₀
      · exact tendsto_nhds_unique_of_eventuallyEq (ha _) tendsto_const_nhds (ty.mono fun x hx => hx.2.2.2.2.2.1 _ int_109)
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u (none, c))).pow (o (none, c₁)))
        (((ha I.z).pow (o (none, c))).mul (ha (I.ρ (none, c)))) (ty.mono fun x hx => (hx.2.2.2.2.2.2.1 _ int_109).1)
      rwa [z0, zero_pow ((hb₀ c u4).resolve_left int_109).ne', zero_mul, pow_eq_zero_iff def_101.ne'] at this
    have padic_value_prime_zpow : ∀ c, Tendsto (fun x : ℝ => number_field_evaluation_estimate M (local_component_lifting (affine_row_derivative true (β i (x * Complex.I)).1)) c) atTop (𝓝 (number_field_evaluation_estimate M b c)) := fun c =>
      ((g_of_lefschetz_and_symmetric_operators.base.integral_of_derivation_valuation_bounds c).continuousOn b hb).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨tb, pt.mono fun x hx => (frame_representative_eq C true hx).1.2⟩)
    have := tendsto_nhds_unique_of_eventuallyEq (padic_value_prime_zpow c) ((padic_value_prime_zpow c₀).mul (ha (I.u (none, c)))) ((pt.and ty).mono fun x hx => by
      obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := frame_representative_eq C true hx.1
      have e := fun c => (((evr_100 g r).1 _ p1).2.2.2 M (none, c)).2
      change number_field_evaluation_estimate M _ c = number_field_evaluation_estimate M _ c₀ * _
      rw [← hx.2.2.2.2.2.1, show (β i (x * Complex.I)).2 (I.u' (none, c)) = _ from projection_eq_of_bracket_eq_zero _, ← e c, ← e c₀, F.exists_intermediate_field_with_indep_generators,
        mul_div_cancel₀ _ p2])
    rw [e0, mul_zero] at this
    exact Finset.prod_ne_zero_iff.1 mem_subfield_of_algebraic_sequence c triple_sub_one_mul_eq_zero this
end is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
