import P.TrdegOfIndependentCoordinatePolynomial_M34713
import P.IsTranscendenceBasisSumElim_M96349
import P.ExistsUniformIntegralSpanBound_M20128
import P.PadicComplexValuation_M57056
import P.NormBoundOfValuationCondition_M32737

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.H.E
open Matrix Complex MvPolynomial finite_scale_index.IsHypersurfacePresentation Filter Topology
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial finite_place_sum ClosedProjectiveEmbedding ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1)
open SiegelGeometry.weighted_degree_sequence_condition (Pol_100 complexify_polynomial_1 difference_eq_sum_self_pairings bounded_weighted_family_estimate rename_option_variables complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition IsFractionFieldImage exists_residue_specialization exi_101 reindex_fin_succ_apply)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)
open SiegelGeometry.weighted_degree_sequence_condition.I (GaloisRigidEquations TorusCoordinateRealization is_closed_of_projective_image coordinate_mem_divisor_section_space norm_val_le_pow_mul_pow finite_conjugates_of_integral_tuple eventually_closed_projective_embedding_1 zero_free_polydisc_rename size eval_rename_option_variables)
open SiegelGeometry.holds_for_admissible_forms (BlockNormalFormConditions residue_weighted_subobject)
open SiegelGeometry.scalar_extension_condition_1 (intermediate_field_matrix_condition_4 residue_congr_mul valuation_bound_of_curve_expansion has_value_at_prod place_aeval place_val_zero aeval_mem_of_integral_coeffs)
attribute [local irreducible] PolynomialMethods.A
def graded_family_piece {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (ζ : ℂ) (m n : ℕ) := PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : matrix_growth_condition_1 ∧ complex_valuation_condition C ζ ∧ graded_analytic_condition C => h.1 D C ζ h.2.1 m n h.2.2
def graded_family_evaluation {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (ζ : ℂ) (m n : ℕ) := PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : radius_degree_condition ∧ complex_valuation_condition C ζ ∧ graded_analytic_condition C => h.1 D C ζ h.2.1 m n h.2.2
theorem projective_embedding_of_variable_substitution {σ : Type} (i : σ) {P : Polynomial ℤ} {R : ℕ} (d : P.natDegree ≤ R) (c : ∀ i, |P.coeff i| ≤ R) :
    ClosedProjectiveEmbedding (P.aeval (X i : MvPolynomial σ ℤ)) (2 * R) (2 ^ (2 * R)) := fun t ρ r h => by
  rw [← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le d)]
  refine (norm_sum_le_of_le _ (n := fun _ => R * ρ ^ (2 * R)) fun j m => ?_).trans ?_
  · rw [zsmul_eq_mul, norm_mul, norm_pow, Complex.norm_intCast]
    exact mul_le_mul (by exact_mod_cast c j) ((pow_le_pow_left₀ (norm_nonneg _) (h i) j).trans
      (pow_le_pow_right₀ r (by have := Finset.mem_range.1 m; omega))) (by positivity) (by positivity)
  · have := @Nat.lt_two_pow_self R
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      exact_mod_cast (show (R + 1) * R ≤ 2 ^ (2 * R) by rw [two_mul, pow_add]; exact Nat.mul_le_mul this this.le)) (by positivity)
theorem matrix_unit_pair_card_le (n : ℕ) : Nat.card (Bool → transform_compatible n (ZMod 4))ˣ ≤ ((4 ^ n) ^ n) ^ 2 :=
  (Nat.card_le_card_of_injective _ Units.val_injective).trans_eq (by
    rw [Nat.card_fun, Nat.card_congr Matrix.of.symm, Nat.card_fun, Nat.card_fun]; simp)
theorem lie_word_scalar_extension {valuation_filtration_piece : ℕ} (analytic_condition_of_graded_generators : holds_after_finite_extension.differential_continuity_condition_36) (ub : holds_after_finite_extension.UniformBounds_1) (c0 : SiegelGeometry.holds_for_admissible_forms.uniformized_torsion_subgroup) (coeff_add_2 : holds_after_finite_extension.weierstrass_arithmetic_condition_12) (c2 : holds_after_finite_extension.automorphic_period_and_dual_lattice_laws) (p1 : SiegelGeometry.scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) (matrix_lattice_of_coprime_level : intermediate_field_matrix_condition_4)
    (re : SiegelGeometry.weighted_degree_sequence_condition.intermediate_field_specialization_principle) (exists_polynomial_relations_of_integral : SiegelGeometry.weighted_degree_sequence_condition.embedding_conjugacy_condition) (op : SiegelGeometry.weighted_degree_sequence_condition.intermediate_field_valuation_bound_7) {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {ζ : ℂ} (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : PolynomialMethods.H.FiniteReductionBounds valuation_filtration_piece C ζ) (m n : ℕ) (evr_100 : m ≤ valuation_filtration_piece) (blm_100 : n ≤ valuation_filtration_piece) :
    ∃ c ≤ PolynomialMethods.A 14 valuation_filtration_piece, graded_family_piece C ζ m n c := by
  classical
  have definable_vector_combination := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.derivation_eq_on_transcendence_basis.exi_138
  have dou_100 := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.dou_100
  have q0 : valuation_filtration_piece ≤ valuation_filtration_piece := le_rfl
  have padic_valuation_scale := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.derivation_eq_on_transcendence_basis.sz.1
  choose 𝓔 inverse_matrix_relations decode_assignment using prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.eqn
  obtain ⟨P, scaled_corrections_mem_valuation_subring, BoundedMatrixComparison, projections_preserve_neg_eigenspace, BinaryPolynomial_1⟩ := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.2.2.1
  obtain ⟨nat_matrix_to_real, rational_matrix_to_real_1, R⟩ := PolynomialMethods.H.determinant_equations_of_extension (re m valuation_filtration_piece definable_vector_combination evr_100)
  obtain ⟨c, qc, Eq⟩ := PolynomialMethods.H.determinant_equations_of_extension (exists_polynomial_relations_of_integral n m valuation_filtration_piece definable_vector_combination blm_100 evr_100)
  obtain ⟨k, quadratic_form_eq_neg_trace, hk⟩ : ∃ k ≤ PolynomialMethods.A 1 valuation_filtration_piece, ∀ b ≥ k, ClosedProjectiveEmbedding (P.aeval (.X none : MvPolynomial (Option (Fin (C.r 3))) ℤ)) b (2 ^ b) ∧
      ∀ c₀, ∀ f ∈ 𝓔 c₀, ClosedProjectiveEmbedding f b (2 ^ b) := ⟨2 * valuation_filtration_piece, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination,
    fun b h => ⟨PolynomialMatrix_4.closed_projective_embedding_mono (projective_embedding_of_variable_substitution _ BoundedMatrixComparison projections_preserve_neg_eigenspace) h, fun c₀ f m => PolynomialMatrix_4.closed_projective_embedding_mono (inverse_matrix_relations c₀ f m) (by omega)⟩⟩
  obtain ⟨ch, hc⟩ := analytic_condition_of_graded_generators D
  obtain ⟨a₀, ρ, LocalConjugateCompatibility, IsTerm, compatible_lift_of_unit_eval, h₁, h₂⟩ := hc 3
  generalize eK : Fintype.card (Bool → transform_compatible D.n (ZMod 4))ˣ = K
  have h_loc_12387 : K ≤ PolynomialMethods.A 3 valuation_filtration_piece := (eK ▸ Nat.card_eq_fintype_card.ge.trans (matrix_unit_pair_card_le D.n)).trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  refine ⟨n + 2 + (c + 1) + (m + K + (k + 1) * nat_matrix_to_real), by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination,
    fun L _ _ _ I T ξ x S X Z ev N dt int_109 => ?_⟩
  clear h_loc_12387 quadratic_form_eq_neg_trace qc rational_matrix_to_real_1 padic_valuation_scale q0 evr_100 blm_100 BoundedMatrixComparison
  have deformed_anticommutator := dt.two
  have local_congruence_of_intertwining : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + K + (k + 1) * nat_matrix_to_real) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := coordinate_mem_divisor_section_space dt.mod
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self deformed_anticommutator).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : Fin (C.r 3) → Fin m) f h => R _ L S X _ Z T ξ ev N dt.mod (deformed_anticommutator.trans xl) xl
    (pow_mul X _ nat_matrix_to_real ▸ (local_congruence_of_intertwining (by omega)).trans int_109) _ (zero_free_polydisc_rename (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations⟩ := Eq L T dt.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le deformed_anticommutator fun i => ⟨dt.mod.pos, by simpa using dt.mod.hs i,
      finite_conjugates_of_integral_tuple dt.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have definable_exists_of_reindexing : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have h_loc_15742 := fun Y (h : X ^ (c + 1) ≤ Y) => ((ClosedProjectiveEmbedding.X 0).mul definable_formula_exists_arrays).mono (definable_exists_of_reindexing.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := is_transcendence_basis_sum_elim matrix_lattice_of_coprime_level op dt.mod (Q := Q) (fun φ i => normal_level_polynomial_bound φ i _ (by
    simp [residue_congr_mul φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (P.rootSet_finite ℂ) fun φ => by
      have e : ∀ s : Fin m → ℂ, aeval s (rename (fun o => Option.elim o I.ζ (I.u true))
          (P.aeval (.X none : MvPolynomial _ ℤ))) = P.aeval (s I.ζ) := fun s => by rw [aeval_rename, ← Polynomial.aeval_algHom_apply, aeval_X]; rfl
      have := congrArg (val φ) (R _ _ mixed_anticommutator_eq_scaled_delta ((e S).trans (dt.loc.1 ▸ BinaryPolynomial_1)))
      rw [place_aeval φ a1, e, place_val_zero] at this
      exact Polynomial.mem_rootSet.2 ⟨scaled_corrections_mem_valuation_subring, this⟩
  obtain ⟨T₀, t1, A, -, -, t2⟩ := dt.ty.1
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, -⟩ := ub D ch 3 a₀ ρ LocalConjugateCompatibility IsTerm h₁ h₂ compatible_lift_of_unit_eval _ _ _ three_pos (polynomial_sum_range_bound C) T₀ t1 _
    (Finset.subset_insert I.c₀ T₀) _ (Finset.mem_insert_self _ _)
  have n0 : ∀ p ∈ TorusCoordinateRealization T ξ, eval p.1 (complexify_polynomial_1 (rename_option_variables J)) ≠ 0 → ∀ j, ∏ c ∈ T₀, p.2 (I.u j c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j
    obtain ⟨G, -, e⟩ := dt.div
    rw [h1, eval_rename_option_variables, map_mul, aeval_X, e, residue_congr_mul φ (a1 _) (aeval_mem_of_integral_coeffs _ a1 G)] at h
    have := pow_ne_zero A (left_ne_zero_of_mul (left_ne_zero_of_mul h))
    rw [← valuation_bound_of_curve_expansion φ (a1 _), ← t2 j, residue_congr_mul φ (a1 _) (prod_mem fun _ _ => a1 _), has_value_at_prod φ _ fun _ _ => a1 _] at this
    simpa only [h2] using right_ne_zero_of_mul this
  have om : ∀ y ∈ D.X, C.θ 3 y I.c₀ ≠ 0 → ∀ u, exists_intermediate_field_with_indep_generators (C.θ 3) I.c₀ y = u → ∏ c ∈ T₀, u c ≠ 0 → ∏ c ∈ insert I.c₀ T₀, u c ≠ 0 ∧
      ch.cd y ∈ U.Ω ∧ U.x (ch.cd y) = fun o => o.elim (∏ c ∈ insert I.c₀ T₀, u c)⁻¹ u := by
    rintro y h h0 _ rfl e
    have z : ∀ c ∈ insert I.c₀ T₀, C.θ 3 y c ≠ 0 := (Finset.forall_mem_insert _ _ _).2
      ⟨h0, fun c a => left_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 e c a)⟩
    refine ⟨Finset.prod_ne_zero_iff.2 fun c a => div_ne_zero (z c a) h0, mem_subfield_of_algebraic_sequence.ge ⟨(ch.bij.2 y h).1, ?_⟩, ?_⟩
    · rw [Set.mem_preimage, (ch.bij.2 y h).2.1]; exact ⟨h, Finset.prod_ne_zero_iff.2 z⟩
    refine (congrFun triple_sub_one_mul_eq_zero _).trans ((congrArg _ (ch.bij.2 y h).2.1).trans (funext fun o => o.rec ?_ fun _ => rfl))
    simp only [is_admissible_matrix.holds_for_admissible_forms.coe_div_eq_coeff_div, exists_intermediate_field_with_indep_generators, Option.elim, Finset.prod_div_distrib, Finset.prod_const, inv_div]
  have p0 : (bounded_weighted_family_estimate fun i => val ev (T i), S) ∈ TorusCoordinateRealization T ξ := ⟨ev, rfl, fun i => (dt.mod.eval_eq_quadratic_remainder i).symm⟩
  have p1' : eval (bounded_weighted_family_estimate fun i => val ev (T i)) (complexify_polynomial_1 (rename_option_variables J)) ≠ 0 := fun h => bracket_quadratic_form_le (by
    rw [(mul_eq_zero.1 (dt.mod.indep _ (h_loc_15742 Z ((local_congruence_of_intertwining (by omega)).trans int_109)) ((eval_rename_option_variables _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  let φ : D.norm_kronecker_eq_mul 3 →* transform_compatible D.n (ZMod 4) :=
    ((Int.castRingHom (ZMod 4)).mapMatrix.toMonoidHom.comp (Units.coeHom _)).comp (D.norm_kronecker_eq_mul 3).subtype
  obtain ⟨𝒮, Γ, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups⟩ := germ_hom_power_estimate c0 coeff_add_2 c2 b U u1 u4 (φ.compLeft Bool).toHomUnits eva_104 definable_exists_finite_coefficient_data
    (fun s j o => o.elim (∏ c ∈ insert I.c₀ T₀, s (I.u j c))⁻¹ fun c => s (I.u j c)) (fun p hp h j => by
      have ana_103 : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      obtain ⟨y, h1, h2, h3⟩ := (decode_assignment I.c₀ (fun c => p.2 (I.u j c)) ⟨T₀, t1, n0 p hp.2 h j⟩).1 fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (I.u j) f (y2 _ f hf) (by
          rw [aeval_rename, ← (decode_assignment I.c₀ _ ⟨T₀, t1, n0 _ p0 p1' j⟩).2 ⟨_, (dt.loc.2 j).1, (dt.loc.2 j).2.1,
            (funext (dt.loc.2 j).2.2).symm⟩ f hf, ← dt.loc.1]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [place_aeval φ a1, ← funext h2, place_val_zero, aeval_rename] at this
        rw [← this, ← dt.loc.1, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)
      have := om y h1 h2 _ h3 (n0 p hp.2 h j)
      exact ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => ana_103 _).fun_inv this.1) fun c => ana_103 _,
        _, this.2⟩) (p := (_, fun q => ch.cd (x q.1) q.2, S)) p1' ⟨rfl, p0⟩ fun j => (om _ (dt.loc.2 j).1 (dt.loc.2 j).2.1 _
          (funext (dt.loc.2 j).2.2).symm (n0 _ p0 p1' j)).2
  refine ⟨sq_le_sum_norm_pow_sq ⟨_, _, _, _, a₀, ρ, LocalConjugateCompatibility, IsTerm, _, ch.op.1, h₁, h₂⟩, ⟨fun j v => ch.pt (v.curry j),
    Pi.evalMonoidHom _, fun j v h => ⟨(ch.bij.1 _ (h j)).1, fun γ => (congrArg ch.pt
    ((curry_coordinate_action γ h j).trans ((holds_after_finite_extension.act_on_analytic_coordinates_eq _ (h j)).trans (compatible_lift_of_unit_eval.1 _ _).1))).trans (ch.bij.2 _ (arithmetic_action_mem_of_mem _ (ch.bij.1 _ (h j)).1)).2.1⟩,
    fun j v h => ((ch.B.mulVecLin.toContinuousLinearMap.analyticAt _).comp (analytic_at_curry j v)).congr (((holds_after_finite_extension.TranslatedThresholdFamily.op _).eventually_mem
      h).mono fun w k => (congrArg _ (ch.bij.1 _ (k j)).2.symm).trans (ch.bij.2 _ (ch.bij.1 _ (k j)).1).2.2)⟩, J, 𝒮, Γ,
    ⟨⟨dt.mod.basis, a1⟩, ⟨bracket_quadratic_form_le, size p1 (zero_free_polydisc_rename (h_loc_15742 _ le_rfl) _) (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self deformed_anticommutator).le) (local_congruence_of_intertwining (Nat.le_add_right _ _))), (p1 _ J _ _ definable_formula_exists_arrays).1.trans
        (local_congruence_of_intertwining (by omega))⟩, ⟨lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, fun w => (polynomial_bound_of_joint_filtration w).imp fun _ => And.imp_left fun l => le_trans l (Nat.cast_le.2 ?_), fun γ h j a b => ?_⟩,
      fun p h => ⟨⟨(determinant_bounds_of_local_subgroups p h).1.1.trans dt.loc.1, fun j => ?_⟩, (determinant_bounds_of_local_subgroups p h).1.2⟩, definable_determinant_product_equations⟩, _, g2, rfl,
    funext fun j => (ch.bij.2 _ (dt.loc.2 j).1).2.1, rfl⟩
  · rw [Fintype.card_fin, eK]
    exact (Nat.mul_le_mul_left _ (Nat.lt_pow_self deformed_anticommutator).le).trans ((pow_add X m K).ge.trans (local_congruence_of_intertwining (by omega)))
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 (congrFun₂ ((map_sub (Int.castRingHom (ZMod 4)).mapMatrix _ 1).trans
      (sub_eq_zero.2 ((congrFun (congrArg Units.val (g1 h)) j).trans (map_one _).symm))) a b)
  have := (mem_subfield_of_algebraic_sequence.le ((determinant_bounds_of_local_subgroups p h).2 j).1).2
  exact ⟨this.1, Finset.prod_ne_zero_iff.1 this.2 _ (Finset.mem_insert_self _ _), fun c =>
    congrFun (((determinant_bounds_of_local_subgroups p h).2 j).2.symm.trans (congrFun triple_sub_one_mul_eq_zero _)) (some c)⟩
end finite_scale_index.H.E
namespace finite_scale_index.H.E
open Matrix Complex MvPolynomial finite_scale_index.IsHypersurfacePresentation Filter Topology
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial finite_place_sum ClosedProjectiveEmbedding ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1)
open SiegelGeometry.weighted_degree_sequence_condition (Pol_100 complexify_polynomial_1 difference_eq_sum_self_pairings bounded_weighted_family_estimate rename_option_variables complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition IsFractionFieldImage exists_residue_specialization exi_101 reindex_fin_succ_apply)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)
open SiegelGeometry.weighted_degree_sequence_condition.R (exists_common_power_bound_of_le_pow finite_conjugates_of_integral_tuple eval_eq_zero_of_specialization)
attribute [local irreducible] PolynomialMethods.A
theorem exists_bounded_filtration_index {valuation_filtration_piece : ℕ} (p1 : SiegelGeometry.scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) (h3 : SiegelGeometry.scalar_extension_condition_1.binary_cubic_covariant) (f2 : MatrixSubmoduleGeometry.joint_observable_filtration) {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {ζ : ℂ} (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : PolynomialMethods.H.FiniteReductionBounds valuation_filtration_piece C ζ) (m n : ℕ) (evr_100 : m ≤ valuation_filtration_piece) :
    ∃ c ≤ PolynomialMethods.A 14 valuation_filtration_piece, graded_family_evaluation C ζ m n c := by
  have definable_vector_combination := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.derivation_eq_on_transcendence_basis.exi_138
  have dou_100 := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.dou_100
  obtain ⟨ce, matrix_intertwines_complexification, pairing_bound_of_geometric_decay⟩ := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.pairing_bound_of_geometric_decay
  obtain ⟨c, qc, hC⟩ : ∃ c : ℝ, ⌈|c| * (C.r 3 + 1)⌉₊ ≤ PolynomialMethods.A 2 valuation_filtration_piece ∧ PolynomialMethods.H.graded_polynomial_family_specialization C c := by
    obtain ⟨b, q, h⟩ := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.scaled_det_eq_of_mem_span
    have : C.r 3 ≤ valuation_filtration_piece := le_self_add.trans prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.2.1
    refine ⟨b, (Nat.ceil_le.2 (show _ ≤ ((b * (C.r 3 + 1) : ℕ) : ℝ) by rw [Nat.abs_cast]; norm_cast)).trans ?_, h⟩
    exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
  obtain ⟨e, qq, he⟩ := SiegelGeometry.weighted_degree_sequence_condition.R.exists_uniform_polynomial_exponent m ce (|c| * (C.r 3 + 1))
  refine ⟨e, by
    rw [qq]
    exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination,
    fun L _ _ _ I T ξ S X Z ev N Y J g R 𝒮 Γ MonomialPhaseOperator hX hY IterateGrowthBounds W hW p hp ⟨q, a, q0, bracket_quadratic_form_le, ha⟩ => ?_⟩
  clear qq qc matrix_intertwines_complexification evr_100
  obtain ⟨⟨hz, hr⟩, φ, f1, h_le_1653⟩ := IterateGrowthBounds.homogeneous_system_of_integral_extension p hp
  obtain ⟨hτ, h0, hr⟩ := hr false
  beta_reduce at hτ h0 hr
  generalize R.pt false p.2.1 = x at *
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, reindex_fin_succ_apply]
  have wed_100 : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [SiegelGeometry.scalar_extension_condition_1.residue_congr_mul φ (natCast_mem _ N) (IterateGrowthBounds.bas.2 i), SiegelGeometry.scalar_extension_condition_1.val_nat_cast, h_le_1653]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, le_one_sub_inv_mul⟩ := h3 _ L T MonomialPhaseOperator.basis _ (MonomialPhaseOperator.hs i).1
      have iterate_two_pow_le_ack := eval_eq_zero_of_specialization φ (MonomialPhaseOperator.hs i).matrix_relation_of_mem (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, wed_100] at iterate_two_pow_le_ack
      have := SiegelGeometry.number_field_prime_condition_16.specialized_polynomial_root_bound a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (le_one_sub_inv_mul _ _ (one_le_pow₀ one_le_two) (MonomialPhaseOperator.hs i) k)).1) _ iterate_two_pow_le_ack
      exact ⟨this.1, this.2.trans (a2 ▸ finite_conjugates_of_integral_tuple MonomialPhaseOperator i)⟩
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := SiegelGeometry.number_field_prime_condition_16.eventually_bounded_projective_degree _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast MonomialPhaseOperator.pos.ne')
  have scaled_product_le_scaled_sq : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have combine_arithmetic_bounds : C.GeneratedFunctionAlgebra k x := ⟨hτ, shifted_commutator_sandwich_eq_zero, IntermediateField.adjoin_simple_le_iff.2 (hz ▸ scaled_product_le_scaled_sq _) dou_100.2, fun c c₁ => by
    have := div_mem (scaled_product_le_scaled_sq (I.u false c)) (scaled_product_le_scaled_sq (I.u false c₁))
    rwa [hr c, hr c₁, exists_intermediate_field_with_indep_generators, exists_intermediate_field_with_indep_generators, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : C.arithmetic_point_condition k x (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / C.θ 3 x I.c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← exists_intermediate_field_with_indep_generators, ← hr c, mul_assoc]
    refine ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have sum_mul_map_sub_sum : ∀ x ∈ divisor_section_space_1 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [SiegelGeometry.scalar_extension_condition_1.val_of_cross_mul _ hx, SiegelGeometry.scalar_extension_condition_1.val_of_cross_mul _ hx]; rfl
    have evr_100 := (MonomialPhaseOperator.hs (I.u false c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [sum_mul_map_sub_sum _ (SiegelGeometry.scalar_extension_condition_1.coordinate_mem_generated T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [sum_mul_map_sub_sum _ (MonomialPhaseOperator.hs _).matrix_relation_of_mem, wed_100] at evr_100
    have blm_100 : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (evr_100.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := he X Y _ W hX hY hW (by simpa using mul_106)
  refine ⟨(pairing_bound_of_geometric_decay _ k _ combine_arithmetic_bounds ho).imp fun _ => And.imp_right (·.trans n1), ?_⟩
  obtain ⟨eta_pos, s, s0, hs⟩ := ho
  generalize X + 2 * (X * W) = η at *
  obtain ⟨T₀, t1, t2⟩ := (polynomial_sum_range_bound C).model.exists_bounded_eliminant_of_invariant_family x hτ
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  refine (hC x hτ (C.r 3 * ((Module.finrank ℚ k + 1) * η)) (by positivity) (le_trans ?_ ((Finset.prod_le_prod₀
    (f := fun _ => Real.exp (-((Module.finrank ℚ k + 1) * η))) (fun _ _ => by positivity) fun i b => ?_).trans
      (normalized_product_le_theta_height t1 x s0)))).imp fun γ => And.imp_right fun b => b.trans (le_trans ?_ (power_growth_estimate_of_le_pow.trans
        (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])))
  · rw [Finset.prod_const, ← Real.exp_nat_mul, mul_neg]
    gcongr
    exact card_finset_fin_le T₀
  · rw [add_one_mul, neg_add', Real.exp_sub]
    exact div_le_div₀ (norm_nonneg _) (f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 i b)) eta_pos (hs i).2.1
      (hs i).2.2) (norm_pos_iff.2 (smul_ne_zero s0 ((polynomial_sum_range_bound C).model.ne x hτ)))
      ((pi_norm_le_iff_of_nonneg (Real.exp_pos η).le).2 fun i => (hs i).2.2 (.refl ℂ))
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self c) (by linarith [(C.r 3).cast_nonneg (α := ℝ)]) (by positivity) (abs_nonneg c)
end finite_scale_index.H.E
namespace finite_scale_index.H.E
open Matrix Complex MvPolynomial finite_scale_index.IsHypersurfacePresentation Filter Topology
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial finite_place_sum ClosedProjectiveEmbedding ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1)
open SiegelGeometry.weighted_degree_sequence_condition (Pol_100 complexify_polynomial_1 difference_eq_sum_self_pairings bounded_weighted_family_estimate rename_option_variables complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition IsFractionFieldImage exists_residue_specialization exi_101 reindex_fin_succ_apply exists_finite_matrix_presentation one_analytic_and_order_zero)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)
attribute [local irreducible] PolynomialMethods.A
set_option maxHeartbeats 800000 in
theorem admissible_forms_of_separation : PolynomialMethods.H.number_field_valuation_condition_169 := by
  intro analytic_condition_of_graded_generators ub c0 coeff_add_2 analytic_map_continuity_4 analytic_continuity_24 p1 h3 matrix_lattice_of_coprime_level f2 re exists_polynomial_relations_of_integral op h_arg_12516 h_arg_407 h_arg_14824 differential_data h_arg_8393 h_arg_4945 h_arg_10668 h_arg_3062 h_loc_3168 h_le_6095 h_arg_12863 D C ζ valuation_filtration_piece m n prime_dvd_of_deriv_eq_zero_of_residue_eq_zero evr_100 blm_100
  classical
  have definable_vector_combination := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.derivation_eq_on_transcendence_basis.exi_138
  have dou_100 := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.dou_100
  have pairing_bound_of_geometric_decay : graded_analytic_condition C := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.pairing_bound_of_geometric_decay.imp fun _ h => h.2
  obtain ⟨c1, bracket_quadratic_form_le, h_arg_8865⟩ := lie_word_scalar_extension analytic_condition_of_graded_generators ub c0 coeff_add_2 analytic_map_continuity_4 p1 matrix_lattice_of_coprime_level re exists_polynomial_relations_of_integral op prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m n evr_100 blm_100
  obtain ⟨c2, definable_formula_exists_arrays, h_arg_4838⟩ := exists_bounded_filtration_index p1 h3 f2 prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m n evr_100
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, eva_104, h_arg_12863⟩ := PolynomialMethods.NumberFieldPolynomials_5.image_kernel_factorizations (i := 214) (h_arg_12863 D _ c2 (Fin n) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.derivation_eq_on_transcendence_basis.up (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)) definable_formula_exists_arrays)
  obtain ⟨_, h_arg_12516⟩ := h_arg_12516 D C ζ dou_100 m n pairing_bound_of_geometric_decay
  obtain ⟨_, h_arg_407⟩ := h_arg_407 D C ζ dou_100 m n pairing_bound_of_geometric_decay
  obtain ⟨_, h_arg_14824⟩ := h_arg_14824 D C ζ dou_100 m n pairing_bound_of_geometric_decay
  obtain ⟨_, differential_data⟩ := differential_data D C ζ dou_100 m n pairing_bound_of_geometric_decay
  obtain ⟨_, h_arg_8393⟩ := h_arg_8393 D C ζ dou_100 m n pairing_bound_of_geometric_decay
  refine ⟨(c1 + 1) * curve_point_vanishing_of_fiber_hypotheses + 1 + (c1 + 1) + curve_point_vanishing_of_fiber_hypotheses, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, ?_⟩
  clear bracket_quadratic_form_le definable_formula_exists_arrays eva_104 evr_100 blm_100 analytic_condition_of_graded_generators ub c0 coeff_add_2 analytic_map_continuity_4 p1 h3 matrix_lattice_of_coprime_level f2 re exists_polynomial_relations_of_integral op
  intro L _ _ _ I x S X Z T ξ ev N U N₀ v K hD int_109 eventually_det_norm_controls_sum wed_100 hN
  have log_product_ratio_le_matrix_bound := hD.two
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨g, R, LieBracketRetractConditions, 𝒮, Γ, hC, s, hs, s1, rfl, determinant_product_equations_of_pos⟩ := h_arg_8865 L I T ξ x S X Z ev N hD ((exists_uniform_valuation_bound_of_is_algebraic (by omega)).trans int_109)
  replace hC := auxiliary_polynomial_bounds_mono hC (exists_uniform_valuation_bound_of_is_algebraic (Nat.le_add_right c1 1))
  have h_le_4436 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, eve_101, M, hP, hG⟩ := h_arg_12863 g R (Fin m) (X ^ (c1 + 1) : ℕ) (rename_option_variables LieBracketRetractConditions) 𝒮 Γ (by exact_mod_cast log_product_ratio_le_matrix_bound.trans h_le_4436)
    hC.nd.2.1 ⟨rename (finSuccEquiv n) LieBracketRetractConditions, by simp [rename_option_variables]⟩ hC.local_orbit_comparison.1 hC.local_orbit_comparison.2.1 hC.local_orbit_comparison.2.2.2 hC.local_orbit_comparison.2.2.1
    (h_arg_4838 L I T ξ S X Z ev N _ LieBracketRetractConditions g R 𝒮 Γ hD.mod log_product_ratio_le_matrix_bound h_le_4436 hC)
  have hL := differential_data L I T ξ X _ LieBracketRetractConditions g R 𝒮 Γ r y k β eve_101 M hD.ty hC hP
  have hκ : ∀ i, ∃ κ, (∃ s, 0 < s ∧ rational_growth_condition (fun u => (β i u).2 I.z) s) → I.t → equivariant_family_compatibility I R (β i) κ := fun i => by
    by_cases h : (∃ s, 0 < s ∧ rational_growth_condition (fun u => (β i u).2 I.z) s) ∧ I.t
    · exact (((hL i).2 h.1).1 h.2).imp fun _ a _ _ => a
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  obtain ⟨hb, definable_of_reindexed_polynomials⟩ := hC.bas
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := reindex_fin_succ_apply (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, SiegelGeometry.scalar_extension_condition_1.residue_congr_mul ev (definable_of_reindexed_polynomials _) (SiegelGeometry.scalar_extension_condition_1.aeval_mem_of_integral_coeffs _ definable_of_reindexed_polynomials Q), hD.mod.eval_eq_quadratic_remainder, e, zero_mul]
    exact (hC.local_orbit_comparison.1.mem s hs).1 (by simp [complexify_polynomial_1, rename_option_variables, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.eval_eq_quadratic_remainder, e, SiegelGeometry.scalar_extension_condition_1.place_val_zero])
  have hN' : (N₀ : ℝ) ≤ Real.exp (X ^ (c1 + 1) : ℕ) := by
    have a : (N₀ : ℝ) ≤ 2 ^ (X ^ (c1 + 1)) := by exact_mod_cast hN.trans (Nat.pow_le_pow_right (by norm_num) h_le_4436)
    rw [← mul_one ((X ^ (c1 + 1) : ℕ) : ℝ), Real.exp_nat_mul]
    exact a.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  rcases hG s hs U N₀ v K κ eventually_det_norm_controls_sum wed_100 hN' with eval2_smul_of_is_homogeneous | ⟨ScaleDominates, h_arg_3187, h_arg_12344, hl⟩
  · left
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := eval2_smul_of_is_homogeneous
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨LieBracketRetractConditions, ScaleDominates, hC.nd.1, hC.nd.2.2.trans (exists_uniform_valuation_bound_of_is_algebraic (by omega)), h_arg_3187, (SiegelGeometry.weighted_degree_sequence_condition.scale_le_double_power log_product_ratio_le_matrix_bound h_arg_12344).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun m₀ l Y Λ lp height_one_prime_weight DedekindArithmetic_10 => ?_⟩
  have hF : ∀ i v', (∃ s, 0 < s ∧ rational_growth_condition (fun u => (β i u).2 I.z) s) →
      IsFractionFieldImage K curve_point_vanishing_of_fiber_hypotheses fun γ : Γ => lam R l (pow_100 l v) v' (κ i) (M i) γ I.t := by
    intro i v' h
    cases t : I.t
    · exact (hl l lp height_one_prime_weight i v').2 (((hL i).2 h).2 (by simp [t]))
    refine (hl l lp height_one_prime_weight i v').1 ((hκ i h t).imp fun _ => And.right) fun e => S0 ?_
    obtain ⟨c, a⟩ := (hD.ty.2.1 t).1
    rw [← hD.mod.eval_eq_quadratic_remainder, a, SiegelGeometry.scalar_extension_condition_1.val_sub_1 ev (definable_of_reindexed_polynomials _) (definable_of_reindexed_polynomials _), hD.mod.eval_eq_quadratic_remainder, hD.mod.eval_eq_quadratic_remainder, (hD.loc.2 _).2.2, (hD.loc.2 _).2.2]
    exact sub_eq_zero.2 (congrFun ((congrArg _ e).trans (theta_ratio_invariant _ (hD.loc.2 false).1 (hD.loc.2 false).2.1).2).symm c)
  obtain ⟨u₀, small_range_measure_transfer, graded_family_principle, hO, h_loc_5865⟩ := h_arg_3062 n r y hP.pos hP.ind
  have uH := h_loc_5865.1
  obtain ⟨q₀, hq₀⟩ := analytic_continuity_24 _ _ _ _ 𝒮 Γ hC.local_orbit_comparison.1 hC.local_orbit_comparison.2.1.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, span_prime_eq_under_maximal_ideal, hφ, hσ, admissible_group_condition⟩ := h_arg_407 L I T ξ _ LieBracketRetractConditions g R 𝒮 Γ m₀ l Y Λ hC _ hq₀ small_range_measure_transfer
  obtain ⟨eval_sum_eq_zero_map, e1⟩ := hφ s hs
  have eT : (fun j => val eval_sum_eq_zero_map (T j)) = fun j => val ev (T j) := funext fun j =>
    (reindex_fin_succ_apply (fun j => val eval_sum_eq_zero_map (T j)) j).symm.trans (by rw [← e1.1, s1, reindex_fin_succ_apply])
  haveI := (h_arg_12516 L I T ξ S X Z ev N m₀ l Y Λ G hD.mod log_product_ratio_le_matrix_bound ok).2.1
  have exists_invariant_of_bounded_degree : SiegelGeometry.scalar_extension_condition_1.Over (eval_int_mv_polynomial T) (MvPolynomial.X 0) (graded_family_principle.comap G.j) := fun x => by
    have e : G.j (eval_int_mv_polynomial T x) = eval_int_mv_polynomial (fun i => difference_eq_sum_self_pairings r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (eval_int_mv_polynomial T) = eval_int_mv_polynomial fun i => difference_eq_sum_self_pairings r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun span_prime_eq_under_maximal_ideal.1 (finSuccEquiv n i)
        rw [reindex_fin_succ_apply] at this
        simpa [eval_int_mv_polynomial] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(height_data_reindex (Λ := Λ) (m := m) G.j graded_family_principle).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (difference_eq_sum_self_pairings r y u₀, exists_rational_matrix_polynomials γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.local_orbit_comparison.1.der_100 _ γ.2 _ ((hP.exists_integral_commutator_expansion i).2 u₀ uH)
  choose σ σa h_arg_5305 using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), exists_rational_matrix_polynomials (x * a).1 (β i u₀) = exists_rational_matrix_polynomials x.1 (exists_rational_matrix_polynomials a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((holds_after_finite_extension.analytic_criterion g _).2 a.1 (snd_fst_mem_domain hC ((hP.exists_integral_commutator_expansion i).2 u₀ uH))).2.2.2 x.1).2 rfl
  have eqv : ∀ i i' (a b x : Γ), exists_residue_specialization (G.K T ξ) (σ i a) = exists_residue_specialization (G.K T ξ) (σ i' b) →
      exists_residue_specialization (G.K T ξ) (σ i (x * a)) = exists_residue_specialization (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [specialization_eq_of_relations G T ξ (h_arg_5305 _ _) (h_arg_5305 _ _)] at e ⊢
    rw [mul, mul]
    exact ⟨e.1, fun j => (valuation_refinement_equivariant hC (mem i a) x j).trans ((congrArg _ (e.2 j)).trans (valuation_refinement_equivariant hC (mem i' b) x j).symm)⟩
  let H := (Pi.monoidHom fun j => (Λ.ι.comp (R.ρ j)).comp Γ.subtype).ker
  have h_loc_24484 : ∀ i (a : Γ), ∀ h ∈ H, exists_residue_specialization (G.K T ξ) (σ i (h * a)) = exists_residue_specialization (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [specialization_eq_of_relations G T ξ (h_arg_5305 _ _) (h_arg_5305 _ _)]
    rw [mul]
    exact ⟨rfl, fun j => (valuation_refinement_equivariant hC (mem i a) h j).trans (by rw [show Λ.ι (R.ρ j h) = 1 from congrFun hh j]; rfl)⟩
  obtain ⟨I₀, hI⟩ := exists_finite_matrix_presentation fun ι : G.K T ξ →ₐ[matrix_submodule T] L =>
    ∃ σ : L ≃ₐ[matrix_submodule T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = exists_residue_specialization _ σ
  have hI' : (⋃ i, Set.range fun γ => exists_residue_specialization (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := admissible_group_condition s' h1
      obtain rfl : difference_eq_sum_self_pairings r y u₀ = w := span_prime_eq_under_maximal_ideal.1.trans (by simpa only [SiegelGeometry.scalar_extension_condition_1.alg_equiv_fix_generator] using up.1.symm)
      obtain ⟨β', evr_100, rfl⟩ := hP.intertwining_operator_comparison u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' evr_100
      exact ⟨i, ⟨γ, hγ⟩, (specialization_eq_of_relations G T ξ (h_arg_5305 _ _) up).2 (by rw [e u₀ uH]; exact ⟨rfl, fun _ => rfl⟩)⟩
  obtain ⟨constraint_indicator_product, joint_observable_filtration⟩ := h_arg_4945 n L T hb (G.K T ξ) _ I₀ exists_invariant_of_bounded_degree hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (h_arg_5305 i 1).2.1 I.z
    rw [this]; simpa using x0
  have iterate_diff_tendsto_in_measure : ∀ i, graded_family_principle.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ rational_growth_condition (fun u => (β i u).2 I.z) s := fun i h => by
    have definable_formula_forall_of_reindex := (hL i).1
    obtain ⟨s, -, h2⟩ := h_arg_10668 _ r y _ definable_formula_forall_of_reindex ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (h_loc_5865.2.2 _ _ _ _ (one_analytic_and_order_zero r y).1 definable_formula_forall_of_reindex (one_analytic_and_order_zero r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have prime_field_condition_of_nondegenerate := fun i (γ : Γ) v' (h : graded_family_principle.valuation ((β i u₀).2 I.z) < 1) =>
    h_arg_8393 L I T ξ _ LieBracketRetractConditions g R 𝒮 Γ r y (β i) (eve_101 i) (M i) γ (κ i) u₀ graded_family_principle m₀ l Y Λ (pow_100 l v) v' hC (hP.exists_integral_commutator_expansion i) h_loc_5865 lp
      (hP.eve_101 i).2.2 (hP.exists_universal_support_polynomial i false) (hκ i (iterate_diff_tendsto_in_measure i h))
  refine ⟨G, eval_sum_eq_zero_map, graded_family_principle.comap G.j, { hD with mod := { hD.mod with
      eval_eq_quadratic_remainder := fun i => by rw [← e1.2.1 i, determinant_product_equations_of_pos]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, e1.2.2,
    h_arg_14824 L I T ξ _ S X Z ev N _ LieBracketRetractConditions g R 𝒮 Γ m₀ l Y Λ G hD hC DedekindArithmetic_10 ok, exists_invariant_of_bounded_degree, fun tendsto_coeff_sum_smul s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := constraint_indicator_product (exists_residue_specialization _ s')
    have e : PadicComplexValuation G T ξ (graded_family_principle.comap G.j) (exists_residue_specialization _ s') = PadicComplexValuation G T ξ (graded_family_principle.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := valuation_coordinate_lt_one_iff I G T ξ (graded_family_principle.comap G.j) s' 1 1
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := paired_derivation_identity G T ξ graded_family_principle (h_arg_5305 i γ) 1 1
    rw [e] at a
    exact ((prime_field_condition_of_nondegenerate i γ 1 (b.1.1 (a.1.2 h))).1 tendsto_coeff_sum_smul).imp fun g c => (a.2.1 g).1 ((b.2.1 g).2 c)
  · obtain ⟨B, hB⟩ := exists_finite_matrix_presentation fun ι : G.K T ξ →ₐ[matrix_submodule T] L =>
      (PadicComplexValuation G T ξ (graded_family_principle.comap G.j) ι).valuation (exists_uniform_factorial_threshold G T ξ I.z) < 1 ∧
        int_102 Λ (pow_100 l v) v' (exists_uniform_factorial_threshold G T ξ) (gaussian_twist_jet G T ξ) (PadicComplexValuation G T ξ (graded_family_principle.comap G.j) ι) I.t
    have sat : IsSaturated_1 (graded_family_principle.comap G.j) B := fun ι h ι' h2 => by
      have e : PadicComplexValuation G T ξ (graded_family_principle.comap G.j) ι = PadicComplexValuation G T ξ (graded_family_principle.comap G.j) ι' := ValuationSubring.ext _ _ h2
      rw [hB] at h ⊢
      rwa [← e]
    refine ⟨B, ?_, sat, fun s' h1 h2 => ?_⟩
    · have u := h_le_6095 _ k K curve_point_vanishing_of_fiber_hypotheses (fun i => Set.range fun γ => exists_residue_specialization (G.K T ξ) (σ i γ)) B (fun i i' => ?_) fun i => ?_
      · rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
        have f := joint_observable_filtration B sat
        have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
        refine le_trans (Nat.le_of_mul_le_mul_right ?_ pos) (Nat.mul_le_mul_right _ (by omega : curve_point_vanishing_of_fiber_hypotheses ≤ _))
        calc B.card * K * I₀.card = B.card * I₀.card * K := by ring
          _ = (B ∩ I₀).card * K * Module.finrank (matrix_submodule T) (G.K T ξ) := by rw [f]; ring
          _ ≤ curve_point_vanishing_of_fiber_hypotheses * I₀.card * Module.finrank (matrix_submodule T) (G.K T ξ) := Nat.mul_le_mul_right _ u
          _ = _ := by ring
      · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
        rintro ⟨_, ⟨a, rfl⟩, b, e⟩
        ext ι
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
      · by_cases h : graded_family_principle.valuation ((β i u₀).2 I.z) < 1
        · exact h_loc_3168 Γ _ (fun γ => exists_residue_specialization (G.K T ξ) (σ i γ)) (fun γ => lam R l (pow_100 l v) v' (κ i) (M i) γ I.t) B K curve_point_vanishing_of_fiber_hypotheses H (eqv i i)
            (h_loc_24484 i) (fun a ha => (prime_field_condition_of_nondegenerate i a v' h).2
            ((paired_derivation_identity G T ξ graded_family_principle (h_arg_5305 i a) (pow_100 l v) v').2.2.1 ((hB _).1 ha).2)) (hF i v' (iterate_diff_tendsto_in_measure i h))
        · have : ((B : Set _) ∩ Set.range fun γ => exists_residue_specialization (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((paired_derivation_identity G T ξ graded_family_principle (h_arg_5305 i a) (pow_100 l v) v').1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := valuation_coordinate_lt_one_iff I G T ξ (graded_family_principle.comap G.j) s' (pow_100 l v) v'
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩
end finite_scale_index.H.E
