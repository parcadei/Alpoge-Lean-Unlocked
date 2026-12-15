import P.PolynomialSumRangeBound_M54956
import P.AffineLieMorphism_M67762
import P.IsTranscendenceBasisSumElim_M96093

set_option autoImplicit false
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

theorem is_transcendence_basis_sum_elim {L : Type} [Field L] [CharZero L] [IsAlgClosed L] {m n X Z N : ℕ} {S : Fin m → ℂ} {T : Fin (n + 1) → L}
    {ξ : Fin m → L} {ev : divisor_section_space_1 T →+* ℂ} (matrix_lattice_of_coprime_level : intermediate_field_matrix_condition_4) (op : SiegelGeometry.weighted_degree_sequence_condition.intermediate_field_valuation_bound_7) (h : ProjectiveImageCriterion S X Z T ξ ev N) {Q : BlockNormalFormConditions (Option (Fin n)) (Fin m)}
    (hQ : ∀ (φ : divisor_section_space_1 T →+* ℂ) k, residue_weighted_subobject (Q.P k) (bounded_weighted_family_estimate fun i => val φ (T i)) (val φ (ξ k)) = 0) {i} {F : Set ℂ} (hF : F.Finite)
    (hi : ∀ φ : divisor_section_space_1 T →+* ℂ, val φ (ξ i) ∈ F) : GaloisRigidEquations Q ({x | x.2 i = S i} ∩ TorusCoordinateRealization T ξ) := by
  classical
  have a1 := coordinate_mem_divisor_section_space h
  refine ⟨(isClosed_eq (by fun_prop) continuous_const).inter (is_closed_of_projective_image matrix_lattice_of_coprime_level h), ?_, ?_, fun w₀ =>
    ⟨_, isCompact_closedBall 0 (2 ^ X * (‖w₀‖ + 1) ^ X), mem_of_superset (Metric.closedBall_mem_nhds w₀
      one_pos) ?_⟩⟩
  · rintro p ⟨-, φ, h1, h2⟩ k
    rw [h1, h2, hQ]
  · rintro ⟨w, s⟩ ⟨h0, φ, rfl, h2⟩ W hW
    obtain rfl : s = _ := funext h2
    filter_upwards [((by fun_prop : Continuous fun (w : Option (Fin n) → ℂ) k => w (finSuccEquiv n k)).tendsto'
      _ _ (by simp [bounded_weighted_family_estimate])).eventually (op _ _ L T h.basis ξ φ a1 _ (inter_mem hW
        ((continuous_apply i).continuousAt.preimage_mem_nhds ((hF.diff (t := {S i})).isClosed.isOpen_compl.mem_nhds
          fun h => h.2 h0))))]
      with w ⟨ψ, p1, p2, projection_eq_of_bracket_eq_zero⟩
    exact ⟨_, p2, by_contra fun h => projection_eq_of_bracket_eq_zero ⟨hi ψ, h⟩, ψ, funext fun o => by simp [bounded_weighted_family_estimate, p1], fun _ => rfl⟩
  · rintro w hw s ⟨-, φ, h1, h2⟩
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
      (congrArg norm (h2 k)).trans_le (norm_val_le_pow_mul_pow h φ (le_add_of_nonneg_left (norm_nonneg _))
        (fun l => le_trans ?_ (norm_le_of_mem_closedBall hw)) k))
    simpa [show w = _ from h1, bounded_weighted_family_estimate] using norm_le_pi_norm w (finSuccEquiv n l)

theorem local_orbit_comparison (analytic_condition_of_graded_generators : holds_after_finite_extension.differential_continuity_condition_36) (ub : holds_after_finite_extension.UniformBounds_1) (c0 : SiegelGeometry.holds_for_admissible_forms.uniformized_torsion_subgroup) (coeff_add_2 : holds_after_finite_extension.weierstrass_arithmetic_condition_12) (c2 : holds_after_finite_extension.automorphic_period_and_dual_lattice_laws) (p1 : SiegelGeometry.scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) (matrix_lattice_of_coprime_level : intermediate_field_matrix_condition_4) (eqn : finite_equations_for_tangent_minor_image)
    (re : SiegelGeometry.weighted_degree_sequence_condition.siegel_family_number_field_valuation_condition) (exists_polynomial_relations_of_integral : SiegelGeometry.weighted_degree_sequence_condition.valuation_restriction_neighborhood_condition) (op : SiegelGeometry.weighted_degree_sequence_condition.intermediate_field_valuation_bound_7) : matrix_growth_condition_1 := fun D C ζ dou_100 m n _ => by
  classical
  choose 𝓔 decode_assignment using eqn D C ζ dou_100
  obtain ⟨P, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1⟩ := dou_100.1
  obtain ⟨nat_matrix_to_real, R⟩ := re m
  obtain ⟨c, Eq⟩ := exists_polynomial_relations_of_integral n m
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((eventually_closed_projective_embedding_1 (P.aeval (.X (none : Option (Fin (C.r 3)))))).and
    (eventually_all.2 fun c₀ => (𝓔 c₀).eventually_all.2 fun f _ => eventually_closed_projective_embedding_1 f))
  obtain ⟨ch, hc⟩ := analytic_condition_of_graded_generators D
  obtain ⟨a₀, ρ, LocalConjugateCompatibility, IsTerm, compatible_lift_of_unit_eval, h₁, h₂⟩ := hc 3
  generalize eK : Fintype.card (Bool → transform_compatible D.n (ZMod 4))ˣ = K
  refine ⟨n + 2 + (c + 1) + (m + K + (k + 1) * nat_matrix_to_real), fun L _ _ _ I T ξ x S X Z ev N dt int_109 => ?_⟩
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
      exact scaled_corrections_mem_valuation_subring.mem_rootSet.2 this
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
