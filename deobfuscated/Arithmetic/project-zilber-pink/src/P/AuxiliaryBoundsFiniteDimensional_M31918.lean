import P.PeriodMapEqOfNormalized_M55184
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le not_mem_of_residue_relations finite_witness_condition Isr_100 has_normalized_inverse_data Pol_100 complexify_polynomial_1 rename_option_variables bounded_weighted_family_estimate bounded_orbit_condition PolynomialIdentityWitness difference_eq_sum_self_pairings IsFractionFieldImage exists_residue_specialization complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition reindex_fin_succ_apply mem_of_nat_mul_mem)
variable {g r M m n : ℕ}

theorem admissible_transform_of_nonzero (hA : coefficient_transformation_condition) (lw : Lw g M) {c₀ : FiniteRelationWitnesses g M} {γ : GermExpressionBound (g + r)} (hγ : RationalBoxApproximation M γ) {l : ℕ} (hl : 0 < l)
    {T T' : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) (h0 : is_admissible_matrix.co M T (none, c₀) ≠ 0) (h' : T' ∈ theta_coordinate_value_pow_four_transform g r)
    (h_loc_23187 : is_admissible_matrix.co M T' (none, c₀) ≠ 0) (e : ∀ a, PolarizedPeriodData l a → lattice_span_locus_mono l c₀ T a = lattice_span_locus_mono l c₀ T' a) (b : IntegralLieBracketBasis (g + r)) (hb : PolarizedPeriodData l b) :
    lattice_span_locus_mono l c₀ (arithmeticAction_1 γ.1 T) b = lattice_span_locus_mono l c₀ (arithmeticAction_1 γ.1 T') b := by
  obtain ⟨-, -, k, hk⟩ := hA g r M lw c₀ γ hγ.1 fun a b => dvd_trans (by norm_num) (hγ.2 a b)
  have e0 : γ.1 *ᵥ ((γ⁻¹).1 *ᵥ b) = b := by
    rw [mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec]
  have a1 := (hk T h h0 l hl).1 ((γ⁻¹).1 *ᵥ b)
  have a2 := (hk T' h' h_loc_23187 l hl).1 ((γ⁻¹).1 *ᵥ b)
  rw [e _ ((polarized_mul_vec_iff hA lw hγ).1 (by rwa [e0])), a2, e0] at a1
  exact (mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) a1).symm

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : ExtendedLieSubalgebraData g r M m} {c₀ : FiniteRelationWitnesses g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
  {c Y : ℕ} {LieBracketRetractConditions : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (GermExpressionBound (configuration_permutation_subgroup g r))}
  {ρ : Bool → Γ →* GermExpressionBound (g + r)} {G : PlaneCurveParametrizationData g r 𝕃} {l k : ℕ} {w : Option (Fin n) → ℂ} {q : Fin k → EquivariantFiltrationFamily (configuration_permutation_subgroup g r) (Fin m)}
  {σ : Fin k → Γ → 𝕃 ≃ₐ[matrix_submodule T] 𝕃}
theorem auxiliary_bounds_finite_dimensional (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (scaled_det_eq_of_mem_span : analytic_continuation_condition_4) (hA : coefficient_transformation_condition) (h_loc_3168 : SiegelGeometry.weighted_degree_sequence_condition.group_image_intersection_density_bound) (h_le_6095 : SiegelGeometry.weighted_degree_sequence_condition.density_bound_on_disjoint_union) (lw : Lw g M)
    (C : ExtendedAuxiliaryPolynomialBounds I c₀ T ξ c Y LieBracketRetractConditions 𝒮 Γ ρ) (hl : 0 < l) [FiniteDimensional (matrix_submodule T) (G.K l T ξ)] (hq : ∀ i, (w, q i) ∈ 𝒮)
    (eigenvalue_valuation_eq_of_integral_left_mul : ∀ i γ, NormalizedMultiplicativeWeight G c₀ ξ l (σ i γ) (exists_rational_matrix_polynomials γ.1 (q i))) (B : Set (G.K l T ξ →ₐ[matrix_submodule T] 𝕃)) {K c' : ℕ}
    (hB : ∀ i, IsFractionFieldImage K c' fun γ => exists_residue_specialization (G.K l T ξ) (σ i γ) ∈ B) :
    (B ∩ ⋃ i, Set.range fun γ => exists_residue_specialization (G.K l T ξ) (σ i γ)).ncard * K ≤
      c' * (⋃ i, Set.range fun γ => exists_residue_specialization (G.K l T ξ) (σ i γ)).ncard := by
  have M0 := level_pos lw
  have mem : ∀ i (γ : Γ), (w, exists_rational_matrix_polynomials γ.1 (q i)) ∈ 𝒮 := fun i γ => C.commuting_span_involution_bound.local_orbit_comparison.der_100 _ γ.2 _ (hq i)
  have mul : ∀ i (x a : Γ) j, affine_row_derivative j (exists_rational_matrix_polynomials (x * a).1 (q i)).1 = arithmeticAction_1 (ρ j x).1 (affine_row_derivative j (exists_rational_matrix_polynomials a.1 (q i)).1) := fun i x a j =>
    (congrArg (fun y : EquivariantFiltrationFamily (configuration_permutation_subgroup g r) (Fin m) => affine_row_derivative j y.1) (action_mul_apply h_le_2310 C x a (hq i))).trans (affine_derivative_equivariant h_le_2310 scaled_det_eq_of_mem_span C x (mem i a) j)
  have eqv : ∀ i i' (a b x : Γ), exists_residue_specialization (G.K l T ξ) (σ i a) = exists_residue_specialization (G.K l T ξ) (σ i' b) →
      exists_residue_specialization (G.K l T ξ) (σ i (x * a)) = exists_residue_specialization (G.K l T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [period_map_eq_of_normalized (eigenvalue_valuation_eq_of_integral_left_mul _ _) (eigenvalue_valuation_eq_of_integral_left_mul _ _)] at e ⊢
    refine ⟨e.1, fun j y hy => ?_⟩
    rw [mul, mul]
    exact admissible_transform_of_nonzero hA lw (C.st j x) hl (frame_representative_eq C j (mem i a)).1 (frame_representative_eq C j (mem i a)).2.1 (frame_representative_eq C j (mem i' b)).1
      (frame_representative_eq C j (mem i' b)).2.1 (e.2 j) y hy
  obtain ⟨H, H1, H2, binary_cubic_covariant⟩ := SiegelGeometry.weighted_degree_sequence_condition.exists_normal_finite_index_congruence_subgroup ρ (32 * l ^ 2 * M ^ 2) (by positivity)
  refine h_le_6095 _ k K c' (fun i => Set.range fun γ => exists_residue_specialization (G.K l T ξ) (σ i γ)) B (fun i i' => ?_) fun i =>
    h_loc_3168 Γ _ (fun γ => exists_residue_specialization (G.K l T ξ) (σ i γ)) _ B K c' H (eqv i i) (fun a h hh => ?_) (fun _ h => h) (hB i)
  · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
    rintro ⟨_, ⟨a, rfl⟩, b, e⟩
    ext ι
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
  · refine (period_map_eq_of_normalized (eigenvalue_valuation_eq_of_integral_left_mul _ _) (eigenvalue_valuation_eq_of_integral_left_mul _ _)).2 ⟨rfl, fun j y _ => ?_⟩
    obtain ⟨-, -, _, a1⟩ := hA g r M lw c₀ _ (C.st j h).1 (representation_congruent_one C j h)
    rw [mul]
    exact congrFun ((a1 _ (frame_representative_eq C j (mem i a)).1 (frame_representative_eq C j (mem i a)).2.1 l hl).2 (binary_cubic_covariant h hh j)) y
end

set_option maxHeartbeats 800000 in
theorem valuation_of_differential_extension (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (scaled_det_eq_of_mem_span : analytic_continuation_condition_4) (analytic_continuity_24 : holds_for_admissible_forms.differential_extension_condition_2) : number_field_valuation_condition_143 := by
  intro h_arg_12863 h_arg_8865 h_arg_9249 h_arg_14824 h_arg_407 differential_data h_arg_8393 hA h_arg_4945 h_arg_10668 h_arg_3062 h_loc_3168 h_le_6095 g r M m n lw
  classical
  have M0 := level_pos lw
  obtain ⟨C', c1, h_arg_8865⟩ := h_arg_8865 g r M m n lw
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, h_arg_12863⟩ := h_arg_12863 g r M c1 (Fin n)
  obtain ⟨cH, h_arg_9249⟩ := h_arg_9249 g r M m n lw
  refine ⟨C', (c1 + 1) * curve_point_vanishing_of_fiber_hypotheses + 1 + (c1 + 1) + M + curve_point_vanishing_of_fiber_hypotheses + 1, fun X => ?_⟩
  by_cases log_product_ratio_le_matrix_bound : 2 ≤ X
  swap
  · exact ⟨0, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD => (log_product_ratio_le_matrix_bound hD.two).elim⟩
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have h_le_4436 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨B₀, h_arg_12863⟩ := h_arg_12863 (X ^ (c1 + 1)) (log_product_ratio_le_matrix_bound.trans h_le_4436)
  refine ⟨B₀, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD h_loc_14065 int_109 hu hrk => ?_⟩
  obtain ⟨LieBracketRetractConditions, 𝒮, Γ, ρ, hC, s, hs, s1, rfl, rfl, determinant_product_equations_of_pos⟩ :=
    h_arg_8865 𝕃 I c₀ t T₁ T₂ S X Z T ξ ev N hD h_loc_14065 ((exists_uniform_valuation_bound_of_is_algebraic (by omega)).trans int_109)
  replace hC := auxiliary_bounds_mono_1 hC (exists_uniform_valuation_bound_of_is_algebraic (Nat.le_add_right c1 1))
  obtain ⟨s₀, y, k, β, eve_101, R, hP, hG⟩ := h_arg_12863 (Fin m) (rename_option_variables LieBracketRetractConditions) 𝒮 Γ ρ
    ⟨MvPolynomial.rename (finSuccEquiv n) LieBracketRetractConditions, by simp [rename_option_variables]⟩ hC.commuting_span_involution_bound
  have hL := differential_data g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ LieBracketRetractConditions 𝒮 Γ ρ s₀ y k β eve_101 R hD hC hP
  have hκ : ∀ i, ∃ κ, (∃ q, 0 < q ∧ rational_growth_condition (fun u => (β i u).2 I.z) q) → monodromy_comparison_condition ρ (fun u => (β i u).1) κ (R i) t := fun i => by
    by_cases h : ∃ q, 0 < q ∧ rational_growth_condition (fun u => (β i u).2 I.z) q
    · exact ((hL i).2 h).imp fun _ h _ => h
    · exact ⟨1, fun a => (h a).elim⟩
  choose κ hκ using hκ
  obtain ⟨ScaleDominates, h_arg_3187, h_arg_12344, hG⟩ := hG K κ t
  rcases hG s hs 𝔲 hu hrk with ho | hl
  · refine .inl (lattice_spanning_witness_mono ho ?_)
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  have lift_residue_coordinates_2 : LieBracketRetractConditions.totalDegree ≤ X ^ (c1 + 1) := (total_degree_le_rename_option hC.nd).trans (by exact_mod_cast hC.commuting_span_involution_bound.size.1)
  refine .inr ⟨LieBracketRetractConditions, ScaleDominates, hC.nd, lift_residue_coordinates_2.trans (exists_uniform_valuation_bound_of_is_algebraic (by omega)), h_arg_3187, (SiegelGeometry.weighted_degree_sequence_condition.scale_le_double_power log_product_ratio_le_matrix_bound h_arg_12344).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun l lp height_one_prime_weight prime_level => ?_⟩
  obtain ⟨n₀, n0, hF⟩ := hl l lp height_one_prime_weight
  have SplittingSizeWitness : M + X ^ (c1 + 1) < l := by
    have a := (Nat.lt_pow_self (n := M) (by omega : 1 < X)).le.trans (exists_uniform_valuation_bound_of_is_algebraic (Nat.le_add_right M (c1 + 1)))
    have b := exists_uniform_valuation_bound_of_is_algebraic (Nat.le_add_left (c1 + 1) M)
    have d := exists_uniform_valuation_bound_of_is_algebraic (show M + (c1 + 1) + 1 ≤ (c1 + 1) * curve_point_vanishing_of_fiber_hypotheses + 1 + (c1 + 1) + M + curve_point_vanishing_of_fiber_hypotheses + 1 by omega)
    rw [pow_succ] at d
    nlinarith
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 lw.1; omega)
  have Moc_103 : Odd (l ^ n₀) := lo.pow
  have hb := hD.mod.basis
  have adjoint_relation_of_local_coordinates : T 0 ≠ 0 := hb.1.linearIndependent.ne_zero 0
  obtain ⟨u₀, small_range_measure_transfer, graded_family_principle, h_iff_29, h_loc_5865⟩ := h_arg_3062 n s₀ y hP.pos hP.ind
  have uH := h_loc_5865.1
  obtain ⟨q₀, hq₀⟩ := analytic_continuity_24 _ _ _ _ 𝒮 Γ hC.commuting_span_involution_bound.local_orbit_comparison hC.commuting_span_involution_bound.conn.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, e₀, ok, -, -, span_prime_eq_under_maximal_ideal, commuting_matrix_polynomial_relation⟩ := h_arg_407 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ LieBracketRetractConditions 𝒮 Γ ρ hD hC _ hq₀ small_range_measure_transfer
  obtain ⟨hφ, hσ, hst⟩ := commuting_matrix_polynomial_relation _ Moc_103 (e₀ + X ^ cH) (Nat.le_add_right _ _)
  obtain ⟨eval_sum_eq_zero_map, e1⟩ := hφ s hs
  have eT : (fun j => val eval_sum_eq_zero_map (T j)) = fun j => val ev (T j) := funext fun j =>
    (reindex_fin_succ_apply (fun j => val eval_sum_eq_zero_map (T j)) j).symm.trans (by rw [← e1.1, s1, reindex_fin_succ_apply])
  obtain ⟨-, iU, fL, -, sub, -⟩ := h_arg_9249 𝕃 I c₀ C' t S X Z T ξ ev N G _ hD Moc_103 ok
  obtain ⟨-, -, fl, -⟩ := h_arg_9249 𝕃 I c₀ C' t S X Z T ξ ev N G _ hD lo ok
  replace sub := sub l (dvd_pow_self l n0.ne')
  have exists_invariant_of_bounded_degree : scalar_extension_condition_1.Over (eval_int_mv_polynomial T) (MvPolynomial.X 0) (graded_family_principle.comap G.j) := fun x => by
    have e : G.j (eval_int_mv_polynomial T x) = eval_int_mv_polynomial (fun i => difference_eq_sum_self_pairings s₀ y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (eval_int_mv_polynomial T) = eval_int_mv_polynomial fun i => difference_eq_sum_self_pairings s₀ y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun span_prime_eq_under_maximal_ideal (finSuccEquiv n i)
        rw [reindex_fin_succ_apply] at this
        simpa [eval_int_mv_polynomial] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (h_iff_29 x).1), ?_⟩
    rw [← (h_iff_29 x).2, ← e]
    exact (comap_valuation_equiv (RingHom.id 𝕃) G.j (O := graded_family_principle.comap G.j) fun _ => Iff.rfl).lt_one_iff_lt_one
  have hq : ∀ i, (difference_eq_sum_self_pairings s₀ y u₀, β i u₀) ∈ 𝒮 := fun i => (hP.exists_integral_commutator_expansion i).2 u₀ uH
  choose σ σa h_arg_5305 using fun i (γ : Γ) => hσ _ (hC.commuting_span_involution_bound.local_orbit_comparison.der_100 _ γ.2 _ (hq i)) rfl
  have down : ∀ {s' : 𝕃 ≃ₐ[matrix_submodule T] 𝕃} {q}, NormalizedMultiplicativeWeight G c₀ ξ (l ^ n₀) s' q → NormalizedMultiplicativeWeight G c₀ ξ l s' q := fun h =>
    normalized_weight_of_mul (k := l ^ (n₀ - 1)) ok lo lo.pow (by rwa [← pow_succ', Nat.sub_add_cancel n0])
  have matrix_entries_linear : ∀ i γ, NormalizedMultiplicativeWeight G c₀ ξ (l ^ n₀) (σ i γ) (exists_rational_matrix_polynomials γ.1 (β i u₀)) := fun i γ => normalized_weight_of_coordinates adjoint_relation_of_local_coordinates (h_arg_5305 i γ)
  have mem_of_iterate_smul_relation : ∀ s' : 𝕃 ≃ₐ[matrix_submodule T] 𝕃, (∀ a, IsAlgebraic ℚ a → s' a = a) →
      ∃ i, ∃ γ : Γ, NormalizedMultiplicativeWeight G c₀ ξ (l ^ n₀) s' (exists_rational_matrix_polynomials γ.1 (β i u₀)) := fun s' h1 => by
    obtain ⟨⟨w, q⟩, hp, up⟩ := hst s' h1
    obtain rfl : difference_eq_sum_self_pairings s₀ y u₀ = w := span_prime_eq_under_maximal_ideal.trans (by simpa only [scalar_extension_condition_1.alg_equiv_fix_generator] using up.1.symm)
    obtain ⟨β', evr_100, rfl⟩ := hP.intertwining_operator_comparison u₀ uH q hp
    obtain ⟨i, γ, hγ, e⟩ := hP.all β' evr_100
    exact ⟨i, ⟨γ, hγ⟩, e u₀ uH ▸ normalized_weight_of_coordinates adjoint_relation_of_local_coordinates up⟩
  have exists_integral_commutator_expansion : ∀ i, graded_family_principle.valuation ((β i u₀).2 I.z) < 1 → monodromy_comparison_condition ρ (fun u => (β i u).1) (κ i) (R i) t := fun i h => hκ i (by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have definable_formula_forall_of_reindex := (hL i).1 I.z
    obtain ⟨s, -, h2⟩ := h_arg_10668 _ s₀ y _ definable_formula_forall_of_reindex ⟨u₀, uH, fun e => leading_coordinate_ne_zero hC (hq i) (by
      rw [(exists_divisor_section_obstruction hD hC (hq i)).2.2 Q hQ]; exact mul_eq_zero_of_left e _)⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (h_loc_5865.2.2 _ _ _ _ (SiegelGeometry.weighted_degree_sequence_condition.one_analytic_and_order_zero s₀ y).1 definable_formula_forall_of_reindex (SiegelGeometry.weighted_degree_sequence_condition.one_analytic_and_order_zero s₀ y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this))
  have prime_field_condition_of_nondegenerate := fun i (γ : Γ) n₁ 𝓗 (h : graded_family_principle.valuation ((β i u₀).2 I.z) < 1) =>
    h_arg_8393 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ LieBracketRetractConditions 𝒮 Γ ρ s₀ y k β eve_101 R i γ (κ i) u₀ graded_family_principle l n₁ 𝓗 hD hC hP h_loc_5865 h
      (exists_integral_commutator_expansion i h) lp SplittingSizeWitness
  have h_loc_11695 := fun i γ => prime_field_condition_of_nondegenerate i γ 1
  simp only [pow_one] at h_loc_11695
  let 𝓗 : Fin k → upper_half_plane_relation (g + r) ℤ → Prop := fun i a => graded_family_principle.valuation ((β i u₀).2 I.z) < 1 ∧ ∃ γ', con_103 l t.isLeft a
    (measure_estimate_of_continuous_graph ρ (κ i) (R i) γ' t) ∧ period_comparison_family (l ^ n₀) 𝔲 (affine_row_derivative false s.2.1) (affine_row_derivative true s.2.1) t (measure_estimate_of_continuous_graph ρ (κ i) (R i) γ' t)
  have h_loc_19536 : ∀ i a b, con_103 l t.isLeft a b → 𝓗 i b → 𝓗 i a := fun i a b h ⟨h1, γ', h2, h3⟩ => ⟨h1, γ', congruent_up_to_unit_trans h h2, h3⟩
  choose 𝓑 h_arg_9960 using fun i => SiegelGeometry.weighted_degree_sequence_condition.exists_finite_matrix_presentation fun ι : G.K l T ξ →ₐ[matrix_submodule T] 𝕃 => ∃ s' : 𝕃 ≃ₐ[matrix_submodule T] 𝕃,
    (∀ a : G.K l T ξ, s' a ∈ graded_family_principle.comap G.j ↔ ι a ∈ graded_family_principle.comap G.j) ∧ (graded_family_principle.comap G.j).valuation (s' (ξ I.z)) < 1 ∧
      int_102 l (𝓗 i) (ξ I.ζ) (ξ I.z) (G.U l) (G.U' l) (SiegelGeometry.weighted_degree_sequence_condition.exi_101 (graded_family_principle.comap G.j) s') t
  have sat : ∀ i, IsSaturated_1 (graded_family_principle.comap G.j) (𝓑 i) := fun i ι h ι' h2 => by
    obtain ⟨s', a1, a2⟩ := (h_arg_9960 i ι).1 h
    exact (h_arg_9960 i ι').2 ⟨s', fun a => (a1 a).trans (h2 a), a2⟩
  obtain ⟨I₀, hI⟩ := SiegelGeometry.weighted_degree_sequence_condition.exists_finite_matrix_presentation fun ι : G.K l T ξ →ₐ[matrix_submodule T] 𝕃 =>
    ∃ σ : 𝕃 ≃ₐ[matrix_submodule T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = exists_residue_specialization _ σ
  have hI' : (⋃ i, Set.range fun γ => exists_residue_specialization (G.K l T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨i, γ, v⟩ := mem_of_iterate_smul_relation s' h1
      exact ⟨i, γ, (period_map_eq_of_normalized (down (matrix_entries_linear i γ)) (down v)).2 ⟨rfl, fun _ _ _ => rfl⟩⟩
  have lie_102 : ∀ i, (𝓑 i).card * K ≤ curve_point_vanishing_of_fiber_hypotheses * Module.finrank (matrix_submodule T) (G.K l T ξ) := fun i => by
    have h_loc_4122 : ∀ i' γ, exists_residue_specialization (G.K l T ξ) (σ i' γ) ∈ (𝓑 i : Set _) → 𝓗 i (measure_estimate_of_continuous_graph ρ (κ i') (R i') γ t) := fun i' γ h => by
      obtain ⟨s', a1, a2, a3⟩ := (h_arg_9960 i _).1 h
      have b := valuation_lt_one_iff_of_same_subring hA lw I (down (matrix_entries_linear i' γ)) a1
      exact (h_loc_11695 i' γ _ (b.1.1 a2) (h_loc_19536 i)).1 ((b.2 _ _).1 a3)
    have u := auxiliary_bounds_finite_dimensional (K := K) (c' := curve_point_vanishing_of_fiber_hypotheses) h_le_2310 scaled_det_eq_of_mem_span hA h_loc_3168 h_le_6095 lw hC lp.pos hq (fun i γ => down (matrix_entries_linear i γ)) (𝓑 i) fun i' => by
      by_cases h : ∃ a, exists_residue_specialization (G.K l T ξ) (σ i' a) ∈ (𝓑 i : Set _)
      · obtain ⟨a, ha⟩ := h
        obtain ⟨a1, b, a2, -⟩ := h_loc_4122 i' a ha
        refine fraction_field_image_of_right_translate (hF i (exists_integral_commutator_expansion i a1)) (a⁻¹ * b) fun γ hγ => ?_
        obtain ⟨-, γ', blm_100, def_100⟩ := h_loc_4122 i' γ hγ
        obtain ⟨A₁, A₂, e⟩ := graph_matrix_left_translate ρ t (γ * a⁻¹)
        have := congruent_up_to_unit_mul a2 A₁ A₂
        rw [← e, ← e, inv_mul_cancel_right, mul_assoc] at this
        exact ⟨γ', congruent_up_to_unit_trans (congruent_up_to_unit_symm this) blm_100, def_100⟩
      · exact ⟨fun _ => 1, fun γ => (Set.ncard_le_ncard (t := ∅) fun j hj => h ⟨_, hj⟩).trans (by simp)⟩
    rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
    have f := (h_arg_4945 n 𝕃 T hb (G.K l T ξ) _ I₀ exists_invariant_of_bounded_degree hI).2 _ (sat i)
    have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
    refine Nat.le_of_mul_le_mul_right ?_ pos
    calc (𝓑 i).card * K * I₀.card = (𝓑 i).card * I₀.card * K := by ring
      _ = (𝓑 i ∩ I₀).card * K * Module.finrank (matrix_submodule T) (G.K l T ξ) := by rw [f]; ring
      _ ≤ curve_point_vanishing_of_fiber_hypotheses * I₀.card * Module.finrank (matrix_submodule T) (G.K l T ξ) := Nat.mul_le_mul_right _ u
      _ = _ := by ring
  refine ⟨n₀, _, G, eval_sum_eq_zero_map, graded_family_principle.comap G.j, Finset.univ.biUnion 𝓑, n0, { hD with mod := { hD.mod with
      eval_eq_quadratic_remainder := fun i => by rw [← e1.2.1 i, determinant_product_equations_of_pos]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, e1.2.2, fun a ha => ?_,
    h_arg_14824 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ LieBracketRetractConditions 𝒮 Γ ρ G l hD hC lo ok, exists_invariant_of_bounded_degree, ?_, fun ι h ι' h2 => ?_,
    fun s' h => ?_⟩
  · have := iU a ha _ (.inr (Nat.le_add_left _ e₀))
    have p0 : 0 < (2 * N) ^ X ^ cH := pow_pos (mul_pos two_pos hD.mod.pos) _
    exact ⟨mem_of_nat_mul_mem p0 (by push_cast; rw [← mul_assoc]; exact this.1),
      mem_of_nat_mul_mem p0 (by push_cast; rw [← mul_assoc]; exact this.2)⟩
  · have kY : k ≤ X ^ (c1 + 1) := by exact_mod_cast hP.card
    refine (Nat.mul_le_mul_right K Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => lie_102 i).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc]
    refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul kY (Nat.lt_pow_self (by omega : 1 < X)).le).trans ?_)
    rw [← pow_add]; exact exists_uniform_valuation_bound_of_is_algebraic (by omega)
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, sat i ι hi ι' h2⟩
  · obtain ⟨I₁, hI₁⟩ := SiegelGeometry.weighted_degree_sequence_condition.exists_finite_matrix_presentation fun ι : G.K (l ^ n₀) T ξ →ₐ[matrix_submodule T] 𝕃 =>
      ∃ σ : 𝕃 ≃ₐ[matrix_submodule T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = exists_residue_specialization _ σ
    obtain ⟨ι, h1, h2⟩ := (h_arg_4945 n 𝕃 T hb (G.K (l ^ n₀) T ξ) _ I₁ exists_invariant_of_bounded_degree hI₁).1 (exists_residue_specialization _ s')
    obtain ⟨s₁, h3, rfl⟩ := (hI₁ _).1 h1
    obtain ⟨i, γ, v⟩ := mem_of_iterate_smul_relation s₁ h3
    have b := valuation_lt_one_iff_of_same_subring hA lw I v h2
    have b' := valuation_lt_one_iff_of_same_subring (σ' := s') hA lw I (down v) fun a => h2 ⟨a, sub a.2⟩
    have ac := b.1.1 h
    refine ⟨fun tendsto_coeff_sum_smul => ?_, fun p => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (h_arg_9960 i _).2 ⟨s', fun _ => Iff.rfl, h,
      (b'.2 _ _).2 ((h_loc_11695 i γ _ ac (h_loc_19536 i)).2 ⟨ac, γ, congruent_up_to_unit_refl, (prime_field_condition_of_nondegenerate i γ n₀ _ ac period_comparison_mono).1 ((b.2 _ _).1 p)⟩)⟩⟩⟩
    have := (b.2 _ _).2 ((prime_field_condition_of_nondegenerate i γ n₀ (fun _ => True) ac fun _ _ _ _ => trivial).2 trivial)
    obtain ⟨t', rfl⟩ := Sum.isLeft_iff.1 tendsto_coeff_sum_smul
    exact this.imp fun _ h => ⟨h.1, h.2.1⟩
end is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
