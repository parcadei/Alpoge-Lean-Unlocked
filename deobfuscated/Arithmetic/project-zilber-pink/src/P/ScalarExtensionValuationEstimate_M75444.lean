import P.ExistsQuarticThetaRelation_M07759
import P.IntermediateFieldSpecializationPrincip_M63826
import P.PrimeFieldCondition_M82823
import P.PolynomialBoundCondition_M68205
import P.AuxiliaryBoundsFiniteDimensional_M31918
import P.ExistsQuarticDuplicationMatrix_M59711
set_option autoImplicit false
noncomputable section

section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le not_mem_of_residue_relations finite_witness_condition Isr_100 has_normalized_inverse_data Pol_100 complexify_polynomial_1 rename_option_variables bounded_weighted_family_estimate bounded_orbit_condition PolynomialIdentityWitness difference_eq_sum_self_pairings IsFractionFieldImage exists_residue_specialization complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition reindex_fin_succ_apply mem_of_nat_mul_mem)
variable {g r M m n : ℕ}
set_option maxHeartbeats 800000 in
theorem valuation_bound_of_graded_generators (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (scaled_det_eq_of_mem_span : analytic_continuation_condition_4) (analytic_continuity_24 : holds_for_admissible_forms.differential_extension_condition_2) : valuation_restriction_condition_29 → hypersurface_number_field_valuation_condition → valuation_height_condition_3 → period_isogeny_automorphism_correspondence → branch_neighborhood_and_monodromy → intertwining_or_congruence_iff_branch_condition → coefficient_transformation_condition → SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_neighborhood_hypothesis → SiegelGeometry.weighted_degree_sequence_condition.valued_intermediate_field_condition_1 → SiegelGeometry.weighted_degree_sequence_condition.neighborhood_valuation_extension_condition →
  SiegelGeometry.weighted_degree_sequence_condition.group_image_intersection_density_bound → SiegelGeometry.weighted_degree_sequence_condition.density_bound_on_disjoint_union → uniform_place_condition := by
  intro h_arg_12863 h_arg_9249 h_arg_14824 h_arg_407 differential_data h_arg_8393 hA h_arg_4945 h_arg_10668 h_arg_3062 h_loc_3168 h_le_6095 g r M m n lw R₀ hB₀ hg₀ hr₀ h_loc_3537 hm₀ hn₀ h_arg_8865
  classical
  have M0 := level_pos lw
  obtain ⟨C', c1, h_arg_5875, h_arg_10176, h_arg_8865⟩ := h_arg_8865 m n R₀ hB₀ le_rfl hm₀ hn₀
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, h_arg_3694, h_arg_12863⟩ := h_arg_12863 g r M c1 (Fin n) _ (hB₀.E 10) (PolynomialMatrix_4.exists_alg_hom_of_relations 10 hg₀) (PolynomialMatrix_4.exists_alg_hom_of_relations 10 hr₀) (PolynomialMatrix_4.exists_alg_hom_of_relations 10 h_loc_3537) h_arg_10176
    (PolynomialMatrix_4.exists_alg_hom_of_relations 10 ((Fintype.card_fin n).trans_le hn₀))
  rw [PolynomialMatrix_4.exp_iterate_add] at h_arg_3694 h_arg_12863
  obtain ⟨cH, h_arg_9249⟩ := h_arg_9249 g r M m n lw
  refine ⟨C', (c1 + 1) * curve_point_vanishing_of_fiber_hypotheses + 1 + (c1 + 1) + M + curve_point_vanishing_of_fiber_hypotheses + 1, h_arg_5875, (by refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 52) hB₀ ?_) (by norm_num); repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)),
    fun X => ?_⟩
  by_cases log_product_ratio_le_matrix_bound : 2 ≤ X
  swap
  · exact ⟨0, Nat.zero_le _, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD => (log_product_ratio_le_matrix_bound hD.two).elim⟩
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have h_le_4436 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨B₀, h_arg_5265, h_arg_12863⟩ := h_arg_12863 (X ^ (c1 + 1)) (log_product_ratio_le_matrix_bound.trans h_le_4436)
  refine ⟨B₀, differentiable_function_integral_estimate.R.shift (c := c1 + 1) (hB₀.E 54) (PolynomialMatrix_4.exp_bound_mono (by norm_num) _) (by refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 10) hB₀ ?_) (by norm_num); repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide))
    Nat.lt_two_pow_self.le h_arg_5265, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD h_loc_14065 int_109 hu hrk => ?_⟩
  clear h_arg_5265 h_arg_5875 h_arg_10176 h_arg_3694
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
end
section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.K
open Matrix Complex SiegelGeometry SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1 MvPolynomial
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.weighted_degree_sequence_condition.I (polynomial_bounds_prod)
variable {g r M m : ℕ}
theorem exists_uniform_weighted_degree_bound (h : SiegelGeometry.weighted_degree_sequence_condition.intermediate_field_specialization_principle) (g r M m : ℕ) (R₀ : ℕ) (hB₀ : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀) (h_loc_3537 : M ≤ R₀)
    (hm₀ : m ≤ R₀) : ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 2 R₀ ∧ ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L]
    [IsAlgClosed L] (S : Fin m → ℂ) (C X Z : ℕ) (T : σ → L) ξ ev N (I : ExtendedLieSubalgebraData g r M m) t, ProjectiveImageCriterion S X Z T ξ ev N → 2 ≤ X →
    X ^ c ≤ Z → Is I C X S t → Is I C X ξ t := by
  obtain ⟨c, h_le_2009, H⟩ := h m R₀ hB₀ hm₀
  have h_loc_22430 := differentiable_function_integral_estimate.R.card_admissible_matrices_le hB₀ hg₀ hr₀ h_loc_3537
  obtain ⟨c', h_arg_6863, hc⟩ := PolynomialMatrix_4.period_lattice.ex <| ((PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.add (PolynomialMatrix_4.period_lattice.const (Fintype.card (is_admissible_complex_matrix g r M) + 1))).pow c)
  refine ⟨c', (by refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 1) hB₀ ?_) (by norm_num); rw [h_arg_6863]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)),
    fun σ _ L _ _ _ S C X Z T ξ ev N I t h deformed_anticommutator int_109 => ?_⟩
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, h_le_4472⟩ : ∃ Y, Y = X + (Fintype.card (is_admissible_complex_matrix g r M) + 1) ∧ Y ^ c ≤ Z := ⟨_, rfl, (hc X deformed_anticommutator).trans int_109⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, ClosedProjectiveEmbedding f D B → ClosedProjectiveEmbedding f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) h_le_4472 _ (((p.mono d le_rfl).fg_adjoin_and_is_transcendence_basis (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := ClosedProjectiveEmbedding.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := Finset.card_le_univ T
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (polynomial_bounds_prod T I.u)) ClosedProjectiveEmbedding.tendsto_of_flat_valuation_transfer (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (polynomial_bounds_prod T I.u')) ClosedProjectiveEmbedding.tendsto_of_flat_valuation_transfer (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).fg_adjoin_and_is_transcendence_basis (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).fg_adjoin_and_is_transcendence_basis (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, h1, h2, h3, h4, q⟩
    refine ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u (none, c₁))) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (ClosedProjectiveEmbedding.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := eva_104 c
      have := eva_104 (none, c₁)
      simpa using K ((x (I.u c)).pow (a (none, c₁))) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) ClosedProjectiveEmbedding.tendsto_of_flat_valuation_transfer (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)
theorem exists_uniform_valuation_exponent_3 (n c2 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation R₀ : ℕ) (hB₀ : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (b₀ : n ≤ R₀) (b₂ : c2 ≤ R₀) (b₃ : curve_point_vanishing_of_fiber_hypotheses ≤ R₀) (h_loc_19190 : curve_point_bound_of_auxiliary_bounds ≤ R₀)
    (b₆ : valuation_extension_of_approximation ≤ R₀) : ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 2 R₀ ∧ ∀ X, 2 ≤ X → ∀ l N, l ≤ directional_valuation n c2 X ^ valuation_extension_of_approximation → N ≤ (X + l) ^ curve_point_vanishing_of_fiber_hypotheses →
    pol_113 n c2 curve_point_bound_of_auxiliary_bounds X l ((X + l) ^ curve_point_vanishing_of_fiber_hypotheses) N ≤ X ^ c := by
  have hR : PolynomialMatrix_4.period_lattice _ (definable_relation_of_terms n) := ((PolynomialMatrix_4.period_lattice.const _).mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of).mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of
  have hK : PolynomialMatrix_4.period_lattice _ (preserves_sum_symplectic_forms n c2) := ((PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow c2).mul (hR.mul (((PolynomialMatrix_4.period_lattice.const (n + 4)).add
    (((PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow c2).add (PolynomialMatrix_4.period_lattice.const 1)).mul hR)).pow n))).add (PolynomialMatrix_4.period_lattice.const 1)
  have hY : PolynomialMatrix_4.period_lattice _ (directional_valuation n c2) := (((PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.add hK).pow c2).add (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow c2)).add PolynomialMatrix_4.period_lattice.analytic_at_matrix_of
  have hl : PolynomialMatrix_4.period_lattice _ fun X => directional_valuation n c2 X ^ valuation_extension_of_approximation := hY.pow valuation_extension_of_approximation
  have hW := (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.add hl).pow curve_point_vanishing_of_fiber_hypotheses
  obtain ⟨bounded_projection_weight, h_arg_4162, hW⟩ : ∃ c, c ≤ PolynomialMatrix_4.E 1 R₀ ∧ PolynomialMatrix_4.period_lattice c fun X => (X + directional_valuation n c2 X ^ valuation_extension_of_approximation) ^ curve_point_vanishing_of_fiber_hypotheses := by
    refine ⟨_, ?_, hW⟩
    exact (by refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 0) hB₀ ?_) (by norm_num); repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide))
  have hE := ((((hW.add hW).add (hW.mul hW)).add ((hW.mul hW).mul hR)).add (PolynomialMatrix_4.period_lattice.const 2)).pow curve_point_bound_of_auxiliary_bounds
  have hD := (PolynomialMatrix_4.period_lattice.const (n + 3)).mul (hW.mul hW)
  obtain ⟨c, h_arg_6863, hc⟩ := PolynomialMatrix_4.period_lattice.ex <| (((hW.mul hD).add (hW.mul (hE.add (PolynomialMatrix_4.period_lattice.const 1)))).add
    (((hE.add (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.mul hD)).add ((PolynomialMatrix_4.period_lattice.const 2).mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of)).add hl)).add (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow c2)
  refine ⟨c, (by refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 1) hB₀ ?_) (by norm_num); rw [h_arg_6863]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)),
    fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h4 : (X + l) ^ curve_point_vanishing_of_fiber_hypotheses ≤ (X + directional_valuation n c2 X ^ valuation_extension_of_approximation) ^ curve_point_vanishing_of_fiber_hypotheses := by gcongr
  have h3 := h2.trans h4
  generalize (X + l) ^ curve_point_vanishing_of_fiber_hypotheses = W at h4
  unfold pol_113 even_coordinate_form
  beta_reduce
  gcongr
theorem scalar_extension_valuation_estimate (h_le_5470 : scalar_extension_condition_1.polynomial_bound_condition_4) (hST : scalar_extension_condition_1.binary_polynomial_valuation_condition) (h_loc_21044 : uniform_place_condition) (hH : bounded_generators_of_intermediate_field) (h_loc_13838 : local_field_valuation_condition) (h_arg_2923 : SiegelGeometry.weighted_degree_sequence_condition.tripotent_valuation_extension_condition) (h_arg_1014 : SiegelGeometry.weighted_degree_sequence_condition.prime_field_principle)
    (h_arg_4781 : number_field_valuation_condition_5) (hW : FiniteVariableFamily) (hP : SiegelGeometry.weighted_degree_sequence_condition.prime_field_condition_15) (g r M m n : ℕ) (lv : Lw g M) (M0 : 0 < M)
    (R₀ : ℕ) (hB₀ : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀) (h_loc_3537 : M ≤ R₀) (hm₀ : m ≤ R₀) (hn₀ : n ≤ R₀) (h_arg_2300 : uniform_level_bound g r M R₀) :
    ∃ C c : ℕ, C ≤ PolynomialMatrix_4.E 10 R₀ ∧ c ≤ PolynomialMatrix_4.E 56 R₀ ∧ ∀ X : ℕ, ∃ B : ℕ, B ≤ PolynomialMatrix_4.E 22 (PolynomialMatrix_4.E 54 R₀ + X) ∧
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : ExtendedLieSubalgebraData g r M m) (c₀ : FiniteRelationWitnesses g M) (t : coordinate_transform_condition g r M)
    (T₁ T₂ : WittCoordinateLift (g + r)) (𝔲 : Sub r) (k : Equ_100) [NumberField k] (y : Fin m → k) (Z : ℕ) (T : Fin (n + 1) → L)
    (ξ : Fin m → L) (ev : divisor_section_space_1 T →+* ℂ) (N : ℕ), IsHypersurfacePresentation I C t (fun i => y i) X Z T ξ ev N → EtaleSolution I c₀ T₁ T₂ (fun i => y i) →
    X ^ c ≤ Z → M ≤ X → OrthogonalMatrixSplitting 𝔲 → Module.finrank ℚ (arithmetic_lie_lift 𝔲 T₁) = Module.finrank ℚ (arithmetic_lie_lift 𝔲 T₂) → LatticeSpanningWitness 𝔲 (X ^ c) B T₁ T₂ t ∨
    DifferentialHeightData k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → X < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → intertwining_condition (l ^ n) (period_comparison_family (l ^ n) 𝔲 T₁ T₂ t) (y I.ζ : ℂ) (y I.z : ℂ) (lattice_span_locus_mono (l ^ n) c₀ T₁)
          (lattice_span_locus_mono (l ^ n) c₀ T₂) O' t) (ht y / X + X ^ c) := by
  classical
  obtain ⟨C, c2, h_arg_5875, h_arg_2458, h_loc_21044⟩ := h_loc_21044 g r M m n lv R₀ hB₀ hg₀ hr₀ h_loc_3537 hm₀ hn₀ h_arg_2300
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, h_arg_3694, hH⟩ := hH g r M m n lv R₀ hB₀ hg₀ hr₀ h_loc_3537 hm₀ hn₀
  obtain ⟨curve_point_bound_of_auxiliary_bounds, h_arg_1530, h_le_5470⟩ := h_le_5470 n R₀ hB₀ hn₀
  obtain ⟨valuation_extension_of_approximation, h_arg_10274, hP⟩ := hP R₀ hB₀
  obtain ⟨c, h_le_2009, hc⟩ := exists_uniform_valuation_exponent_3 n c2 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation _ (hB₀.E 54) (PolynomialMatrix_4.exists_alg_hom_of_relations 54 hn₀) h_arg_2458 (PolynomialMatrix_4.up h_arg_3694) (PolynomialMatrix_4.up h_arg_1530) (PolynomialMatrix_4.up h_arg_10274)
  rw [PolynomialMatrix_4.exp_iterate_add] at h_le_2009
  refine ⟨C, c, h_arg_5875, h_le_2009, fun X => ?_⟩
  obtain ⟨B₀, h_arg_5265, h_loc_21044⟩ := h_loc_21044 X
  refine ⟨B₀, h_arg_5265, fun L _ _ _ I c₀ t T₁ T₂ 𝔲 k _ y Z T ξ ev N hd hat int_109 MX auxiliary_polynomial_substitution_1 rk => ?_⟩
  clear h_arg_5265 h_arg_5875 h_le_2009 h_arg_2458 h_arg_3694 h_arg_1530 h_arg_10274
  have log_product_ratio_le_matrix_bound := hd.two
  have nor_101 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X log_product_ratio_le_matrix_bound 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_loc_21044 L I c₀ t T₁ T₂ _ Z T ξ ev N 𝔲 (preserves_sum_symplectic_forms n c2 X) hd hat (nor_101.trans int_109) auxiliary_polynomial_substitution_1 rk with h | ⟨J, ScaleDominates, blo_104, h_loc_12285, h_arg_3187, h_le_2509, hl⟩
  · exact .inl (lattice_spanning_witness_mono h (by exact_mod_cast nor_101) le_rfl)
  right
  obtain ⟨l, lp, weierstrass_coordinates, prime_exponent, height_one_prime_weight⟩ := hP (directional_valuation n c2 X) ScaleDominates (log_product_ratio_le_matrix_bound.trans (Nat.le_add_left _ _)) h_arg_3187
    (h_le_2509.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have normalization_eq : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) weierstrass_coordinates
  obtain ⟨n₀, e, G, eval_sum_eq_zero_map, O, B, n0, hd', ok, hto, hU, sep, exists_invariant_of_bounded_degree, hBc, sat, hB⟩ := hl l lp height_one_prime_weight
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) weierstrass_coordinates)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, fd, hN, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ C t _ X Z T ξ eval_sum_eq_zero_map N G l hd' odd ok
  obtain ⟨-, -, h_finite_64, -, up, -⟩ := hH L I c₀ C t _ X Z T ξ eval_sum_eq_zero_map N G (l ^ n₀) hd' odd.pow ok
  replace up := up l (dvd_pow_self l n0.ne')
  have hF := hc X log_product_ratio_le_matrix_bound l _ prime_exponent hN
  have is_compatible_lie_extension : 0 < Module.finrank (matrix_submodule T) (G.K l T ξ) := Module.finrank_pos
  have eventually_zero_of_wronskian_eq_zero : 0 < (X + l) ^ curve_point_vanishing_of_fiber_hypotheses := pow_pos (by omega) _
  have valuation_support_condition : X ^ curve_point_vanishing_of_fiber_hypotheses ≤ (X + l) ^ curve_point_vanishing_of_fiber_hypotheses := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, psi_cast_add, hψ, h_loc_6117⟩ := h_le_5470 L T hd'.mod.basis κ x ((X + l) ^ curve_point_vanishing_of_fiber_hypotheses) (X ^ c2) _ _ _ J O (G.K l T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono valuation_support_condition (pow_le_pow_right₀ one_le_two valuation_support_condition)) blo_104 h_loc_12285 sep exists_invariant_of_bounded_degree sat
    (weighted_counting_bound is_compatible_lie_extension eventually_zero_of_wronskian_eq_zero hBc)
  have exists_weighted_homogeneous_monic_relation : scalar_extension_condition_1.finrank_adjoin_le_card_of_galois_labels T (ψ : L) ≤ Module.finrank (matrix_submodule T) (G.K l T ξ) := finite_conjugates_of_integral_tuple _ ψ
  generalize Module.finrank (matrix_submodule T) (G.K l T ξ) = N₁ at hF is_compatible_lie_extension hψ h_loc_6117 exists_weighted_homogeneous_monic_relation
  generalize (X + l) ^ curve_point_vanishing_of_fiber_hypotheses = W at hF eventually_zero_of_wronskian_eq_zero hψ h_loc_6117
  have lie_derivation_defects : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have leibniz_defect_le_1 : N₁ * W * definable_relation_of_terms n X = X * ((n + 3) * (N₁ * W)) * X := by unfold definable_relation_of_terms; ring
  rw [lie_derivation_defects] at hψ
  change finite_place_sum T (ψ : L) _ (2 ^ even_coordinate_form n curve_point_bound_of_auxiliary_bounds X W N₁) at hψ
  rw [leibniz_defect_le_1] at h_loc_6117
  unfold pol_113 at hF
  have padic_field_derivation : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ h_loc_6117 padic_field_derivation
  generalize even_coordinate_form n curve_point_bound_of_auxiliary_bounds X W N₁ = E at hF hψ
  have x0 : val eval_sum_eq_zero_map (ψ : L) ≠ 0 := fun e => psi_cast_add (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ eval_sum_eq_zero_map ψ D E N₁ Z hd'.mod.indep hψ exists_weighted_homogeneous_monic_relation (by omega) (by omega) e))
  have z0 : val eval_sum_eq_zero_map (T 0) ≠ 0 := fun e => MvPolynomial.X_ne_zero (R := ℤ) (0 : Fin (n + 1))
    (hd'.mod.indep _ ((ClosedProjectiveEmbedding.X 0).mono (by omega) (one_le_pow₀ one_le_two)) (by simpa using e))
  have vector_submodule_of_matrix : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := h_arg_1014 m _ L _ X Z T ξ eval_sum_eq_zero_map N ψ D _ hd'.mod vector_submodule_of_matrix hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have h_lt_183 : 0 < X * D := Nat.mul_pos (by omega) padic_field_derivation
  have p0 : 0 < M * N * l := Nat.mul_pos (Nat.mul_pos M0 hd'.mod.pos) lp.pos
  refine differential_height_data_mono (differential_height_of_cover hW ((hW k).2.1 _ p0) (h_arg_4781 k (Fin m) y (y I.z) (val eval_sum_eq_zero_map ψ) (X * D) (X * D * X)
    (2 ^ E * 2 ^ (X * D)) x0 (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le vector_submodule_of_matrix (one_le_pow₀ one_le_two)) (Nat.mul_pos h_lt_183 (by omega)) v2 v3) ?_)
    (fun _ h => h) ?_
  · rintro h_loc_21430 ⟨coordinate_exponent_2, wz, hM⟩ hn
    refine ⟨wz, fun O' e => ?_⟩
    have u : ∀ a : ℕ, a ∣ M * N * l → O'.valuation (a : ℂ) = 1 := by
      rintro a ⟨b, hb⟩
      refine ((O'.valuation_le_one_iff _).2 (natCast_mem O' a)).eq_or_lt.resolve_right fun lt => hn ?_
      have : O'.valuation (algebraMap k ℂ (M * N * l : ℕ)) < 1 := by
        rw [map_natCast, hb, Nat.cast_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O'.valuation_le_one_iff _).2 (natCast_mem O' b))) lt
      rwa [← valuation_comap_lt_one_iff_map_lt_one, e, valuation_comap_lt_one_iff_map_lt_one, map_natCast] at this
    have h_loc_16217 : ∀ i, (y i : ℂ) ∈ O' := fun i => (show y i ∈ O'.comap (algebraMap k ℂ) from e ▸ coordinate_exponent_2 i)
    refine h_arg_2923 m n L _ X Z T ξ eval_sum_eq_zero_map N I.z Q (G.K (l ^ n₀) T ξ) O O' ψ _ hd'.mod hT
      (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) (up ψ.2) hψ.1 exists_invariant_of_bounded_degree
      (u N ((Dvd.intro_left _ rfl).mul_right _)) h_loc_16217 fun σ h1 h2 => ?_
    exact h_loc_6117 _ ((hB σ h1).2 (h_loc_13838 g r M m n lv L I c₀ C t T₁ T₂ _ X Z T ξ eval_sum_eq_zero_map N (l ^ n₀) _ G _ O' (SiegelGeometry.weighted_degree_sequence_condition.exi_101 O σ) hd'
      hat odd.pow ok hto hU z0 (by exact_mod_cast u (M * N) (Dvd.intro _ rfl)) h_loc_16217
      (hM O' e l n₀ lp normalization_eq n0 (u l (Dvd.intro_left _ rfl))) (evaluation_preserves_extension exists_invariant_of_bounded_degree σ) ((valuation_comap_lt_one_iff_map_lt_one _ O _).2 h1) h2 (hB σ h1).1))
  have exists_square_decomposition_of_quartic : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have exh_100 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) exists_square_decomposition_of_quartic
  have a1 : (1 : ℝ) ≤ (X * D : ℕ) := Nat.one_le_cast.2 h_lt_183
  have a2 : (1 : ℝ) ≤ X := Nat.one_le_cast.2 (by omega)
  have s1 := le_div_add_of_mul_le (s := (Real.log (2 ^ E * 2 ^ (X * D)) + (X * D : ℕ) * ht y) / (X * D * X : ℕ)) (h := ht y)
    a1 a2 (Nat.cast_nonneg (E + X * D)) (by
      rw [Nat.cast_mul (X * D), mul_div_cancel₀ _ (by positivity)]; linarith)
  have mul_vec_eq_zero_of_det_ne_zero := log_le_of_le_two_pow (a := X + X + l) p0 (by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (MX.trans Nat.lt_two_pow_self.le) hd'.mod.le) Nat.lt_two_pow_self.le)
  have determinant_product_equations_of_pos : ((E + X * D : ℕ) : ℝ) + (X + X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : E + X * D + (X + X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  linarith
theorem valuation_of_weighted_degree : scalar_extension_condition_1.integer_witness_or_projective_image → scalar_extension_condition_1.polynomial_bound_condition_4 → scalar_extension_condition_1.binary_polynomial_valuation_condition → SiegelGeometry.weighted_degree_sequence_condition.intermediate_field_specialization_principle → uniform_place_condition → bounded_generators_of_intermediate_field → local_field_valuation_condition → SiegelGeometry.weighted_degree_sequence_condition.tripotent_valuation_extension_condition → SiegelGeometry.weighted_degree_sequence_condition.prime_field_principle → number_field_valuation_condition_5 → FiniteVariableFamily →
  SiegelGeometry.weighted_degree_sequence_condition.prime_field_condition_15 → local_valuation_comparison := by
  intro h2 h_le_5470 hST h_arg_6606 h_loc_21044 hH h_loc_13838 h_arg_2923 h_arg_1014 h_arg_4781 hW hP g r M m lv R₀ hB₀ hg₀ hr₀ h_loc_3537 hm₀ h_arg_2300
  obtain ⟨c1, h_arg_10176, hR⟩ := exists_uniform_weighted_degree_bound h_arg_6606 g r M m R₀ hB₀ hg₀ hr₀ h_loc_3537 hm₀
  obtain ⟨C, integral_finset, h_arg_5875, h_arg_1216⟩ : ∃ C, c1 ≤ C ∧ C ≤ PolynomialMatrix_4.E 56 R₀ ∧ PolynomialMatrix_4.E 56 R₀ ≤ C := ⟨_, PolynomialMatrix_4.up h_arg_10176, le_rfl, le_rfl⟩
  obtain ⟨C', h_arg_13650, h2⟩ := h2 m C _ (hB₀.E 56) (PolynomialMatrix_4.exists_alg_hom_of_relations 56 hm₀) h_arg_5875
  rw [PolynomialMatrix_4.exp_iterate_add] at h_arg_13650
  obtain ⟨c, h_arg_6863, hc⟩ := PolynomialMatrix_4.period_lattice.ex <| (((PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.add (PolynomialMatrix_4.period_lattice.const M)).add (PolynomialMatrix_4.period_lattice.const (2 * (g + r)))).pow C').pow (C + 1)
  have h_le_2009 : c ≤ PolynomialMatrix_4.E 66 R₀ := (by refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 61) hB₀ ?_) (by norm_num); rw [h_arg_6863]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide))
  clear h_arg_6863
  refine ⟨PolynomialMatrix_4.E 10 R₀, c, PolynomialMatrix_4.exp_bound_mono (by norm_num) _, h_le_2009, fun P BinaryPolynomial_1 => ⟨_, le_rfl, fun I c₀ t T₁ T₂ 𝔲 k _ y hat his hz auxiliary_polynomial_substitution_1 rk => ?_⟩⟩
  replace hc : ((P + M + 2 * (g + r)) ^ C') ^ (C + 1) ≤ P ^ c := hc P BinaryPolynomial_1
  have h0 := ht_nonneg_of_number_field y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have z0 : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  rcases h2 ℂ (fun i => y i) I.z (P + M + 2 * (g + r)) z0 (by omega) with ⟨G, Q, period_function_space, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, homogeneous_component_function, MatrixNorm_1, mod, height_ratio_le⟩
  · have extend_with_witnesses : 0 < G.natAbs := Int.natAbs_pos.2 period_function_space
    refine .inr (differential_height_data_mono ((hW k).2.1 _ extend_with_witnesses) (fun O ⟨coordinate_exponent_2, wz, _⟩ => ?_) ?_)
    · have a2 : O.valuation (G : ℂ) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (scalar_extension_condition_1.aeval_mem_of_integral_coeffs O coordinate_exponent_2 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simpa only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg] using a2
    · have s2 := log_le_of_le_two_pow (a := P ^ c) extend_with_witnesses (by
        rw [Int.abs_eq_natAbs] at hG
        exact le_trans (by exact_mod_cast hG) (Nat.pow_le_pow_right two_pos ((Nat.le_self_pow (by omega) _).trans hc)))
      have := div_nonneg h0 P0.le
      push_cast at s2 ⊢
      linarith
  have log_product_ratio_le_matrix_bound : 2 ≤ X := by omega
  obtain ⟨PeriodGrowthBounds, cn, h_arg_215, h_arg_11760, uniform_point_valuation_bound⟩ := scalar_extension_valuation_estimate h_le_5470 hST h_loc_21044 hH h_loc_13838 h_arg_2923 h_arg_1014 h_arg_4781 hW hP g r M m n lv (level_pos lv) R₀ hB₀ hg₀ hr₀ h_loc_3537 hm₀
    (nm.le.trans hm₀) h_arg_2300
  obtain ⟨recursive_degree_bound_1, h_arg_9101, uniform_point_valuation_bound⟩ := uniform_point_valuation_bound X
  have hC := h_arg_11760.trans h_arg_1216
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn ≤ (P : ℝ) ^ c := by
    exact_mod_cast ((Nat.pow_le_pow_right (by omega) (hC.trans (Nat.le_succ C))).trans
      (Nat.pow_le_pow_left MatrixNorm_1 _)).trans hc
  rcases uniform_point_valuation_bound L I c₀ t T₁ T₂ 𝔲 k y (X ^ C) T ξ ev N' ⟨log_product_ratio_le_matrix_bound, mod, height_ratio_le, hR _ L _ _ X _ T ξ ev N' I t mod log_product_ratio_le_matrix_bound (up _ integral_finset)
    (realization_map (algebraMap k ℂ) his h_arg_215 (by omega)), z0⟩ hat
    (up _ hC) (by omega) auxiliary_polynomial_substitution_1 rk with h | h
  · exact .inl (lattice_spanning_witness_mono h top (PolynomialMatrix_4.up (differentiable_function_integral_estimate.R.shift (hB₀.E 66) (PolynomialMatrix_4.exp_bound_mono (by norm_num) _) h_le_2009
      ((MatrixNorm_1.trans ((Nat.le_self_pow (by omega) _).trans hc)).trans Nat.lt_two_pow_self.le) h_arg_9101)))
  · exact .inr (differential_height_data_mono h (fun O ⟨a, b, d⟩ => ⟨a, b, fun O' e l n lp hl => d O' e l n lp (lt_of_le_of_lt homogeneous_component_function hl)⟩)
      (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 (by omega))) top))
end is_admissible_matrix.galois_equivariant_correspondence_growth.K
end
