import P.LatticeSpanValuationBound_M83763
import P.MatrixMulActionEqCompApply_M18622
import P.MatrixMulActionEqCompApply_M91764
import P.PadicComplexValuation_M58583
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le not_mem_of_residue_relations finite_witness_condition Isr_100 has_normalized_inverse_data Pol_100 complexify_polynomial_1 rename_option_variables bounded_weighted_family_estimate bounded_orbit_condition PolynomialIdentityWitness difference_eq_sum_self_pairings IsFractionFieldImage exists_residue_specialization complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition reindex_fin_succ_apply mem_of_nat_mul_mem)
variable {g r M m n : ℕ}

theorem level_pos (h : Lw g M) : 0 < M := let ⟨_, _, h, _⟩ := h.2.1 g (.inl rfl); h.field_tower_polynomial_criterion.1
theorem diagonal_block_eq_cond (j : Bool) (A B : WittCoordinateLift (g + r)) : (polynomial_sum_bound A B).submatrix (reindex_sigma_of_admissible j) (reindex_sigma_of_admissible j) = cond j B A := by
  ext a b; cases j <;> simp [polynomial_sum_bound, reindex_sigma_of_admissible]
theorem affine_row_derivative_apply (j : Bool) (v : invariant_forms_submodule (configuration_permutation_subgroup g r)) :
    AnalyticAt ℂ (fun v : invariant_forms_submodule (configuration_permutation_subgroup g r) => (fun a b => affine_row_derivative j v a b : Fin (g + r) → Fin (g + r) → ℂ)) v := by
  refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
  simp only [affine_row_derivative, sym, submatrix_apply, of_apply]
  split_ifs
  all_goals exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : holds_for_admissible_forms.right_index_finset (configuration_permutation_subgroup g r) => ℂ) _).analyticAt v
theorem analytic_at_affine_row_evaluation (evr_100 : vector_submodule_of_matrix) (j : Bool) {v : invariant_forms_submodule (configuration_permutation_subgroup g r)} (h : affine_row_derivative j v ∈ theta_coordinate_value_pow_four_transform g r) (y : power_series_order_ideal (g + r) → ℚ) :
    AnalyticAt ℂ (fun v => exists_bounded_rational_witness (affine_row_derivative j v) y) v :=
  AnalyticAt.comp (g := fun T' : Fin (g + r) → Fin (g + r) → ℂ => exists_bounded_rational_witness (Matrix.of T') y)
    (f := fun v a b => affine_row_derivative j v a b) (((evr_100 g r).1 _ h).2.2.1 y) (affine_row_derivative_apply j v)
theorem analytic_at_period_transform (evr_100 : vector_submodule_of_matrix) (j : Bool) {v : invariant_forms_submodule (configuration_permutation_subgroup g r)} (h : affine_row_derivative j v ∈ theta_coordinate_value_pow_four_transform g r) {c₀ : FiniteRelationWitnesses g M}
    (h0 : is_admissible_matrix.co M (affine_row_derivative j v) (none, c₀) ≠ 0) (L : ℕ) (a : IntegralLieBracketBasis (g + r)) : AnalyticAt ℂ (fun v => lattice_span_locus_mono L c₀ (affine_row_derivative j v) a) v :=
  (analytic_at_affine_row_evaluation evr_100 j h _).div (analytic_at_affine_row_evaluation evr_100 j h _) h0
theorem sum_abs_period_tail_le {L : ℕ} {a : IntegralLieBracketBasis (g + r)} (h : PolarizedPeriodData L a) : ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  have : ∀ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L := fun j => by
    have v : exi_110 o j = 0 ∨ exi_110 o j = 1 := by
      cases o with
      | none => exact .inl rfl
      | some p => simp only [exi_110, Option.elim]; split_ifs <;> simp
    have e := h2 j
    rw [h3, abs_mul]
    rcases v with v | v <;> rw [v] at e
    · rw [show b _ = 0 by exact_mod_cast e.trans (mul_zero _)]; simp
    · rw [show b _ = μ by exact_mod_cast e.trans (mul_one _)]; norm_num; exact h1
  simpa [mul_comm] using Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => this j
theorem realization_map {F F' : Type} [Field F] [Field F'] {A : Subring F} (φ : A →+* F') {I : ExtendedLieSubalgebraData g r M m} {C X : ℕ}
    {ξ : Fin m → F} (hξ : ∀ i, ξ i ∈ A) {t : coordinate_transform_condition g r M} (h : Is I C X ξ t) : Is I C X (fun i => val φ (ξ i)) t := by
  have pr : ∀ (s : Finset (is_admissible_complex_matrix g r M)) (f : is_admissible_complex_matrix g r M → Fin m) i, ξ i * ∏ c ∈ s, ξ (f c) = 1 →
      val φ (ξ i) * ∏ c ∈ s, val φ (ξ (f c)) = 1 := fun s f i e => by
    rw [← scalar_extension_condition_1.has_value_at_prod φ s fun c _ => hξ (f c), ← scalar_extension_condition_1.residue_congr_mul φ (hξ _) (prod_mem fun c _ => hξ _), e, scalar_extension_condition_1.val_100]
  rcases t with ⟨U, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, pr _ _ _ h2, pr _ _ _ h3, by simp only [h4, scalar_extension_condition_1.val_sub_1 φ (hξ _) (hξ _)], fun c => by
      simp only [← scalar_extension_condition_1.val_sub_1 φ (hξ _) (hξ _), ← scalar_extension_condition_1.residue_congr_mul φ (hξ _) (hξ _), h5]⟩
  · obtain ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582⟩ := h
    exact ⟨h1, h2, h3, by simp only [h4], fun c => by simp only [h5], fun c hc => by simp only [abv_100 c hc, scalar_extension_condition_1.place_val_zero],
      fun c hc => ⟨by simp only [← scalar_extension_condition_1.valuation_bound_of_curve_expansion φ (hξ _), ← scalar_extension_condition_1.residue_congr_mul φ (pow_mem (hξ _) _) (hξ _), (h7 c hc).1],
        by simp only [← scalar_extension_condition_1.residue_congr_mul φ (hξ _) (hξ _), (h7 c hc).2, scalar_extension_condition_1.val_100]⟩, h_loc_9582⟩
theorem valuation_eq_one_of_prod_eq_one {O : ValuationSubring ℂ} {ι : Type} {s : Finset ι} {f : ι → ℂ} {x : ℂ} (hx : O.valuation x ≤ 1)
    (hf : ∀ i, O.valuation (f i) ≤ 1) (e : x * ∏ i ∈ s, f i = 1) {i : ι} (hi : i ∈ s) : O.valuation (f i) = 1 := by
  classical
  rw [← Finset.mul_prod_erase _ _ hi, mul_left_comm] at e
  refine SiegelGeometry.weighted_degree_sequence_condition.R.abs_val_eq_one_of_valuation_eq_one (hf i) ?_ e
  rw [map_mul, map_prod]
  exact mul_le_one' hx (Finset.prod_le_one' fun _ _ => hf _)

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : ExtendedLieSubalgebraData g r M m} {c₀ : FiniteRelationWitnesses g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
  {c Y : ℕ} {LieBracketRetractConditions : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (GermExpressionBound (configuration_permutation_subgroup g r))}
  {ρ : Bool → Γ →* GermExpressionBound (g + r)} {p : TM g r n m} {C' X Z N : ℕ} {t : coordinate_transform_condition g r M} {S : Fin m → ℂ} {ev : divisor_section_space_1 T →+* ℂ}
theorem frame_representative_eq (C : ExtendedAuxiliaryPolynomialBounds I c₀ T ξ c Y LieBracketRetractConditions 𝒮 Γ ρ) (j : Bool) (hp : p ∈ 𝒮) : affine_row_derivative j p.2.1 ∈ theta_coordinate_value_pow_four_transform g r ∧
    is_admissible_matrix.co M (affine_row_derivative j p.2.1) (none, c₀) ≠ 0 ∧
      ∀ k, p.2.2 (cond j (I.u' k) (I.u k)) = F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) (affine_row_derivative j p.2.1) k := by
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul, -, iterate_ack_le_higher_ack⟩ := (C.homogeneous_system_of_integral_extension p hp).1
  cases j
  exacts [⟨a1, a3, fun c => (iterate_ack_le_higher_ack c).1⟩, ⟨a2, le_one_sub_inv_mul, fun c => (iterate_ack_le_higher_ack c).2⟩]
theorem affine_derivative_equivariant (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (scaled_det_eq_of_mem_span : analytic_continuation_condition_4) (C : ExtendedAuxiliaryPolynomialBounds I c₀ T ξ c Y LieBracketRetractConditions 𝒮 Γ ρ) (γ : Γ) (hp : p ∈ 𝒮) (j : Bool) :
    affine_row_derivative j (exists_rational_matrix_polynomials γ.1 p.2).1 = arithmeticAction_1 (ρ j γ).1 (affine_row_derivative j p.2.1) := by
  obtain ⟨δ, -, e, h⟩ := (scaled_det_eq_of_mem_span g r g r).2.1 _ _ ((C.commuting_span_involution_bound.grp γ).2.2 false) ((C.commuting_span_involution_bound.grp γ).2.2 true)
  have h1 := ((h_le_2310 _ p.2.1).2 γ.1 ((C.commuting_span_involution_bound.local_orbit_comparison.mem p hp).2 _ γ.2)).2.1
  have h2 := h _ (frame_representative_eq C false hp).1 _ (frame_representative_eq C true hp).1
  rw [← (C.commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).2, e, ← (C.commuting_span_involution_bound.grp γ).1, ← h1] at h2
  change (sym (act_on_analytic_coordinates γ.1 p.2.1)).submatrix _ _ = _
  rw [h2, diagonal_block_eq_cond]; cases j <;> rfl
theorem action_mul_apply (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (C : ExtendedAuxiliaryPolynomialBounds I c₀ T ξ c Y LieBracketRetractConditions 𝒮 Γ ρ) (x a : Γ) (hp : p ∈ 𝒮) :
    exists_rational_matrix_polynomials (x * a).1 p.2 = exists_rational_matrix_polynomials x.1 (exists_rational_matrix_polynomials a.1 p.2) :=
  Prod.ext ((((h_le_2310 _ p.2.1).2 a.1 ((C.commuting_span_involution_bound.local_orbit_comparison.mem p hp).2 _ a.2)).2.2.2 x.1).2) rfl
theorem leading_coordinate_ne_zero (C : ExtendedAuxiliaryPolynomialBounds I c₀ T ξ c Y LieBracketRetractConditions 𝒮 Γ ρ) (hp : p ∈ 𝒮) : p.1 none ≠ 0 := fun e =>
  (C.commuting_span_involution_bound.local_orbit_comparison.mem p hp).1 (by simp [complexify_polynomial_1, rename_option_variables, e])
theorem representation_congruent_one (C : ExtendedAuxiliaryPolynomialBounds I c₀ T ξ c Y LieBracketRetractConditions 𝒮 Γ ρ) (j : Bool) (γ : Γ) : congruent_at_prime 4 (algebraic_descent_of_valuation_tests (ρ j γ).1) 1 := fun a b =>
  dvd_trans (by norm_num) ((C.st j γ).2 a b)
theorem coordinate_mem_divisor_section_space_1 (D : IsHypersurfacePresentation I C' t S X Z T ξ ev N) (i : Fin m) : ξ i ∈ divisor_section_space_1 T := mem_of_nat_mul_mem D.mod.pos (D.mod.hs i).1
theorem exists_divisor_section_obstruction (D : IsHypersurfacePresentation I C' t S X Z T ξ ev N) (C : ExtendedAuxiliaryPolynomialBounds I c₀ T ξ c Y LieBracketRetractConditions 𝒮 Γ ρ) (hp : p ∈ 𝒮) : Is I C' X p.2.2 t ∧
    (∀ i, p.2.2 i ∈ divisor_section_space_1 p.1) ∧ ∀ Q : MvPolynomial (Fin m) ℤ, T 0 = ξ I.z * MvPolynomial.aeval ξ Q →
      p.1 none = p.2.2 I.z * MvPolynomial.aeval p.2.2 Q := by
  obtain ⟨-, φ, a, b⟩ := C.homogeneous_system_of_integral_extension p hp
  have b' : p.2.2 = _ := funext b
  refine ⟨b' ▸ realization_map φ (coordinate_mem_divisor_section_space_1 D) D.ty, fun i => ?_, fun Q hQ => ?_⟩
  · rw [a, b i]
    exact scalar_extension_condition_1.mem_iff_forall_valuation_subrings.2 fun O h h' => scalar_extension_condition_1.mem_iff_forall_valuation_subrings.1 (SiegelGeometry.weighted_degree_sequence_condition.R.map_mem_divisor_section φ (coordinate_mem_divisor_section_space_1 D i)) O
      (fun k => by simpa only [reindex_fin_succ_apply] using h (finSuccEquiv n k)) h'
  · have := reindex_fin_succ_apply (fun i => val φ (T i)) 0
    rw [finSuccEquiv_zero, ← a] at this
    rw [this, hQ, scalar_extension_condition_1.residue_congr_mul φ (coordinate_mem_divisor_section_space_1 D _) (scalar_extension_condition_1.aeval_mem_of_integral_coeffs _ (coordinate_mem_divisor_section_space_1 D) Q), scalar_extension_condition_1.place_aeval φ (coordinate_mem_divisor_section_space_1 D), b']
theorem sum_abs_tail_le (hi : lattice_span_valuation_bound) (lw : Lw g M) (D : IsHypersurfacePresentation I C' t S X Z T ξ ev N) (C : ExtendedAuxiliaryPolynomialBounds I c₀ T ξ c Y LieBracketRetractConditions 𝒮 Γ ρ) : ∃ e₀ : ℕ → ℕ,
    ∀ p ∈ 𝒮, ∀ (j : Bool) (L k E : ℕ) (a : IntegralLieBracketBasis (g + r)), 0 < L → ∑ i, |a (.inr (Fin.natAdd g i))| ≤ 4 * L * k →
      (t.isLeft ∨ e₀ k ≤ E) → p.1 none ^ E * lattice_span_locus_mono L c₀ (affine_row_derivative j p.2.1) a ∈ divisor_section_space_1 p.1 := by
  obtain ⟨e, hi⟩ := hi
  refine ⟨fun k => X * (e * (k ^ 2 + 1)), fun p hp j L k E a hL ha hE => scalar_extension_condition_1.mem_iff_forall_valuation_subrings.2 fun O h1 h2 => ?_⟩
  obtain ⟨ty, matrix_relation_of_mem, exists_monic_division_degree_bound⟩ := exists_divisor_section_obstruction D C hp
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := frame_representative_eq C j hp
  have mem : ∀ i, p.2.2 i ∈ O := fun i => scalar_extension_condition_1.mem_iff_forall_valuation_subrings.1 (matrix_relation_of_mem i) O h1 h2
  have le : ∀ i, O.valuation (p.2.2 i) ≤ 1 := fun i => (O.valuation_le_one_iff _).2 (mem i)
  have tez_100 : O.valuation (p.1 none) ≤ 1 := (O.valuation_le_one_iff _).2 (h1 _)
  have v2 : O.valuation 2 = 1 := SiegelGeometry.weighted_degree_sequence_condition.R.abs_val_eq_one_of_valuation_eq_one (b := 2⁻¹) ((O.valuation_le_one_iff _).2 (by simpa using h2 2))
    ((O.valuation_le_one_iff _).2 (by simpa using h2 2⁻¹)) (by norm_num)
  have key := fun B hB hU => hi g r M c₀ lw.1 (level_pos lw) _ p1 O B p2 v2 hB (fun c => projection_eq_of_bracket_eq_zero c ▸ mem _) hU L k a hL ha
  rw [← O.valuation_le_one_iff, map_mul, map_pow]
  rcases t with ⟨U, c₁⟩ | ⟨Z₀, o, c₁⟩
  · refine mul_le_one' (pow_le_one' tez_100 _) ((key 1 le_rfl ⟨U, ty.1, fun c hc => ?_⟩).trans_eq (one_pow _))
    rw [one_mul, ← projection_eq_of_bracket_eq_zero]
    cases j
    exacts [(valuation_eq_one_of_prod_eq_one (le _) (fun _ => le _) ty.2.1 hc).ge, (valuation_eq_one_of_prod_eq_one (le _) (fun _ => le _) ty.2.2.1 hc).ge]
  · obtain ⟨-, def_101, ist_100, -, matrix_criterion_of_valuation_reduction, -, parameter_product_le_1, ⟨U, u1, mem_subfield_of_algebraic_sequence⟩, -⟩ := ty
    obtain ⟨Q, -, hQ⟩ := D.div
    have wei_121 : 0 < O.valuation (p.1 none) ^ X := pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 (leading_coordinate_ne_zero C hp))) _
    have wz : O.valuation (p.1 none) ≤ O.valuation (p.2.2 I.z) := by
      rw [exists_monic_division_degree_bound Q hQ, map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (scalar_extension_condition_1.aeval_mem_of_integral_coeffs O mem Q))
    have := key _ ((one_le_inv₀ wei_121).2 (pow_le_one' tez_100 X)) ⟨U, u1, fun c hc => by
      have hc' := parameter_product_le_1 c (Finset.disjoint_left.1 mem_subfield_of_algebraic_sequence hc)
      have e1 : p.2.2 (cond j (I.u' c) (I.u c)) = p.2.2 (I.u c) := by cases j; exacts [rfl, matrix_criterion_of_valuation_reduction c]
      have e2 := congrArg O.valuation hc'.1
      rw [map_pow, map_mul, map_pow, SiegelGeometry.weighted_degree_sequence_condition.R.abs_val_eq_one_of_valuation_eq_one (le _) (le _) hc'.2, mul_one] at e2
      rw [le_inv_mul_iff₀ wei_121, mul_one, ← projection_eq_of_bracket_eq_zero, e1]
      calc _ ≤ O.valuation (p.2.2 I.z) ^ X := pow_le_pow_left' wz X
        _ ≤ O.valuation (p.2.2 I.z) ^ o c := pow_le_pow_right_of_le_one' (le _) (ist_100 c)
        _ ≤ _ := e2 ▸ (pow_le_pow_right_of_le_one' (le _) def_101).trans_eq (pow_one _)⟩
    refine (mul_le_mul' (pow_le_pow_right_of_le_one' tez_100 (hE.resolve_left (by simp))) this).trans_eq ?_
    rw [pow_mul, ← mul_pow, mul_inv_cancel₀ wei_121.ne', one_pow]
end
end is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
