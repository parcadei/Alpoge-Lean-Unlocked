import P.CoreHypothesis_M21264
import P.NormalizedLieMatrixBound_M22185
import P.MatrixActionMemOfMapsLe_M10249
import P.MatrixActionMemOfMapsLe_M88026

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.X
open SiegelGeometry MvPolynomial ConePolynomialRelations
variable {g M : ℕ}

theorem projection_add_of_disjoint {ι : Type} {δ : ℕ} (Z : ι → Set (WittCoordinateLift g)) (h : ∀ i, is_bounded_polynomial_ideal Set.univ M δ (Z i)) (s : Finset ι) :
    is_bounded_polynomial_ideal Set.univ M (s.card * δ) (⋃ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨{1}, by rintro _ rfl; exact ⟨⟨0, zero_le, isHomogeneous_one _ _⟩, fun _ => trivial⟩, by simp⟩
  | insert a s ha ih =>
    obtain ⟨𝒢, a1, a2⟩ := ih
    obtain ⟨𝒢', evr_100, blm_100⟩ := h a
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, a2, blm_100]
    refine ⟨{R | ∃ P ∈ 𝒢, ∃ Q ∈ 𝒢', R = P * Q}, ?_, Set.ext fun τ => ⟨?_, fun c => ?_⟩⟩
    · rintro _ ⟨P, hP, Q, hQ, rfl⟩
      obtain ⟨m, m1, dot_product_singleton_words⟩ := (a1 P hP).1
      obtain ⟨n, n1, power_growth_estimate_of_le_pow⟩ := (evr_100 Q hQ).1
      exact ⟨⟨m + n, by rw [add_mul, one_mul]; exact add_le_add m1 n1, dot_product_singleton_words.mul power_growth_estimate_of_le_pow⟩, fun _ => trivial⟩
    · rintro (c | c) <;> refine ⟨c.1, ?_⟩ <;> rintro _ ⟨P, hP, Q, hQ, rfl⟩ <;> rw [map_mul]
      exacts [mul_eq_zero_of_right _ (c.2 Q hQ), mul_eq_zero_of_left (c.2 P hP) _]
    · refine or_iff_not_imp_left.2 fun d => ⟨c.1, fun P hP => by_contra fun e => d ⟨c.1, fun Q hQ => ?_⟩⟩
      exact (mul_eq_zero.1 ((map_mul _ P Q).symm.trans (c.2 _ ⟨P, hP, Q, hQ, rfl⟩))).resolve_left e

theorem theta_level_realization_bound (f : ThetaLevelHypotheses) {𝒯} (hl : Sig_100 g M 𝒯) {Γ : Subgroup (GermExpressionBound g)} (hΓ : ∀ γ : GermExpressionBound g, congruent_at_prime M γ.1 1 → γ ∈ Γ) {ω R : ℕ}
    (hR : ContainsSpecialLinear_1 R) (hM : M ^ (2 * g) ≤ R) (hM' : M ≤ R) (hω : ω ≤ R) {W : Set (WittCoordinateLift g)} (hW : matrix_domain_condition (filtered_piece_le_homogeneous_image Γ) W)
    (hd : complex_set_ideal_degree_condition Set.univ M (dim (filtered_piece_le_homogeneous_image Γ) W) ω W) : is_bounded_polynomial_ideal Set.univ M (exists_ring_maps_with_nilpotent_images 12 R) W := by
  classical
  have hno := (f.siegel_finiteness _ _ _ _ _ (f.siegel_finite_family g M 𝒯 hl)).1
  obtain ⟨-, -, hidx, -, nonvanishing_on_closed_ball_of_frequently, hinv, -, -⟩ := f.binary_map_property_1 g M 𝒯 hl
  have ia : GroupActions.is_invariant_set (fun (γ : GermExpressionBound g) τ => arithmeticAction_1 γ.1 τ) Γ (exi_130 g) := fun τ hτ =>
    ⟨arithmetic_action_one_eq_id f.matrix_nondegenerate τ, fun γ _ => ⟨matrix_action_mem_of_maps_le f.matrix_nondegenerate γ hτ, fun δ _ => arithmetic_action_mul_1 f.matrix_nondegenerate δ γ hτ⟩⟩
  have definable_of_prime_presentations : GroupActions.invariant_function_family (fun (γ : GermExpressionBound g) τ => arithmeticAction_1 γ.1 τ) Γ (exi_130 g) (F.exists_valuation_comparison_family (number_field_evaluation_estimate M)) := fun W hW =>
    ⟨orbit_of_closed_set f.matrix_nondegenerate hidx hinv Γ hW, fun γ _ => nonvanishing_on_closed_ball_of_frequently γ W hW⟩
  obtain ⟨Y, hY, rfl⟩ := GroupActions.exists_ambient_component (f.siegel_polynomial_condition_7 g M 𝒯 hl Γ hΓ) f.symplectic_shift hno ia definable_of_prime_presentations hW
  have hs := GroupActions.closed_subset_cone hY.1
  have e : dim (filtered_piece_le_homogeneous_image Γ) _ = U.mollify_support_and_fderiv M Y := GroupActions.dim_saturation_eq (f.siegel_polynomial_condition_7 g M 𝒯 hl Γ hΓ) f.symplectic_shift hno ia definable_of_prime_presentations hY
  rw [e] at hd
  have c := U.polynomial_degree_condition_11.subspace_height_estimate f.complex_norm_data f.siegel_field f.siegel_finiteness f.siegel_finite_family hl hR hM hω hY fun c => by
    obtain ⟨n, P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := hd c
    exact ⟨n, P, p1, p2, projection_eq_of_bracket_eq_zero, fun τ h => transpose_mul_form_eq_form_mul τ (GroupActions.subset_lattice_closure ia hs h)⟩
  have := Fintype.ofFinite (GermExpressionBound g ⧸ trace_span_of_paired_scalars g M)
  have st : ∀ s ∈ trace_span_of_paired_scalars g M, ∀ τ ∈ Y, arithmeticAction_1 s.1 τ ∈ Y := fun s h τ h' => (hinv Y hY.1).le ⟨s, h, τ, h', rfl⟩
  obtain ⟨𝒢, a1, a2⟩ := projection_add_of_disjoint (fun q : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M => arithmeticAction_1 q.out.1 '' Y) (fun q => bounded_ideal_action_image f.binary_map_property_1 f.matrix_nondegenerate hl _ c)
    (Finset.univ.filter fun q => ∃ γ ∈ Γ, q = γ)
  refine ⟨𝒢, fun P h => ?_, Eq.trans (Set.ext fun τ => ?_) a2⟩
  · obtain ⟨⟨n, a, b⟩, d⟩ := a1 P h
    refine ⟨⟨n, a.trans (Le.mul (j := 11) (Le.hei_100 ((Finset.card_le_univ _).trans
      (Nat.card_eq_fintype_card.symm.trans_le (witt_substitution_bound f.binary_map_property_1 f.matrix_nondegenerate hl))) ?_) (fun _ => le_rfl) hR), b⟩, d⟩
    exact Le.pow (j := 9) (Le.mul (j := 8) (.measure_singleton_eq_zero hM) (Le.mul (j := 7) .exists_exponential_counting_parameters (Le.pow (j := 5) (.measure_singleton_eq_zero hM') .exists_exponential_counting_parameters)))
      (.measure_singleton_eq_zero hM)
  · simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨γ, h, τ', h', rfl⟩
      obtain ⟨s, k⟩ := QuotientGroup.mk_out_eq_mul (trace_span_of_paired_scalars g M) γ
      refine ⟨γ, ⟨γ, h, rfl⟩, _, st _ (inv_mem s.2) τ' h', ?_⟩
      rw [← arithmetic_action_mul_1 f.matrix_nondegenerate _ _ (hs h'), k, mul_inv_cancel_right]
    · rintro ⟨_, ⟨γ, h, rfl⟩, τ', h', rfl⟩
      obtain ⟨s, k⟩ := QuotientGroup.mk_out_eq_mul (trace_span_of_paired_scalars g M) γ
      exact ⟨γ, h, _, st _ s.2 τ' h', by rw [k, arithmetic_action_mul_1 f.matrix_nondegenerate _ _ (hs h')]⟩

theorem core_of_analytic_polynomial_hypotheses (f : ThetaLevelHypotheses) (hg : analytic_number_field_condition_1) (h : residue_model_polynomial_vector_condition) : core_hypothesis_3 :=
  fun g M h0 h1 Γ hΓ V hV δ D K hK hc W hW =>
  theta_level_realization_bound f (hg g M h0 h1).field_tower_polynomial_criterion hΓ (ω := characteristic_locus g M δ 1 * D) (Nat.le_add_left _ _)
    (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)) hW.1
    fun c => by
      obtain ⟨n, P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := (((h g M h0 h1 Γ hΓ V hV).2 δ D 1 K one_pos hK hc).2.2 W hW).1 c
      exact ⟨n, P, by rwa [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul] at p1, p2, ⟨projection_eq_of_bracket_eq_zero.1, fun _ => trivial⟩, transpose_mul_form_eq_form_mul⟩

end PolynomialMatrix_4.X
