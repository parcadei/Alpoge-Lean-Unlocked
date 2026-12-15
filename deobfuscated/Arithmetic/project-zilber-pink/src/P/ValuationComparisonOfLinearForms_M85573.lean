import P.ExistsNormalizedGenericPoint_M39023
import P.ExistsDerivativeOfVanishing_M81738
import P.MatrixActionMemOfMapsLe_M88026
import P.CoordinateDerivativeOfSimpleRoot_M90482

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4
open SiegelGeometry Matrix Complex MvPolynomial ConePolynomialRelations
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem valuation_comparison_of_linear_forms (f : ThetaLevelHypotheses) : projective_image_growth_condition_1 := by
  intro g M 𝒯 𝔉 c b C hl hG hA hb hM hm hc h_loc_10644 h_arg_12677 hS hX hC Γ hΓ V hV
  classical
  have orbit_height := f.siegel_finite_family g M 𝒯 hl
  have commuting_matrix_polynomial_relation := f.siegel_polynomial_condition g M 𝒯 hl hG
  have hno := (f.siegel_finiteness _ _ _ _ _ orbit_height).1
  refine ⟨exists_derivative_of_vanishing hno ((f.siegel_polynomial_condition_7 g M 𝒯 hl Γ hΓ V).1 hV).1, fun δ D e K he hK h_loc_11894 => ?_⟩
  have hK' : finite_family_element.bounded_degree_field_condition D K.toSubfield := by
    obtain ⟨r, t, K₀, a1, a2, a3, rfl⟩ := hK
    exact ⟨r, t, a1, fun i => K₀.algebraMap_mem ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, K₀, a2, a3, subset_rfl⟩
  have first_period_eq := hl.1
  have hz : 0 < 2 * M ^ 2 := by positivity
  have hζ : dou_100 M ^ (2 * M ^ 2) = 1 := by
    have : (M : ℂ) ≠ 0 := by exact_mod_cast first_period_eq.ne'
    rw [dou_100, ex, ← Complex.exp_nat_mul]
    refine Eq.trans (congrArg _ ?_) Complex.exp_two_pi_mul_I
    push_cast
    field_simp
  have hX' : ∀ d, ∀ p ∈ exi_130 g, F.complex_polynomial_ideal_degree_condition ⊥ d (number_field_evaluation_estimate M p) → ∃ N ≤ b * d ^ b, bounded_witt_lifts M (witt_lift_neighborhood M p) N := fun d p hp hd => by
    obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hX d p hp hd
    exact ⟨n, h4, (((f.siegel_polynomial_condition_8 g _ 𝒯 hl).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩
  have hcard : Fintype.card (FiniteRelationWitnesses g M) = M ^ (2 * g) := by simp [two_mul]
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, h_loc_20248, h_loc_7277⟩ := adjoint_lie_word_functional.exists_common_power_bound hb hM hm
  have analytic_polynomial_condition_of_special_linear : 0 < b := by omega
  have hnum := fun e (he : 0 < e) => adjoint_lie_word_functional.scale_separation_estimates_1 (C := (trace_span_of_paired_scalars g M).index * C (δ + 1) (2 * (8 * e * b)) * b)
    (c := C (δ + 1) (16 * b * e) + 1) analytic_polynomial_condition_of_special_linear he hK'.localized_indicator_weight_sub_eq hz (Nat.succ_pos _) (by
      rw [show 2 * (8 * e * b) = 16 * b * e by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul ((witt_substitution_bound f.binary_map_property_1 f.matrix_nondegenerate hl).trans u1) mem_subfield_of_algebraic_sequence) (Nat.le_succ _)) triple_sub_one_mul_eq_zero u4 h_loc_20248
  have hO := fun e (he : 0 < e) => reduction_of_period_matrix (δ := δ + 1) (n := 8 * e * b) f hl hA h_loc_10644 h_arg_12677 hS analytic_polynomial_condition_of_special_linear (by positivity) hC
  obtain ⟨d₀, n₀, a1, -, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := hnum e he
  obtain ⟨d₁, -, -, blm_100, def_100, -⟩ := hnum 1 one_pos
  have h_loc_20465 := finite_family_element.orbit_family_card_le f orbit_height commuting_matrix_polynomial_relation hz hζ hK' h_loc_11894 analytic_polynomial_condition_of_special_linear hX' (hO e he) a3 a1 le_one_sub_inv_mul
  rw [hcard] at h_loc_20465
  have hω := adjoint_lie_word_functional.constant_le_scale_pow he (iterate_two_pow_le_ack.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (adjoint_lie_word_functional.omega_le_degree_mul_pow h_loc_7277 (Nat.succ_pos _)) _)))
  have hfin : {W | F.domain_pair_condition (exi_130 g) (F.exists_valuation_comparison_family (number_field_evaluation_estimate M)) (dyadic_derivation_condition (trace_span_of_paired_scalars g M)) V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (M ^ (2 * g) + 1) ^ (M ^ (2 * g) + 3) + 1)
    have := h_loc_20465 s fun W hW => h1 hW
    omega
  obtain ⟨-, -, hidx, -, nonvanishing_on_closed_ball_of_frequently, hinv, -, -⟩ := f.binary_map_property_1 g M 𝒯 hl
  have hq := fun W' => GroupActions.subalgebra_orbit_invariance (a := fun (γ : GermExpressionBound g) τ => arithmeticAction_1 γ.1 τ) (W' := W') (f.siegel_polynomial_condition_7 g M 𝒯 hl Γ hΓ) f.symplectic_shift hno
    (fun τ hτ => ⟨arithmetic_action_one_eq_id f.matrix_nondegenerate τ, fun γ _ => ⟨matrix_action_mem_of_maps_le f.matrix_nondegenerate γ hτ, fun δ _ => arithmetic_action_mul_1 f.matrix_nondegenerate δ γ hτ⟩⟩)
    (fun W hW => ⟨orbit_of_closed_set f.matrix_nondegenerate hidx hinv Γ hW, fun γ _ => nonvanishing_on_closed_ball_of_frequently γ W hW⟩)
    (fun S hS γ _ => (f.siegel_polynomial_condition_8 g M 𝒯 hl).2.1 S hS γ) (exists_trace_span_transform f.matrix_nondegenerate hl hΓ)
    (f.finite_place_chordal_laws _ _ _ _ _ _ _ _ _ orbit_height commuting_matrix_polynomial_relation).1 hV
  have hsub : {W | domain_pair_condition (filtered_piece_le_homogeneous_image Γ) Γ V W} ⊆ mem_of_iterate_smul_relation Γ '' {W | F.domain_pair_condition (exi_130 g) (F.exists_valuation_comparison_family (number_field_evaluation_estimate M)) (dyadic_derivation_condition (trace_span_of_paired_scalars g M)) V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, le_trans (Nat.cast_le.2 ?_) hω, fun W' hW' => ⟨fun j => ?_, ?_⟩⟩
  · refine ((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans ?_
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (h_loc_20465 _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · obtain ⟨s, hs⟩ : ∃ s : Finset (Set (WittCoordinateLift g)), ∀ W, W ∈ s ↔ F.domain_pair_condition (exi_130 g) (F.exists_valuation_comparison_family (number_field_evaluation_estimate M)) (dyadic_derivation_condition (trace_span_of_paired_scalars g M)) V W ∧
        F.dim (exi_130 g) (F.exists_valuation_comparison_family (number_field_evaluation_estimate M)) W = dim (filtered_piece_le_homogeneous_image Γ) W' :=
      ⟨hfin.toFinset.filter fun W => F.dim (exi_130 g) (F.exists_valuation_comparison_family (number_field_evaluation_estimate M)) W = dim (filtered_piece_le_homogeneous_image Γ) W', fun W =>
        Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
    choose! P p1 p2 projection_eq_of_bracket_eq_zero using fun W hW =>
      (finite_family_element.exists_nonzero_vanishing_chart_polynomial f orbit_height commuting_matrix_polynomial_relation hz hζ hK' h_loc_11894 analytic_polynomial_condition_of_special_linear hX' (hO e he) a3 ((hs W).1 hW).1 ((hs W).1 hW).2).1 j
    choose! k shifted_commutator_sandwich_eq_zero mul_106 using fun W hW => (p2 W hW).1
    refine ⟨_, ∏ W ∈ s, P W, hω, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, ?_, IsHomogeneous.prod s P k mul_106⟩,
      local_approximation_bound.coeff_prod_mem_subfield (K := K.toSubfield) s P fun W hW => (p2 W hW).2⟩, fun τ hτ => ?_⟩
    · rw [hcard] at shifted_commutator_sandwich_eq_zero
      exact (Finset.sum_le_card_nsmul _ _ _ shifted_commutator_sandwich_eq_zero).trans (Nat.mul_le_mul_right _ (h_loc_20465 s fun W hW => ((hs W).1 hW).1))
    · obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
      rw [map_prod]
      exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (projection_eq_of_bracket_eq_zero W ((hs W).2 ⟨h1, h3⟩) τ h2)
  · obtain ⟨W, h1, -, h3⟩ := (hq W' hW').1
    obtain ⟨p, -, h4, N, h5, abv_100⟩ := (finite_family_element.exists_nonzero_vanishing_chart_polynomial f orbit_height commuting_matrix_polynomial_relation hz hζ hK' h_loc_11894 analytic_polynomial_condition_of_special_linear hX' (hO 1 one_pos) def_100 h1 rfl).2
    refine ⟨_, h3 _ h4, theta_level_transform_bound f hl hΓ (fun τ hτ => (h_loc_10644 τ hτ).imp fun _ => h_arg_12677 _) hS abv_100 ?_⟩
    exact_mod_cast (adjoint_lie_word_functional.scaled_square_le_power_bound analytic_polynomial_condition_of_special_linear hK'.localized_indicator_weight_sub_eq (Nat.succ_pos _) mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero blm_100 h5).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (adjoint_lie_word_functional.omega_le_degree_mul_pow h_loc_7277 (Nat.succ_pos _))) _)

end PolynomialMatrix_4
