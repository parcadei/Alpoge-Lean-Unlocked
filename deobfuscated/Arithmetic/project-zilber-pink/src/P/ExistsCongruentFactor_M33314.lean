import P.ExistsQuarticDuplicationMatrix_M87029

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.fib_100.int_102
open Matrix Module finite_scale_index.L finite_scale_index.IsHypersurfacePresentation

theorem exists_congruent_factor (m0 : integer_exponent_data) (conjugate_witt_matrix_relation : analytic_compatibility_2) (sp : tagged_matrix_inverse_separation_condition) (hx : analytic_polynomial_bound_condition_1) (transfer_invariant_valuation_predicate : analytic_polynomial_hypothesis_4) (comm : graded_fraction_analytic_extension_condition) : siegel_uniformization_of_galois_compatibility := by
  intro D D' T T' σ α y y' y'' u v pa h m m'
  obtain ⟨U, c, c', t⟩ := (sp D).1
  have hd : ∀ a ∈ D.exists_common_valuation_denominator U, ∀ x ∈ D'.X, centralizes_rational_vector D' x (α *ᵥ a) := fun a p x q => by
    obtain ⟨z, s, rfl⟩ := (bijective_mul_vec_and_image_cover h).2 q
    exact centralizes_map h.2.2.1 ((c' a).1 p z s)
  obtain ⟨β, lie_hom_of_commutator, rk, li, -, z, r⟩ := exists_quartic_duplication_matrix m0 conjugate_witt_matrix_relation hx transfer_invariant_valuation_predicate pa h.2.2 m m' c c' t fun a p => ⟨_, projective_chart_of_centralizes m' (hd a p)⟩
  obtain ⟨-, a', -, eventually_one_le_weighted_norm_sq, -⟩ := T.wf _ _ _ _ m
  obtain ⟨-, b', -, commuting_span_involution_bound, -⟩ := T'.wf _ _ _ _ m'
  obtain ⟨β', i, -⟩ := exists_inverse_with_denominator_1 (rk.trans h.1) h.2.1
  have e : y'' = exists_positive_trace_ratio β *ᵥ y' := sub_eq_zero.1 (eq_zero_of_ad_eq_zero D'.mem (exists_endomorphism_of_transcendence_basis fun s x => by
    rw [show _ *ᵥ x = 0 from ad_mem_of_mem_derivation_residue (W := ⊥) (fun x _ => ?_) x mem_derivation_residue_set_top, zero_mulVec]
    obtain ⟨a, p, b, q, f⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := β' *ᵥ x)))
    have g : α *ᵥ b = β *ᵥ b := modulus_inj (by
      rw [← (mul_vec_skew_adjoint_eq commuting_span_involution_bound).1 (projective_chart_of_centralizes m' (hd b q)), ← skew_adjoint_equivariant, mulVec_mulVec, (scaled_compatibility_iff_intertwines eventually_one_le_weighted_norm_sq commuting_span_involution_bound).1 li, ← mulVec_mulVec,
        (mul_vec_skew_adjoint_eq eventually_one_le_weighted_norm_sq).1 (projective_chart_of_centralizes m ((c' b).1 q)), skew_adjoint_equivariant])
    rw [← one_mulVec x, ← i, ← mulVec_mulVec, ← f, mulVec_add, perfect_field_map_add, mulVec_add, show _ *ᵥ cartier_operator_of_perfect_field _ = 0 from z a p, ad_sub_1,
      sub_mulVec, show _ *ᵥ cartier_operator_of_perfect_field _ = 0 from centralizes_map lie_hom_of_commutator ((c' b).1 q y' a'), ← g, show _ *ᵥ cartier_operator_of_perfect_field _ = 0 from hd b q y'' b', sub_zero,
      add_zero]
    exact zero_mem _))
  obtain ⟨hb, r⟩ := r e
  have iso : D.OrderedFamilyIso D' β := ⟨rk.trans h.1, h.2.1, hb⟩
  refine ⟨β, iso, li, e, fun M p => ?_⟩
  obtain ⟨M', p', d, k⟩ := (comm D D' β iso).2 (3 * M) (by omega)
  have d3 : 3 ∣ M' := (Dvd.intro _ rfl).trans d
  refine ⟨M', p', fun x x' q => ?_⟩
  obtain ⟨x₁, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := r M' p' x (T.wf _ _ _ _ q.choose_spec.1).1
  obtain ⟨γ, g, _, rfl, rfl⟩ := (((m0 D T σ y y' u m).2.2.2 M' x x₁ p' d3 bracket_quadratic_form_le).2 x x' q).1 (local_approximation_bound.subset_group_saturation _ _ rfl)
  obtain ⟨γ', g', f⟩ := k γ g
  obtain ⟨w, n, s⟩ := ((m0 D' T' σ _ _ v m').2.2.2 M' _ _ p' d3 definable_formula_exists_arrays).1 M ((Dvd.intro_left _ rfl).trans d)
  obtain ⟨g1, g2⟩ := ((canonical_heights D' _).1 γ').1 g'
  rw [← local_approximation_bound.action_matrix_mul_vec, mulVec_mulVec, ← matrix_transform_mul_1, ← f, matrix_transform_mul_1, ← mulVec_mulVec, local_approximation_bound.action_matrix_mul_vec]
  refine ⟨_, ((m0 D' T' σ _ _ w n).2.2.1 γ' (((canonical_heights D' 3).1 γ').2 ⟨g1, conjugate_period_lattice_of_dvd_1 (Dvd.intro _ rfl) g2⟩)).1, ?_⟩
  rw [← one_mul (v M)]
  exact conjugate_period_lattice_mul (conjugate_period_lattice_of_dvd_1 (Dvd.intro_left _ rfl) g2) s

end finite_scale_index.fib_100.int_102
