import P.ExistsIndependentSubfamilySpanEq_M22478

namespace w_arith.UniformTestBounds
open has_bounded_polynomial_representation.V IsLocalRing ValuationSubmonoids

theorem integral_valuation_of_field_derivation (h : IntermediateFieldDerivation) : valuation_approximation_condition := by
  intro K L _ _ _ _ _ _ W hW f hf U hU
  obtain ⟨_, _, hV, hb, -⟩ := h.basic K L W hW
  obtain ⟨-, -, ci, -, -, -, -, cl, -⟩ := h.closure K L W hW f hf
  refine ⟨?_, exists_local_coordinate_inverse, log_height_le_of_local_bounds hU, fun _ => inv_mem_of_valuation_eq_one_1, fun _ => coordinate_constraint_closed, fun m => ?_, fun m x hx => ?_,
    fun U' hU' => valuation_inclusion_iff hU hU', fun f' _ h' => ?_⟩
  · rintro φ (rfl | rfl) hφ x
    · exact (mem_of_uniform_section_bounds hφ).trans (exists_congr fun _ => and_assoc)
    · rw [← exists_local_coordinate_inverse]
      exact (mem_of_uniform_section_bounds hφ).trans (exists_congr fun _ => and_assoc)
  · refine le_antisymm (log_height_le_of_local_bounds hU) fun x hx => (mem_of_uniform_section_bounds m.1).2 ?_
    exact (cl ⟨U, hU, f, m⟩ m x hx).imp fun _ => and_assoc.2
  · refine integral_polynomial_extension_lemma hU (log_height_le_of_local_bounds hU hx) fun homogeneous_relation_matrix => ?_
    obtain ⟨V, rfl⟩ : ∃ V : ValuationExtensionWithFrame L W, V.V = U := ⟨⟨U, hU, x, homogeneous_relation_matrix⟩, rfl⟩
    obtain ⟨_, -, mt, -⟩ := hV V
    obtain ⟨φ, hφ, e', e⟩ := exists_independent_subfamily_span_eq W V.V f
    have h_measurable_11 : ¬ TranslatedFrame K V.V φ := by
      rcases e' with rfl | rfl
      · exact m
      · exact fun c => m (show V ∈ exists_bounded_irreducible_cover W f from ci ▸ c)
    obtain ⟨a, ha⟩ := not_not.1 (transcendental_iff_not_mem_range.not.1 ((mt φ).not.1 h_measurable_11))
    have alg : ∀ y ∈ preserves_product_and_polynomial_of_approx W.toSubring φ, IsAlgebraic (ResidueField W) (V.dist_le_of_rare_residue_error y) := fun y hy => by
      by_contra c
      obtain ⟨P, hP⟩ := exists_of_prescribed_valuation c
      obtain ⟨norm_bound_operator_action, hr⟩ := hb ⟨V, P⟩
      exact hP ((hr y).2.1.1 (mem_of_section_frame norm_bound_operator_action ((hr φ).2.1.2 ⟨hφ, ha ▸ valuation_algebra_map_le_one_3 P a⟩) hy)).2
    obtain ⟨s, hs, hs'⟩ := (mem_of_uniform_section_bounds hφ).1 (e _ ▸ hx)
    have s0 : s ≠ 0 := fun z => by simpa [z] using hs.2
    refine (mt x).1 homogeneous_relation_matrix ?_
    rw [← mul_div_cancel_left₀ x s0, V.reduction_div_of_unit (mem_of_section_frame hU hφ hs') hs.2, div_eq_mul_inv]
    exact (alg _ hs').mul (alg _ hs.1).inv
  · have le : exists_column_choice_for_det_product W f' U ≤ exists_column_choice_for_det_product W f U := h'.elim (valuation_domain_mono hU) fun c => exists_local_coordinate_inverse.ge.trans (valuation_domain_mono hU c)
    exact ⟨le, fun U' hU' e => (valuation_inclusion_iff hU hU').2 fun x hx => (valuation_inclusion_iff hU hU').1 e x (le hx)⟩

end w_arith.UniformTestBounds
