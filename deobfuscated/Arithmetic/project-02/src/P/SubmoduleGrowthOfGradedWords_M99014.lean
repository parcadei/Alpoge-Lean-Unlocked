import P.Bounded_M94421

noncomputable section
namespace w_arith.UniformTestBounds.separates_subsets
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor

theorem submodule_growth_of_graded_words (h : ValuativeSpanBounds) : submodule_growth_condition := by
  intro K L _ _ _ _ _ _ Φ Φ' d S S' hO U hU
  let W : ValuationSubring K := U.comap (algebraMap K L)
  have norm_bound_operator_action : UniformSectionFrameBounds W U := fun _ => Iff.rfl
  have rat : ∀ V : ValuationSubring L, (∀ a ∈ W, algebraMap K L a ∈ V) → cartier_image_condition V := fun V hV q => by
    rw [← map_ratCast (algebraMap K L)]
    exact hV _ ((norm_bound_operator_action _).1 (by rw [map_ratCast]; exact hU q))
  have hW : cartier_image_condition W := fun q => (norm_bound_operator_action _).1 (by rw [map_ratCast]; exact hU q)
  obtain ⟨j, hj, η, γ, h_loc_12205, eη, up⟩ := h.finite_number_field_condition_5 K L Φ d S W U hW norm_bound_operator_action
  obtain ⟨s, γ', sU, ⟨x₀, m₀, d₀⟩, low⟩ := h.arithmetic_polynomial_condition_38 K L Φ' d S' U hU
  have le : ∀ V a a', S.Pol_100 V a → S'.Pol_100 V a' → (S.Le S' V ↔ V.valuation a ≤ V.valuation a') :=
    fun V a a' p p' => (h.uniform_basis_bound_1 L V _ _ _ _ _ a Φ.pos S.ideal_finset_identity p).2 _ _ _ _ _ a' Φ'.pos S'.ideal_finset_identity p'
  have n' : γ' ≠ 0 := (low U hU sU).1.1
  have mem : ∀ V : ValuationSubring L, η / γ' ^ j ∈ V ↔ V.valuation η ≤ V.valuation γ' ^ j := fun V => by
    rw [← V.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 (by simpa using n')) _)]
  rw [le U γ γ' h_loc_12205 (low U hU sU).1, ← pow_le_pow_iff_left₀ zero_le zero_le hj.ne', ← eη, ← mem]
  refine h.finite_valuation_condition_28 K L W hW U s _ norm_bound_operator_action sU ⟨x₀, m₀, fun a => d₀ ?_⟩ (fun O o scheme_over_field => ?_) fun V sV x m mv => ?_
  · obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one K x₀
      (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible a.isIntegral))
    exact d.map_algebraMap c
  · obtain ⟨a, uniform_bound_self_adjoint_integral_matrix, la⟩ := up O fun a _ => o a
    exact (mem O).2 (la.trans (pow_le_pow_left₀ zero_le
      ((le O a γ' uniform_bound_self_adjoint_integral_matrix (low O (rat O fun a _ => o a) scheme_over_field).1).1 (hO O o)) j))
  · have c : ∀ a ∈ W, algebraMap K L a ∈ V.V := fun a => (V.above a).2
    obtain ⟨a, uniform_bound_self_adjoint_integral_matrix, la⟩ := up V.V c
    obtain ⟨b, v, exists_subst_hom_preserving_constant, lb⟩ := h.power_series_of_small_linear_coeffs K L Φ d S V.V (rat _ c)
    obtain ⟨has_deriv_at_linear_exp_action, exists_monic_division_degree_bound, -⟩ := h.derive K L W hW d (fun e => d₀ (by simp [e])) V x mv
    have := (V.V.valuation_le_one_iff _).2 (exists_monic_division_degree_bound v)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using has_deriv_at_linear_exp_action))] at this
    refine (mem _).2 (la.trans (pow_le_pow_left₀ zero_le ?_ j))
    exact ((h.uniform_basis_bound_1 L _ _ _ _ _ _ a Φ.pos S.ideal_finset_identity uniform_bound_self_adjoint_integral_matrix).1 b exists_subst_hom_preserving_constant).trans_le
      (lb.trans (this.trans ((low _ (rat _ c) sV).2 x m)))

end w_arith.UniformTestBounds.separates_subsets
