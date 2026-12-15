import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem matrix_valuation_finite_comparison : matrix_valuation_bound_7 := by
  intro T hD L Ω F _ _ _ _ _ _ t hB X b S M hM U μ mu_ne_zero μ1 h
  obtain ⟨S', M', e, h', p1, -, p2, projection_eq_of_bracket_eq_zero⟩ := T.drop L Ω F t hB X b S M hM U h.finite_valuation_data_1
  have out : ∀ i, e.ι i ∉ U := fun i => (p1 _).mpr ⟨i, rfl⟩
  obtain ⟨nd, dg⟩ := hD L Ω F S S' M M' e U h.two p2 out
  have sk := T.loc.skel L S
  have h_loc_22923 := T.loc.skel L S'
  have ou : ∀ β, (e.up β).1 ∉ U := fun β => e.fst β ▸ out _
  have exists_continuous_polynomial_divided_difference : ∀ β : S'.monodromy_comparison_condition, S'.d β.1 = S.d (e.up β).1 := fun β => by rw [e.fst, dg]
  have hS : S'.valuative_submodule_condition := ⟨fun i => by rw [dg, ← e.prime_matrix_condition_of_siegel_geometry]; exact h.map_aeval_eq_aeval_map_of_compatible _, fun β hβ => by
    rw [exists_continuous_polynomial_divided_difference, exists_continuous_polynomial_divided_difference, p2]
    exact h.alt _ ((nd β).mp hβ) (ou β)⟩
  have ope_100 : ∀ β ∈ S'.filtration_data_of_injective_cast, (S.adj_100 (e.up (S'.adj_100 β))).1 ∈ U ↔ (S.adj_100 (e.up β)).1 ∈ U := fun β hβ => by
    rw [p2, FiniteFieldFamily.next]
    split_ifs with h1
    · obtain ⟨f1, -, -, lie_bracket_matrix_intertwine⟩ := sk.2.2.2.1 _ ((nd β).mp hβ) (h.two _ h1)
      rw [(lie_bracket_matrix_intertwine _ (S.adjoint_mem_iff.mpr f1)).mpr (.inr rfl)]
    · rw [S.pointwise_refl_eq_1]
      exact iff_of_false (ou β) h1
  have en : ∀ β ∈ S'.level_seven_fiber_relations, e.up β ∈ S.level_seven_fiber_relations := fun β hβ => by
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hβ
    exact Finset.mem_filter.mpr ⟨(nd β).mp a1, exists_continuous_polynomial_divided_difference β ▸ a2⟩
  have ha : ∀ β ∈ S'.level_seven_fiber_relations, S'.nonproportional_of_distinct_unit_residues β ∈ S'.level_seven_fiber_relations ∧
      ((S.adj_100 (e.up β)).1 ∈ U ↔ (S.adj_100 (e.up (S'.nonproportional_of_distinct_unit_residues β))).1 ∉ U) := fun β hβ => by
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hβ
    obtain ⟨v2, e2⟩ := (h_loc_22923.2.2.2.2.1 hS β a1).2 hβ
    obtain ⟨f1, f2, -, lie_bracket_matrix_intertwine⟩ := h_loc_22923.2.2.2.1 β a1 v2
    have def_101 := S'.adjoint_mem_iff.mpr a1
    have ist_100 := S'.adjoint_mem_iff.mpr f1
    refine ⟨e2, ?_⟩
    rw [← ope_100 β a1, ← ope_100 _ f1]
    refine h.one _ ((nd _).mp def_101) _ ((nd _).mp ist_100) (fun h1 => f2 (S'.adjoint_relation_injective_1 (e.up.injective h1)).symm)
      (by rw [e.fst, e.fst, (lie_bracket_matrix_intertwine _ ist_100).mpr (.inr rfl)]) (ou _) ?_
    rw [← exists_continuous_polynomial_divided_difference]
    exact (hS.2 _ def_101).mpr (by rwa [S'.pointwise_refl_eq_1])
  refine ⟨S', M', S'.level_seven_fiber_relations.filter fun β => (S.adj_100 (e.up β)).1 ∈ U, h', hS, ⟨Finset.filter_subset _ _, fun β hβ => ?_⟩,
    ⟨mu_ne_zero, μ1⟩, fun β hβ => ?_⟩
  · simp only [Finset.mem_filter (s := S'.level_seven_fiber_relations), hβ, (ha β hβ).1, true_and]
    exact (ha β hβ).2
  · obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hβ
    have a3 := (ha β a1).2.mp a2
    have l1 := h.len _ (en β a1)
    have exists_square_decomposition_of_quartic := h.len _ (en _ (ha β a1).1)
    have n1 := (Finset.mem_filter.mp a1).1
    rw [if_pos a2] at l1
    rw [if_neg a3] at exists_square_decomposition_of_quartic
    rw [projection_eq_of_bracket_eq_zero _ (Finset.mem_filter.mp (ha β a1).1).1, if_neg a3, projection_eq_of_bracket_eq_zero β n1, if_pos a2, AnalyticLocalSection.value_direct_sum_ge_log_card]
    have := ((T.loc.coord L Ω F t hB X b S M hM _).2.2.2 (sk.2.2.2.1 _ ((nd β).mp n1) (h.two _ a2)).1).1
    exact ⟨exists_square_decomposition_of_quartic, by linarith⟩

end w_arith.ValuedFieldExtensions_5.Loc
