import P.Curves_M28213

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition
open _root_.w_arith.PolynomialLinearAlgebra_1.Order FiniteGroupBounds BoxMeasureSpace Filter Topology
open FiniteGroupActions (FiniteFilterLaws)

variable {k d n : ℕ}

private lemma edge_condition_of_embedding (hG : FiniteFilterLaws) {V : Type} [DecidableEq V] [Fintype V]
    {j : Fin (d + 2) ↪o Fin (d + n + 2)} {ε : Fin (d + 2) → Sym2 V} {ε' : Fin (d + n + 2) → Sym2 V}
    (hε : edge_embedding_compatible j ε ε') (h : edge_family_condition_1 ε') : edge_family_condition_1 ε := by
  obtain ⟨π, σ, -, -, nonvanishing_on_closed_ball_of_frequently, wed_100⟩ := hG.erase d (d + n) V j ε ε' hε
  intro v w
  obtain ⟨m, hm⟩ := h v w
  refine ⟨m, ?_⟩
  have hu : π (card_le_of_derivative_lower_bound .univ) = card_le_of_derivative_lower_bound .univ := by
    rw [nonvanishing_on_closed_ball_of_frequently]
    congr 1
    ext i
    simp
  rw [← hm, ← ((wed_100 v).1 (card_le_of_derivative_lower_bound .univ ^ m)).1, map_pow, hu]

theorem finite_type_filter_condition : core_conjecture := by
  intro hC hG hE hN k d n Q u L a β v hu h_loc_11894 hcusp
  obtain ⟨O, hO, hOu⟩ := hN k d n Q (u 0) L a β h_loc_11894
  have exi_115 : ∀ᶠ s in 𝓝 (0 : ℂ), u s ∈ O := hu.eventually hO
  by_cases hpc : GaloisEquivariantPlaneData.analytic_curve_condition_1 (fun s => (u s).1)
  ·
    have hi : ∃ i, (u 0).1.leading_coordinate_condition_1 ((u 0).2 i).1 := by
      by_contra eva_108
      push Not at eva_108
      exact hcusp ⟨hpc, eva_108⟩
    obtain ⟨i, hi⟩ := hi
    filter_upwards [exi_115] with s hs w col hw hcol
    by_contra hoff
    push Not at hoff
    have hme_109 := hG.finite_set_condition_11 d (d + n) (Fin k) (Q.j w) (Q.ε w.has_100) (Q.ε' w) (Q.extend w) col v
      (edge_condition_of_embedding hG (Q.extend w) ((hE k d n Q).2 w).1) (((hE k d n Q).2 w).2.1 v).1 hcol.1
      (fun l t => hoff l t)
    have hm : Q.m w i ∉ Set.range (Q.j w) := (Q.cover w (Q.m w i)).2 ⟨i, rfl⟩
    obtain ⟨x, hx⟩ := hme_109.2 (Q.m w i) hm
    obtain ⟨-, hβ, hnorm⟩ := (hOu w (hw ▸ hs)).2 col hcol
    exact hx ((hnorm _ (hcol.2 _).1).1 (hβ i ▸ hi) x)
  ·
    have h_loc_20923 := hC.finite_index_law k d Q.toNormalLevelSubgroup (fun s => (u s).1) L a β v
      (continuous_fst.continuousAt.comp hu) h_loc_11894.1 hpc
    filter_upwards [exi_115, h_loc_20923] with s hs h_loc_14603 w col hw hcol
    by_contra hoff
    push Not at hoff
    have hme_109 := hG.finite_set_condition_11 d (d + n) (Fin k) (Q.j w) (Q.ε w.has_100) (Q.ε' w) (Q.extend w) col v
      (edge_condition_of_embedding hG (Q.extend w) ((hE k d n Q).2 w).1) (((hE k d n Q).2 w).2.1 v).1 hcol.1
      (fun l t => hoff l t)
    obtain ⟨l, t, hlt⟩ := h_loc_14603 w.has_100 (col ∘ Q.j w) (by rw [← hw]; rfl) ((hOu w (hw ▸ hs)).2 col hcol).1
    exact hme_109.1 l t hlt

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition
