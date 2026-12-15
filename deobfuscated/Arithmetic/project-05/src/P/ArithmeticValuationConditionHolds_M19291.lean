module
public import P.IntegralDifferentialBasis_M66931
public import P.EffectiveFormBoundMono_M83746
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.EffectiveHeightBounds w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition

theorem arithmetic_valuation_condition_holds_2 : arithmetic_valuation_condition_4 := by
  classical
  intro G G' h_loc_11844 h_loc_2020 hC h_loc_11712 g P T h_loc_24806 F _ y hy
  have hG := h_loc_11844.1
  let E : FinitelyIndexedField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_loc_24806.2.1 }
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (h_loc_24806.2.1.injective.of_comp)
  have hM : P.M ≤ g := le_trans (Nat.le_add_right _ _) h_loc_24806.1
  have hcard : Fintype.card E.τ ≤ g + 1 := by
    show Fintype.card (Fin P.n) ≤ g + 1
    rw [Fintype.card_fin]; omega
  obtain ⟨hfin, h_loc_15751⟩ := hC E (g + 1) hcard
  have h1 : g + 1 ≤ G^[1] g := hG.weight_lt_of_boundary_bound g
  have h2 : G (g + 1) ≤ G^[2] g := hG.apply_le_iterate_succ h1
  have h3 : G (G (g + 1)) ≤ G^[3] g := hG.apply_le_iterate_succ h2
  have h4 : G (G (G (g + 1))) ≤ G^[4] g := hG.apply_le_iterate_succ h3
  have hg1 : g + 1 ≤ G (g + 1) := (Nat.le_add_right _ 2).trans (hG.add_two_le_majorant_1 _)
  have map_product_le_add_degree_1 : E.Inv_100 (G (g + 1)) P.x := by
    refine ⟨hcard.trans hg1, ?_, fun l => alg_111 (by omega) (h_loc_24806.2.2.1 l)⟩
    rw [Fintype.card_fin]; omega
  have h_loc_15553 : subgroup_growth_condition (G (g + 1)) E.y hfin.toFinset := by
    refine ⟨?_, fun x hx => alg_111 hg1 ((Set.Finite.mem_toFinset hfin).mp hx)⟩
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact h_loc_15751
  obtain ⟨h, h_loc_16671, log_height_linear_family, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := h_loc_11712 E _ (Fin (P.M + 1)) P.x hfin.toFinset map_product_le_add_degree_1 P.integral_comparison_eq h_loc_15553
  by_cases hyh : aeval y h = 0
  · obtain ⟨H, h_ne_zero_173, h_le_2196, h_loc_9833⟩ := h_loc_2020.2.2.2.2.2.2.2.2.1 E (G (G (g + 1))) (Fin (P.M + 1)) P.x T h rfl
      (fun l => alg_111 ((by omega : g ≤ g + 1).trans (hg1.trans ((Nat.le_add_right _ 2).trans
        (hG.add_two_le_majorant_1 _)))) (h_loc_24806.2.2.1 l)) h_loc_16671 log_height_linear_family
    exact Or.inl ⟨H, h_ne_zero_173, effective_form_bound_mono (h_loc_11844.le h4 (by norm_num)) h_le_2196, h_loc_9833 F y hy hyh⟩
  · obtain ⟨z, h_loc_22566, hzx⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings F y hy hyh
    refine Or.inr ⟨z, fun f hf => h_loc_22566 f ((Set.Finite.mem_toFinset hfin).mpr ?_), funext fun b => (hzx b).2⟩
    exact alg_111 (Nat.le_succ g) hf

end w_arith.polynomial_submodule_integrality_condition
