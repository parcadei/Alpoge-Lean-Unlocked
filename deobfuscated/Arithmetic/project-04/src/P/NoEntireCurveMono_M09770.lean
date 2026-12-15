import P.FiltrationBreakpoints_M92743
import P.Cone_M39539

noncomputable section

namespace w_arith.ProjectiveHeights_1

open MvPolynomial w_arith.V.SchemeSetting_1 w_arith.Hyperbolic_1

theorem no_entire_curve_mono {N : ℕ} {S S' : Set (Space_1 N)} (hS : S' ⊆ S) (h : NoEntireCurve_1 S) :
    NoEntireCurve_1 S' :=
  fun f hf bracket_cartan_lowering => h f hf fun z => hS (bracket_cartan_lowering z)

theorem polynomial_extension_bound_4 : intermediate_field_bound_15 := by
  intro h_loc_1195 h_loc_2020 k _ N S y b hS hb hy
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := b.pos; omega⟩
  obtain ⟨n, s, hs⟩ := SearchHeights_1.number_field_valuation_implication.exists_transcendence_degree_bound k y
  have hV : HasTrdeg_1 k (SearchHeights_1.number_field_valuation_implication.matrix_bound_of_analytic_bound k hb).coordinate_field_of_two_families n :=
    ⟨_, (SearchHeights_1.number_field_valuation_implication.option_equiv_marked_label hb).symm.isTranscendenceBasis hs⟩
  have hG : 0 < n → field_extension_degree_condition_1 k (SearchHeights_1.number_field_valuation_implication.matrix_bound_of_analytic_bound k hb).coordinate_field_of_two_families n :=
    fun form_nonneg_of_mem => h_loc_1195 k (SearchHeights_1.number_field_valuation_implication.matrix_bound_of_analytic_bound k hb) n form_nonneg_of_mem hV
      (no_entire_curve_mono (fun x hx => hy x hx.1 fun _ f hf hfy =>
        hx.2 f (SearchHeights_1.number_field_valuation_implication.mem_cone_ker_of_homogeneous_vanishing k y hf hfy)) hS)
  exact h_loc_2020.2 _ _ (SearchHeights_1.number_field_valuation_implication.option_equiv_marked_label hb).toRingEquiv (h_loc_2020.1 k _ n hV hG)

end w_arith.ProjectiveHeights_1
