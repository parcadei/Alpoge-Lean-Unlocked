module
public import P.LevelLeOfParameterSubset_M89751
public import P.SublatticeShiftAndTailConditions_M90049
public import P.AlgOfSizeCoord_M08486

@[expose] public section

noncomputable section
namespace w_arith.LogarithmicHeights_1
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition

namespace integral_matrix_condition_2

theorem is_transcendence_basis_of_independent {K : Type} [Field K] [CharZero K] {n : ℕ} {z z' : Fin n → K} (hz : IsTranscendenceBasis ℚ z)
    (hz' : AlgebraicIndependent ℚ z') : IsTranscendenceBasis ℚ z' :=
  hz'.isTranscendenceBasis_of_trdeg_le_of_finite hz.cardinalMk_eq_trdeg.symm.le

theorem algebraic_size_of_independent {a : ℕ} {G : ℕ → ℕ} (hG : SublatticeShiftAndTailConditions a G) {K : Type} [Field K] [CharZero K] {n : ℕ}
    {z y : Fin n → K} (hz : IsTranscendenceBasis ℚ z) (hn : n ≤ a) (hy : IsTranscendenceBasis ℚ y) {g : ℕ}
    (hyg : ∀ l, Alg_102 g z (y l)) {x : K} (hx : Alg_102 g z x) : Alg_102 (G g) y x := by
  haveI := hy.isAlgebraic
  exact (hG.field K n z hz hn).base g (Fin n) y x hy.1 hyg hx (Algebra.IsAlgebraic.isAlgebraic x)

end integral_matrix_condition_2

theorem integral_matrix_condition_holds_4 : integral_matrix_condition_2 := by
  intro a G G' h_loc_22189 g K _ _ n z z' hlo_136 hz' h_arg_8691
  have hG : SublatticeShiftAndTailConditions a G := h_loc_22189.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := hlo_136
  have hb : IsTranscendenceBasis ℚ z' := integral_matrix_condition_2.is_transcendence_basis_of_independent hz hz'
  have hb' : IsTranscendenceBasis ℚ z := hz
  have fwd : ∀ h, g ≤ h → ∀ x, Alg_102 h z x → Alg_102 (G h) z' x := fun h hgh x hx =>
    integral_matrix_condition_2.algebraic_size_of_independent hG hz hn hb (fun l => alg_111 hgh (h_arg_8691 l)) hx
  have h_loc_20426 : ∀ l, Alg_102 (G (g + 1)) z' (z l) := fun l =>
    fwd (g + 1) (by omega) (z l) (alg_111 (by omega) (polynomial_submodule_integrality_condition.integral_matrix_condition_2.alg_106 z l))
  have one : ∀ h, G h ≤ G' h := fun h => show G^[1] h ≤ G' h from h_loc_22189.le (by norm_num) le_rfl
  refine ⟨⟨hb, hn, s, hs, w, fun l => alg_111 (one g) (fwd g le_rfl (w l) (hw l)), hgen⟩,
    fun h hh x => ⟨fun hx => alg_111 (one h) (fwd h hh x hx), fun hx => ?_⟩⟩
  have h_le_3732 : h + 1 ≤ G (h + 1) := hG.le_iterate_of_growth 1 (h + 1)
  have hlo_120 : Alg_102 (G (G (h + 1))) z x :=
    integral_matrix_condition_2.algebraic_size_of_independent hG hb hn hb' (g := G (h + 1))
      (fun l => alg_111 (hG.mono (by omega)) (h_loc_20426 l)) (alg_111 (by omega) hx)
  have height_linear_forms_le : h + 1 ≤ G h := by have := hG.lev_100 h; omega
  exact alg_111 ((hG.mono (hG.mono height_linear_forms_le)).trans (show G^[3] h ≤ G' h from h_loc_22189.le (by norm_num) le_rfl))
    hlo_120

end w_arith.LogarithmicHeights_1
