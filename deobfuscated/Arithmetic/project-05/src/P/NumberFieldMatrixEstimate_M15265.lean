module
public import P.PermutedDensityOperator_M02563

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith.exists_symplectic_action_with_shift.Core

theorem det_sum_rows {L : Type} [Field L] {s : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : Fin s → ι → Fin s → L) :
    (Matrix.of fun a => ∑ k, u a k).det = ∑ κ : Fin s → ι, (Matrix.of fun a => u a (κ a)).det :=
  (Matrix.detRowAlternating : (Fin s → L) [⋀^Fin s]→ₗ[L] L).toMultilinearMap.map_sum fun a k => u a k

theorem number_field_matrix_estimate_5 : exists_row_selection_det_valuation_ge := by
  intro L _ _ w s ι _ u dif_105
  classical
  have hsum := det_sum_rows u
  obtain ⟨h_ne_zero_319, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [← hsum]; exact dif_105)
  obtain ⟨κ, -, hκ⟩ := Finset.exists_max_image Finset.univ
    (fun κ : Fin s → ι => w.valuation L (Matrix.of fun a => u a (κ a)).det) ⟨h_ne_zero_319, Finset.mem_univ _⟩
  have hle : w.valuation L (Matrix.of fun a => ∑ k, u a k).det ≤
      w.valuation L (Matrix.of fun a => u a (κ a)).det := by
    rw [hsum]
    exact (w.valuation L).map_sum_le fun κ' _ => hκ κ' (Finset.mem_univ _)
  refine ⟨κ, fun h0 => dif_105 ?_, hle⟩
  rw [h0, map_zero] at hle
  exact (Valuation.zero_iff _).1 (le_antisymm hle zero_le)

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
