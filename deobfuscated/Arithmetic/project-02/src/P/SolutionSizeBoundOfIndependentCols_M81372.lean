module
public import P.ValuationLeIffInvMulMemComap_M19231
public import P.ExistsOfIndependentPowersAndDet_M00413
import all P.MulVecEqSumSmulCol_M82621

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1 NumberField Matrix

variable {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ}
  {m n : Type*} [Finite m] [Fintype n]
include hG

theorem solution_size_bound_of_independent_cols {A : Matrix m n F} {v : m → F} {c : n → F} (hn : Nat.card n ≤ G^[i] b)
    (hA : ∀ k l, (field_weight_filtration F J).size (A k l) ≤ G^[i] b) (wed_100 : ∀ k, (field_weight_filtration F J).size (v k) ≤ G^[i] b)
    (hli : LinearIndependent F A.col) (h : A *ᵥ c = v) (l : n) : (field_weight_filtration F J).size (c l) ≤ G^[i + 5] b := by
  classical
  obtain ⟨I, hI⟩ := exists_of_independent_powers_and_det A hli
  have hM : ∀ k l, (field_weight_filtration F J).size ((A.submatrix I id) k l) ≤ G^[i] b := fun k l => hA (I k) l
  have h_loc_10337 : A.submatrix I id *ᵥ c = v ∘ I := by
    funext k
    simpa [Matrix.mulVec, dotProduct] using congr_fun h (I k)
  have h_loc_16502 : (A.submatrix I id).cramer (v ∘ I) = (A.submatrix I id).det • c := by
    rw [← h_loc_10337, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have nonvanishing_on_closed_ball_of_frequently : c l = (A.submatrix I id).cramer (v ∘ I) l / (A.submatrix I id).det := by
    rw [h_loc_16502, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hI]
  have h₁ := (field_weight_filtration F J).size_cramer_le hG hn hM (fun k => wed_100 (I k)) l
  have h₂ := (field_weight_filtration F J).valuation_det_le_mul_prod hG hn hM
  rw [nonvanishing_on_closed_ball_of_frequently]
  exact hG.up ((size_div_le _ _).trans (hG.lev_100 h₁ h₂)) (by omega)

theorem exists_bounded_mul_vec_solution {A : Matrix m n F} {v : m → F} (hn : Nat.card n ≤ G^[i] b)
    (hA : ∀ k l, (field_weight_filtration F J).size (A k l) ≤ G^[i] b) (wed_100 : ∀ k, (field_weight_filtration F J).size (v k) ≤ G^[i] b)
    (h : ∃ c, A *ᵥ c = v) : ∃ c : n → F, (∀ l, (field_weight_filtration F J).size (c l) ≤ G^[i + 5] b) ∧ A *ᵥ c = v := by
  classical
  obtain ⟨c₀, hc₀⟩ := h
  obtain ⟨t, hli, hcols⟩ := exists_column_basis A
  obtain ⟨y, hy⟩ := exists_solution_of_columns_in_range hcols hc₀
  have ht : Nat.card t ≤ G^[i] b := by
    refine le_trans ?_ hn
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_univ t
  have hy' := solution_size_bound_of_independent_cols hG ht (fun k l => hA k l) wed_100 hli hy
  refine ⟨extend_by_zero t y, fun l => ?_, by rw [mul_vec_extend_by_zero, hy]⟩
  by_cases hl : l ∈ t
  · simpa [extend_by_zero, hl] using hy' ⟨l, hl⟩
  · simp only [extend_by_zero, hl, dite_false]
    exact (field_weight_filtration F J).nonneg_of_filtration_level hG (i := i + 5) (b := b)

end w_arith.scalar_extension_condition_1
