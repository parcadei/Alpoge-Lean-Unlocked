import P.ArithmeticVectorSubgroup_M13966

noncomputable section
namespace w_arith.FixedDegree_1
open Matrix

namespace maximal_minor_row_expansion

variable {L ι : Type} {n : ℕ}

theorem submatrix_update_row (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (r : Fin n) (l : ι) :
    (M.submatrix τ id).updateRow r (M l) = M.submatrix (Function.update τ r l) id := by
  ext i k
  by_cases h : i = r
  · subst h; simp
  · simp [updateRow_apply, h]

theorem cramer_transpose_eq_updated_det [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (l : ι) (r : Fin n) :
    cramer (M.submatrix τ id)ᵀ (M l) r = (M.submatrix (Function.update τ r l) id).det := by
  rw [cramer_apply, updateCol_transpose, det_transpose, submatrix_update_row]

theorem row_eq_sum_det_ratios [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (h : (M.submatrix τ id).det ≠ 0)
    (l : ι) (k : Fin n) :
    M l k = ∑ r, (M.submatrix (Function.update τ r l) id).det / (M.submatrix τ id).det *
      M (τ r) k := by
  have key := congrFun (mulVec_cramer (M.submatrix τ id)ᵀ (M l)) k
  rw [det_transpose] at key
  simp only [mulVec, dotProduct, transpose_apply, submatrix_apply, id, Pi.smul_apply,
    smul_eq_mul, cramer_transpose_eq_updated_det] at key
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff h]
  rw [mul_comm, ← key]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

end maximal_minor_row_expansion

theorem expand_maximal_minor_by_rows : maximal_minor_row_expansion := by
  intro L ι _ _ _ w n M ⟨τ₀, h_loc_6163⟩
  have : Nonempty (Fin n → ι) := ⟨τ₀⟩
  obtain ⟨τ, hτ⟩ := Finite.exists_max fun τ : Fin n → ι => w (M.submatrix τ id).det
  have dif_105 : (M.submatrix τ id).det ≠ 0 := by
    intro h
    have h₀ := hτ τ₀
    rw [h, map_zero] at h₀
    exact h_loc_6163 (w.eq_zero.mp (le_antisymm h₀ (w.nonneg _)))
  refine ⟨τ, dif_105, hτ, fun l => ⟨fun r => (M.submatrix (Function.update τ r l) id).det /
    (M.submatrix τ id).det, fun r => ?_, maximal_minor_row_expansion.row_eq_sum_det_ratios M τ dif_105 l⟩⟩
  rw [map_div₀]
  exact (div_le_one (w.pos dif_105)).mpr (hτ _)

end w_arith.FixedDegree_1
