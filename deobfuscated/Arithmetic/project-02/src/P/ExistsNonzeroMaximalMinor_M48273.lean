module
public import P.PrimeAbsValueCondition_M37089

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2.CutOutInWeight_1.independence_bound_2
open Matrix Module

namespace bounded_minor_factorization

variable {F ι β : Type} [Field F]

theorem exists_nonzero_maximal_minor [Fintype ι] [Fintype β] [DecidableEq β] (A : Matrix ι β F)
    (hA : A.rank = Fintype.card β) : ∃ f : β → ι, (A.submatrix f id).det ≠ 0 := by
  have htop : Submodule.span F (Set.range A.row) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [← rank_eq_finrank_span_row, hA, Module.finrank_fintype_fun_eq_card])
  obtain ⟨κ, a, -, hlo_136, hli⟩ := exists_linearIndependent' F A.row
  let b : Basis κ F (β → F) := Basis.mk hli (hlo_136.trans htop).ge
  let e : κ ≃ β := b.indexEquiv (Pi.basisFun F β)
  refine ⟨a ∘ e.symm, ?_⟩
  have h_linIndep_29 : LinearIndependent F fun i => (A.submatrix (a ∘ e.symm) id) i :=
    hli.comp e.symm e.symm.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp h_linIndep_29)).ne_zero

theorem injective_of_det_ne_zero [Fintype β] [DecidableEq β] (A : Matrix ι β F) (f : β → ι)
    (hf : (A.submatrix f id).det ≠ 0) : Function.Injective f := by
  intro j k hjk
  by_contra eva_108
  exact hf (det_zero_of_row_eq eva_108 (by ext l; simp [hjk]))

theorem mul_inv_entry_eq_det_ratio [Fintype β] [DecidableEq β] (A : Matrix ι β F) (M : Matrix β β F) (i : ι) (j : β) :
    (A * M⁻¹) i j = (M.updateRow j (A i)).det / M.det := by
  have h1 : (A * M.adjugate) i j = (M.updateRow j (A i)).det := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
    rfl
  rw [inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, h1, div_eq_inv_mul]

theorem maximal_minor_entry_bound [Fintype β] [DecidableEq β] (w : AbsoluteValue F ℝ) (A : Matrix ι β F) (f : β → ι)
    (hmax : ∀ g : β → ι, w (A.submatrix g id).det ≤ w (A.submatrix f id).det)
    (eva_108 : (A.submatrix f id).det ≠ 0) (i : ι) (j : β) : w ((A * (A.submatrix f id)⁻¹) i j) ≤ 1 := by
  have height_linear_forms_le : (A.submatrix f id).updateRow j (A i) = A.submatrix (Function.update f j i) id := by
    ext k l
    simp only [updateRow_apply, submatrix_apply, Function.update_apply, id_eq]
    split_ifs <;> rfl
  rw [mul_inv_entry_eq_det_ratio, map_div₀, height_linear_forms_le, div_le_one (w.pos eva_108)]
  exact hmax _

end bounded_minor_factorization

open bounded_minor_factorization in
theorem bounded_minor_factorization_holds : bounded_minor_factorization := by
  intro F ι β _ _ _ _ _ w A hA
  obtain ⟨f₀, hf₀⟩ := exists_nonzero_maximal_minor A hA
  have : Nonempty (β → ι) := ⟨f₀⟩
  obtain ⟨f, hf⟩ := Finite.exists_max fun f : β → ι => w (A.submatrix f id).det
  have eva_108 : (A.submatrix f id).det ≠ 0 := w.pos_iff.mp ((w.pos hf₀).trans_le (hf f₀))
  refine ⟨⟨f, injective_of_det_ne_zero A f eva_108⟩, A * (A.submatrix f id)⁻¹, eva_108, ?_,
    maximal_minor_entry_bound w A f hf eva_108⟩
  change A = A * (A.submatrix f id)⁻¹ * A.submatrix f id
  rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr eva_108), Matrix.mul_one]

end w_arith.V.number_field_polynomial_2.CutOutInWeight_1.independence_bound_2
