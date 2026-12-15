module
public import P.SplitPolynomialVariables_M12160

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.Pol_100
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Pol_100

private theorem sum_eq_sum_compl_of_zero {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]

theorem multivariate_polynomial_criterion_34 : polynomial_support_condition_8 := by
  intro ι F _ _ _ T ρ x hx dif_105
  set M := (complementary_jacobian T ρ).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← dif_105, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [sum_eq_sum_compl_of_zero T _ fun l hl => by simp [w, hl]]
    have h_loc_18471 := congrFun wed_100 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, complementary_jacobian, Matrix.of_apply,
      Pi.zero_apply] at h_loc_18471
    rw [← h_loc_18471]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine height_cons_one_le_sum (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

end w_arith.Variants_1.residue_model_polynomial_vector_condition.Pol_100
