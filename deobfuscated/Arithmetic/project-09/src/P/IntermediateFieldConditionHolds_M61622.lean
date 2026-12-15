module
public import P.PartialPolynomialTransform_M48761

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

theorem intermediate_field_condition_holds_6 : partial_polynomial_transform_aeval_ne_zero := by
  intro ι R F _ _ _ _ _ T ρ x hx dif_105
  classical
  set M : Matrix {l // l ∉ T} {l // l ∉ T} F := fun i j => aeval x (pderiv (j : ι) (ρ i))
  have hM : M.det = 0 :=
    (AlgHom.map_det (aeval x) (Matrix.of fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i))).symm.trans dif_105
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM
  set v : ι → F := fun l => if h : l ∈ T then 0 else w ⟨l, h⟩
  have wed_100 : v = 0 := by
    refine hx.2 v (fun l hl => by simp [v, hl]) (fun i hi => ?_)
    have height_bihomogeneous_le := congrFun hw ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M] at height_bihomogeneous_le
    rw [← height_bihomogeneous_le]
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    simp [v, mul_comm]
    exact Finset.sum_congr rfl fun l _ => by simp [l.2]
  apply hw0
  funext j
  have hj := congrFun wed_100 j
  simpa [v, j.2] using hj

end w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
