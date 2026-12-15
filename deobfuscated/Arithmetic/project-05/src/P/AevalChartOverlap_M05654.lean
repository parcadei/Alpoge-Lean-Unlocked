import P.ExistsUniversalChartOverlap_M42243

noncomputable section
namespace w_arith.witt_homogeneous_certificate.polynomial_relation_condition_1
open MvPolynomial

variable {ι τ F : Type} [Field F]

private theorem chart_overlap_eq_sum (ρ : ι → MvPolynomial τ F) (i : ι) :
    exists_universal_chart_overlap ρ i = ∑ α : (ρ i).support,
      X (.inl ⟨i, α⟩) * rename Sum.inr (monomial α.1 (1 : ℤ)) := by
  simp only [exists_universal_chart_overlap, rename_monomial]

private theorem indexed_coefficients_inl (ρ : ι → MvPolynomial τ F) (z : τ → F) (i : ι) (α : (ρ i).support) :
    Sum.elim (indexed_coefficients ρ) z (.inl ⟨i, α⟩) = (ρ i).coeff α :=
  rfl

private theorem aeval_chart_overlap (ρ : ι → MvPolynomial τ F) (z : τ → F) (i : ι) :
    aeval (Sum.elim (indexed_coefficients ρ) z) (exists_universal_chart_overlap ρ i) = eval z (ρ i) := by
  conv_rhs => rw [as_sum (ρ i)]
  rw [chart_overlap_eq_sum, map_sum, map_sum, ← Finset.sum_coe_sort (ρ i).support]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, aeval_monomial, map_one, one_mul,
    indexed_coefficients_inl, eval_monomial]

private theorem eval_pderiv_inr_eq (ρ : ι → MvPolynomial τ F) (z : τ → F) (i : ι) (t : τ) :
    aeval (Sum.elim (indexed_coefficients ρ) z) (pderiv (Sum.inr t) (exists_universal_chart_overlap ρ i)) = eval z (pderiv t (ρ i)) := by
  conv_rhs => rw [as_sum (ρ i)]
  rw [chart_overlap_eq_sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_coe_sort (ρ i).support]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Derivation.leibniz, pderiv_X_of_ne Sum.inl_ne_inr, smul_zero, add_zero, smul_eq_mul,
    pderiv_rename Sum.inr_injective, map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, pderiv_monomial,
    pderiv_monomial, aeval_monomial, indexed_coefficients_inl, eval_monomial]
  push_cast
  ring

theorem multivariate_derivative_condition : number_field_polynomial_hypothesis_17 := by
  intro ι τ F _ _ _ ρ z w i
  refine ⟨aeval_chart_overlap ρ z i, fun hw => ?_⟩
  rw [Fintype.sum_sum_type]
  simp only [hw, zero_mul, Finset.sum_const_zero, zero_add]
  exact Finset.sum_congr rfl fun t _ => by rw [eval_pderiv_inr_eq]

end w_arith.witt_homogeneous_certificate.polynomial_relation_condition_1
