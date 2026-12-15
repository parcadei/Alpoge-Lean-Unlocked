module
public import P.IsComputable_M56867

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1

namespace degree_bound_mono_in_parameters

theorem projective_point_condition_mono_1 {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (hmn : m ≤ n)
    (h : NumberFieldPolynomials_2.projective_point_field_condition β m G) : NumberFieldPolynomials_2.projective_point_field_condition β n G :=
  ⟨h.1, h.2.1.trans hmn, fun α => (h.2.2 α).trans hmn⟩

end degree_bound_mono_in_parameters

theorem degree_bound_condition_mono : degree_bound_mono_in_parameters := by
  intro d e C e' C' he hC h n σ ν B _ _ _ _ _ _ β ρ hcard hρ F _ _ hd x v hx dif_105 wed_100 h_lt_581
  rcases h n σ ν B β ρ hcard hρ F hd x v hx dif_105 wed_100 h_lt_581 with ⟨H, eva_108, hs, hz⟩ | hle
  · exact Or.inl ⟨H, eva_108, degree_bound_mono_in_parameters.projective_point_condition_mono_1 (he n) hs, hz⟩
  · refine Or.inr (hle.trans (add_le_add le_rfl (add_le_add le_rfl ?_)))
    exact_mod_cast hC n

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
