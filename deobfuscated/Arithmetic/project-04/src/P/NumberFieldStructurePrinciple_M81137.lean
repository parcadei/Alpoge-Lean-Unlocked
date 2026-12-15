import P.TransferOfSurjectiveReindexing_M53535

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open AbcStatement_1 NumberField w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition

theorem number_field_structure_principle : auxiliary_product_condition := by
  intro G sum s n r X x h₀ hx top hτ extended_function_family E _ _ z hz
  choose T hT using hτ
  have hT' : x ∘ T = X.τ := funext hT
  obtain ⟨hP, hD⟩ := Mie_100.unit_decomposition_admissible h₀ hx top hT' extended_function_family
  have h := sum s (X.unit_torsion_decomposition x h₀ hx top) T hP hD E ⟨z.A, z.φ⟩ fun f hf => hz f (by simpa only [hT', faltings_coset_bound] using hf)
  simp only [Mie_100.jacobian_eq_derivation_height, hT', algebraic_root_basis_bound, dist_term_neg_sq, local_height_eq, transfer_of_surjective_reindexing, factorial_growth_bound_eq, faltings_coset_bound] at h
  exact h.imp id fun h ℓ hℓ hw => h ℓ hℓ fun w => (hw w).imp fun _ hu => ⟨hu.1.1, hu.1.2, hu.2⟩

end w_arith.PolynomialLinearAlgebra_1.Cone
