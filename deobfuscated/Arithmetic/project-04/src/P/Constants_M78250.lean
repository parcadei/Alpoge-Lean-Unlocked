module
public import P.RelationTermSubstitution_M51548

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2

namespace derivation_zero_on_generators_1

def constants_1 (K K' : Type) [Field K] [Field K'] [CharZero K'] [Algebra K K'] (u : Derivation ℚ K' K')
    (hK : ∀ f, u (algebraMap K K' f) = 0) : IntermediateField K K' where
  carrier := {a | u a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' f := hK f
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Derivation.leibniz_inv, ha, smul_zero]

end derivation_zero_on_generators_1

theorem derivation_zero_on_generators : derivation_zero_on_generators_1 := by
  intro K K' ι _ _ _ _ x hx u hK hxu
  have hle : IntermediateField.adjoin K (Set.range x) ≤ derivation_zero_on_generators_1.constants_1 K K' u hK := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hxu i
  ext a
  have ha : a ∈ derivation_zero_on_generators_1.constants_1 K K' u hK := hle (hx ▸ IntermediateField.mem_top)
  exact ha

end w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
