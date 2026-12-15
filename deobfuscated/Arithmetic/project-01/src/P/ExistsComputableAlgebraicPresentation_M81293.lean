import P.ScaledProductDivSq_M76126
import P.ExistsEffectiveEmbedding_M78242

theorem int_106.exists_computable_algebraic_presentation [Primcodable int_106.Alg_100] (add : Computable₂ fun a b : int_106.Alg_100 => a + b)
    (mul : Computable₂ fun a b : int_106.Alg_100 => a * b) : ∃ e, int_106.ComputableAlgebraicPresentation e := by
  have : ind_102.val_166.ComputableAlgebraicArithmetic := ⟨add, mul⟩
  obtain ⟨e, he⟩ := ind_102.approximate_translation_weight_bound ind_102.prime_computability_2 ind_102.computable_ring_of_algebraic_arithmetic
  exact ⟨e, ind_102.EffectiveForm_1.computable_presentation_of_effective_form (by first | exact he | exact ⟨add, mul, ind_102.computable_ring_of_algebraic_arithmetic, he⟩)⟩
