import P.NumberFieldCoordinateConditions_M69038
import P.FgAdjoinAndIsTranscendenceBasis_M73626
set_option autoImplicit false

namespace UniformBounds_1.FieldArithmetic_3

theorem associated_valuation (exists_uniform_valuation_bound_of_is_algebraic : UniformBounds_1.differential_span_height_comparison) : UniformBounds_1.prime_power_valuation_comparison := by
  intro k Ω R _ _ _ _ _ _ _ _ fg exists_iterate_stable_prime_subset r ψ homogeneous_descent_of_ratio_generation Λ _ L _ _ _ _ ι hp
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have li := (exists_uniform_valuation_bound_of_is_algebraic.2 Ω R fg exists_iterate_stable_prime_subset L (Λ × Fin r) ι hp).2.2.2.2.1 _ ψ homogeneous_descent_of_ratio_generation.2.1
  have ne := IndependentEvaluationMatrix.bilinear_minor_ne_zero_of_injective (fun z b => ι z (ψ b)) ⟨0, homogeneous_descent_of_ratio_generation.1⟩ li
  have hF : ∀ π : Equiv.Perm (Λ × Fin r), (∏ l, IndependentEvaluationMatrix.bilinear_operation_bound (fun z b => ι z (ψ b)) fun a => π (l, a)) /
      (∏ l, IndependentEvaluationMatrix.bilinear_operation_bound (fun z b => ι z (ψ b)) fun a => (l, a)) ∈ (Φ k ψ ι).toSubfield := fun π =>
    IntermediateField.subset_adjoin k _ ⟨π, rfl⟩
  refine ⟨IndependentEvaluationMatrix.product_bilinear_bounds_ne_zero ne (fun x => x) Function.injective_id _, fun Λ' _ e => IntermediateField.adjoin_le_iff.2 ?_, fun integer_ring_criterion_of_saturation e =>
    IndependentEvaluationMatrix.valuation_comparison_of_linear_forms ⟨0, homogeneous_descent_of_ratio_generation.1⟩ ne hF integer_ring_criterion_of_saturation e (⨆ i, (ι (e i)).fieldRange).toSubfield fun i b =>
      le_iSup (fun i => (ι (e i)).fieldRange) i ⟨ψ b, rfl⟩⟩
  rintro _ ⟨π, rfl⟩
  exact IndependentEvaluationMatrix.fg_adjoin_and_is_transcendence_basis ⟨0, homogeneous_descent_of_ratio_generation.1⟩ ne hF e e.injective π

end UniformBounds_1.FieldArithmetic_3
