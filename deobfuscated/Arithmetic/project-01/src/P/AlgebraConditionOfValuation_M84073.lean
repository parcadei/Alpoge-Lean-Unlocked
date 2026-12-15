import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154
import P.ExistsResidueSpecialization_M40362

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.FiniteAlgebraModels
open DynamicalSetting_1 (base_field)
theorem algebra_condition_of_valuation (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (rel : UniformBounds_1.siegel_family_number_field_valuation_condition) : UniformBounds_1.intermediate_valuation_condition_63 := by
  intro wp F _ _ arithmetic_parameter_bound_3 Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_loc_11233 tb exists_valuation_comparison_family exists_iterate_stable_prime_subset gt
  obtain ⟨σ, _, s, hs⟩ := UniformBounds_1.GeneratedSubfields.exists_finite_transcendence_basis arithmetic_parameter_bound_3
  letI := Fintype.ofFinite σ
  letI := Classical.decEq σ
  letI : Algebra base_field Ω := ((algebraMap F Ω).comp (algebraMap base_field F)).toAlgebra
  letI : Algebra base_field R := ((algebraMap F R).comp (algebraMap base_field F)).toAlgebra
  haveI : IsScalarTower base_field F Ω := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower base_field Ω R := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω R _
  obtain ⟨m, m0, c, l, r, b, ψ, h1, h2⟩ := wp Ω R (σ ⊕ τ) κ (Sum.elim (algebraMap F Ω ∘ s) t) y D (extension_valuation_condition.trans arithmetic_parameter_bound_3 h_loc_11233) (is_transcendence_basis_tower hs tb) exists_valuation_comparison_family exists_iterate_stable_prime_subset gt
  refine ⟨m, m0, c, l, r, b, ψ, h1, fun n L _ _ _ _ ι exists_uniform_valuation_bound_of_is_algebraic => ?_⟩
  letI : Algebra base_field L := ((algebraMap F L).comp (algebraMap base_field F)).toAlgebra
  haveI : IsScalarTower base_field F L := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower base_field Ω L := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω L _
  obtain ⟨a, g, ne⟩ := h2 n L ι exists_uniform_valuation_bound_of_is_algebraic
  refine ⟨a, fun D' f' O o => ?_, ne⟩
  have tendsto_padic_of_pow_dvd_sub : IsTranscendenceBasis base_field (Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι) := by
    have := (is_transcendence_basis_tower hs f'.tb).comp_equiv (Equiv.sumAssoc σ τ (Fin n × κ))
    convert this using 1
    ext ((i | i) | i)
    · exact (IsScalarTower.algebraMap_apply F Ω L _).symm
    · rfl
    · rfl
  obtain ⟨⟨D₁, f₁, -⟩, -⟩ := exists_homogeneous_of_bounded_polynomial base_field L (extension_valuation_condition.trans arithmetic_parameter_bound_3 f'.fg) _ _ tendsto_padic_of_pow_dvd_sub
  let e : τ ⊕ Fin n × κ ↪ (σ ⊕ τ) ⊕ Fin n × κ := Function.Embedding.inr.sumMap (Function.Embedding.refl _)
  have specialize_integer_variables : Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι ∘ e = Z t y ι := by ext (i | i) <;> rfl
  refine ((rel base_field F L _ _ _ D₁ D' e f₁ (by rw [specialize_integer_variables]; exact f') ?_).2 O o _ _ _).1 (g D₁ f₁ O o.exists_prime_le_of_derivative_det_not_mem)
  rintro ((i | i) | i) hi
  · exact ⟨s i, IsScalarTower.algebraMap_apply F Ω L _⟩
  · exact (hi ⟨.inl i, rfl⟩).elim
  · exact (hi ⟨.inr i, rfl⟩).elim
end UniformBounds_1.FiniteAlgebraModels
