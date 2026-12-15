import P.IndependentResidueFamily_M00897
import P.ExistsResidueSpecialization_M40362

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.ValuationBasis.V
open DynamicalSetting_1 (base_field)
open UniformBounds_1
theorem exists_uniform_witnesses (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (rel : UniformBounds_1.siegel_family_number_field_valuation_condition) : UniformPoints_1.V.differential_valuation_polynomial_condition := by
  intro wp F _ _ Q arithmetic_parameter_bound_3 hQ Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_loc_11233 tb exists_valuation_comparison_family exists_iterate_stable_prime_subset gt
  obtain ⟨σ, _, s, hs⟩ := UniformBounds_1.GeneratedSubfields.exists_finite_transcendence_basis arithmetic_parameter_bound_3
  letI := Fintype.ofFinite σ
  letI := Classical.decEq σ
  letI : Algebra base_field Ω := ((algebraMap F Ω).comp (algebraMap base_field F)).toAlgebra
  letI : Algebra base_field R := ((algebraMap F R).comp (algebraMap base_field F)).toAlgebra
  haveI : IsScalarTower base_field F Ω := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower base_field Ω R := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω R _
  obtain ⟨m, m0, l, r, ψ, bi, h1, h2⟩ := wp Ω R (σ ⊕ τ) κ (Sum.elim (algebraMap F Ω ∘ s) t) y D (extension_valuation_condition.trans arithmetic_parameter_bound_3 h_loc_11233) (is_transcendence_basis_tower hs tb) exists_valuation_comparison_family exists_iterate_stable_prime_subset gt
  have differential_coefficient_eval : Fintype.card σ ≤ Q := by
    rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_fintype] at hQ
    exact_mod_cast hQ
  refine ⟨m, m0, l, r, ψ, bi, h1, fun Λ _ _ => (h2 Λ).imp fun a h => ⟨h.1, fun L _ _ _ _ ι exists_uniform_valuation_bound_of_is_algebraic D' f' O o => ?_⟩⟩
  letI : Algebra base_field L := ((algebraMap F L).comp (algebraMap base_field F)).toAlgebra
  haveI : IsScalarTower base_field F L := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower base_field Ω L := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω L _
  have g := h.2 L ι exists_uniform_valuation_bound_of_is_algebraic
  have tendsto_padic_of_pow_dvd_sub : IsTranscendenceBasis base_field (Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι) := by
    have := (is_transcendence_basis_tower hs f'.tb).comp_equiv (Equiv.sumAssoc σ τ ((Λ × Fin r) × κ))
    convert this using 1
    ext ((i | i) | i)
    · exact (IsScalarTower.algebraMap_apply F Ω L _).symm
    · rfl
    · rfl
  obtain ⟨⟨D₁, f₁, -⟩, -⟩ := exists_homogeneous_of_bounded_polynomial base_field L (extension_valuation_condition.trans arithmetic_parameter_bound_3 f'.fg) _ _ tendsto_padic_of_pow_dvd_sub
  let e : τ ⊕ (Λ × Fin r) × κ ↪ (σ ⊕ τ) ⊕ (Λ × Fin r) × κ := Function.Embedding.inr.sumMap (Function.Embedding.refl _)
  have specialize_integer_variables : Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι ∘ e = Z t y ι := by ext (i | i) <;> rfl
  refine ((rel base_field F L _ _ _ D₁ D' e f₁ (by rw [specialize_integer_variables]; exact f') ?_).2 O o _ _ _).1 ((g D₁ f₁ O o.exists_prime_le_of_derivative_det_not_mem).mono ((pow_le_pow_left' (pointed_extension_bound (one_le_height _ _) fun i => ?_) _).trans
    (pow_le_pow_right' (one_le_height _ _) (Nat.mul_le_mul_right _ (by rw [Fintype.card_sum]; omega)))))
  swap
  · show O.valuation (algebraMap Ω L (Sum.elim (algebraMap F Ω ∘ s) t ((Fintype.equivFin _).symm i))) ≤ _
    rcases (Fintype.equivFin (σ ⊕ τ)).symm i with j | j
    · exact ((O.valuation_le_one_iff _).2 (IsScalarTower.algebraMap_apply F Ω L (s j) ▸ o.2 _)).trans (one_le_height _ _)
    · simpa using log_height_le_of_comparison (algebraMap Ω L ∘ UniformPoints_1.V.fif_100 t) O (Fintype.equivFin τ j)
  rintro ((i | i) | i) hi
  · exact ⟨s i, IsScalarTower.algebraMap_apply F Ω L _⟩
  · exact (hi ⟨.inl i, rfl⟩).elim
  · exact (hi ⟨.inr i, rfl⟩).elim
end UniformPoints_1.ValuationBasis.V
