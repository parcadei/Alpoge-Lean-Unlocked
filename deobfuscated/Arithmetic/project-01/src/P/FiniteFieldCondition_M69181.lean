import P.ReducedPeriodMatrix_M04187
import P.Eval2PderivSumSmulMap_M53352

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.polynomial_coefficient_bound_3
open Fintype (card)

theorem finite_field_condition : integral_subset_monomials_of_coordinates := by
  intro K γ σ _ _ _ _ _ s r 𝒮 c t ϑ ξ z ⟨hT, stable_subspace_of_commuting_span, hreg, _⟩ ⟨E, _, _, t₀, h_loc_18741, h_arg_1361, h_loc_16935⟩
  set differential_coefficient_eval : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with h_loc_16318
  have is_unit_of_matrix_base_change : ∀ (F : Type) [Field F] [CharZero F], algebraMap ℚ F ∘ differential_coefficient_eval =
      Sum.elim (algebraMap ℚ F ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : F) := by
    intro F _ _
    rw [h_loc_16318, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, blo_104⟩ := (extended_substitution_span 𝒮 h_arg_1361 _).1 h_loc_16935
  have hE : eval_polynomial_mv_polynomial (algebraMap ℚ E ∘ differential_coefficient_eval) t₀ h_loc_18741 (minor_polynomial 𝒮 J) ≠ 0 := by
    rw [is_unit_of_matrix_base_change E]
    exact (eval_minor_eq_det_submatrix 𝒮 _ (fun b k => (z b k : E)) t₀ h_loc_18741 J).trans_ne blo_104
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have h_loc_22224 : eval_polynomial_mv_polynomial (algebraMap ℚ K ∘ differential_coefficient_eval) t ϑ W' = 0 := by
    rw [is_unit_of_matrix_base_change K, nested_eval_rename]
    exact hreg.1
  have h_loc_20277 : ParametricPolynomialPresentation.nested_polynomial_relation (algebraMap ℚ K ∘ differential_coefficient_eval) t ϑ W' := by
    rw [is_unit_of_matrix_base_change K]
    exact nested_relation_of_presentation z 𝒮.monic stable_subspace_of_commuting_span
  have h_le_3977 : eval_polynomial_mv_polynomial (algebraMap ℚ E ∘ differential_coefficient_eval) t₀ h_loc_18741 W' = 0 := by
    rw [is_unit_of_matrix_base_change E, nested_eval_rename]
    exact h_arg_1361.1
  have hK := monic_relation_of_independence differential_coefficient_eval (minor_polynomial 𝒮 J) (𝒮.monic.map _) hT h_loc_22224 h_loc_20277 h_le_3977 hE
  rw [is_unit_of_matrix_base_change K] at hK
  exact (extended_substitution_span 𝒮 hreg _).2 ⟨J, (eval_minor_eq_det_submatrix 𝒮 _ (fun b k => (z b k : K)) t ϑ J).symm.trans_ne hK⟩

end w_arith.V.number_field_polynomial_2
