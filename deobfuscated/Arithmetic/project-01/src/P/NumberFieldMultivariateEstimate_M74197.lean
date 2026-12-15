import P.SpecializedPolynomialRelation_M20284
import P.Eval2PderivSumSmulMap_M53352

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
open MvPolynomial NumberField AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.V.CoprimeSumHypotheses.CoprimeHeightEstimates
open w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.polynomial_coefficient_bound_3
open Fintype (card)

theorem number_field_multivariate_estimate_1 : specialization_property_1 := by
  intro h_loc_6259 a G hG hnorm F γ σ _ _ _ _ _ s r g 𝒮 ρ c t ϑ H K _ _ T Θ hcard hsize hH hc hreg hT scaled_root_bound stable_subspace_of_commuting_span E _ _ z
    t₀ h_loc_18741 h hz h_arg_1361 h_loc_16935
  set d : Fin (card σ) × γ → F := fun p => z p.1 p.2
  set cF : γ ⊕ (Fin (card σ) × γ) → F := Sum.elim c d with hcF
  have is_unit_of_matrix_base_change : ∀ (S : Type) [CommRing S] [Algebra F S], algebraMap F S ∘ cF =
      Sum.elim (algebraMap F S ∘ c) fun p : Fin (card σ) × γ => algebraMap F S (z p.1 p.2) := by
    intro S _ _
    rw [hcF, Sum.comp_elim]
    rfl
  obtain ⟨J, blo_104⟩ := (extended_substitution_span 𝒮 h_arg_1361 _).1 h_loc_16935
  have hE : eval_polynomial_mv_polynomial (algebraMap F E ∘ cF) t₀ h_loc_18741 (minor_polynomial 𝒮 J) ≠ 0 := by
    rw [is_unit_of_matrix_base_change E]
    exact (eval_minor_eq_det_submatrix 𝒮 _ (fun b k => algebraMap F E (z b k)) t₀ h_loc_18741 J).trans_ne blo_104
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have h_loc_22224 : eval_polynomial_mv_polynomial (algebraMap F K ∘ cF) T Θ W' = 0 := by
    rw [is_unit_of_matrix_base_change K, nested_eval_rename]
    exact scaled_root_bound
  have h_loc_20277 : ParametricPolynomialPresentation.nested_polynomial_relation (algebraMap F K ∘ cF) T Θ W' := stable_subspace_of_commuting_span _ d
  have h_le_3977 : eval_polynomial_mv_polynomial (algebraMap F E ∘ cF) t₀ h_loc_18741 W' = 0 := by
    rw [is_unit_of_matrix_base_change E, nested_eval_rename]
    exact h_arg_1361.1
  have hK : eval_polynomial_mv_polynomial (algebraMap F K ∘ cF) T Θ (minor_polynomial 𝒮 J) ≠ 0 := fun h0 =>
    hE (h_loc_6259 F _ (Fin s) K E cF T Θ W' (minor_polynomial 𝒮 J) hT (𝒮.monic.map _) h_loc_20277 h_loc_22224 h0 t₀ h_loc_18741 h_le_3977)
  have h_le_3110 := degree_expression_le_power_growth_bound (g := g) (show card σ ≤ a by omega)
  have h_le_422 := hG.2 g
  have hγ := hsize.1
  have h_le_1562 : card (γ ⊕ (Fin (card σ) × γ)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_left (card σ) hγ
    omega
  have h_le_6269 : height_polynomial_bound (G g) W' := height_polynomial_bound_mono (by nlinarith) (height_polynomial_bound_rename _ hsize.2.1)
  have hfb : height_polynomial_bound (G g) (minor_polynomial 𝒮 J) := height_polynomial_bound_mono (by omega) (minor_polynomial_height_bound 𝒮 hsize J)
  have h_le_7456 : 1 ≤ H + |h| := by linarith [abs_nonneg h]
  have hc' : ∀ k, ht (cF k) ≤ H + |h| := by
    rintro (k | p)
    · exact (hc k).trans (by linarith [abs_nonneg h])
    · exact (hz p.1 p.2).trans (by linarith [le_abs_self h])
  have h_le_3994 : eval_polynomial_mv_polynomial cF t ϑ W' = 0 := by
    rw [hcF, nested_eval_rename]
    exact hreg.1
  rcases hnorm F _ s (G g) W' (minor_polynomial 𝒮 J) cF (H + |h|) K T Θ t ϑ h_le_1562 (𝒮.monic.map _) h_le_6269 hfb h_le_7456 hc' hT h_loc_22224
    h_loc_20277 hK h_le_3994 with hrel | eva_108
  · left
    rwa [← Function.iterate_succ_apply G 3 g] at hrel
  · right
    exact (extended_substitution_span 𝒮 hreg _).2 ⟨J, (eval_minor_eq_det_submatrix 𝒮 c z t ϑ J).symm.trans_ne eva_108⟩

end w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
