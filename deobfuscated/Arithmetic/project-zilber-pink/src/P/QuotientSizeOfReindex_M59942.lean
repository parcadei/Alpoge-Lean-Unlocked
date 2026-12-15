import P.ParameterFamilyControl_M62577

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.number_field_integrality_condition_34
open MvPolynomial NumberField Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open w_arith.RelativeForm_1 (EtaleSolution height_1 matrix_vector_height_condition RelatedMatrixImages)
open AbcStatement_1 (ht)
open Fintype (card)
open w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.is_arithmetic_degree_bound w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.is_arithmetic_degree_bound.homogeneous_separator_condition

private theorem quotient_size_of_reindex {τ τ' K : Type} [CommRing K] {g : ℕ} {w : τ → K} (f : τ' → τ) {v : K}
    (h : Quo_100 g (w ∘ f) v) : Quo_100 g w v := by
  obtain ⟨p, q, hp, hq, eva_108, heq⟩ := h
  refine ⟨rename f p, rename f q, bombieri_lang_height_conjecture_1.bounded_rename_of_le hp f, bombieri_lang_height_conjecture_1.bounded_rename_of_le hq f, ?_, ?_⟩
  · rwa [aeval_rename]
  · rwa [aeval_rename, aeval_rename]

theorem polynomial_bound_of_solution_degree (h₁ : extended_substitution_quotient_size_condition) (h₂ : solution_degree_bound) : matrix_height_of_siegel_generator_step := by
  intro a G G' exists_square_parameter_configuration F γ σ _ _ _ _ _ r g 𝓛 c₀ x V A ha h_loc_14065 ρ hρ 𝒮 c t ϑ Λ₀ Λ htx h_loc_18029 h_le_7423 hΛ hc hreg h_loc_18213 hq h_arg_11738
    z' hz' hlo_136 h_arg_1396
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hsize := auxiliary_index_card_le exists_square_parameter_configuration g (card γ) (card σ) r 𝓛.s h_loc_18029.1 hs ha
  refine ⟨γ ⊕ (Fin (card σ) × γ), inferInstance, Sum.elim c fun p => z' p.1 p.2, card σ,
    fun b l => x l * 𝒮.extended_substitution c t ϑ (Sum.elim (z' b) 0) l, ?_, ?_, le_rfl, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact hsize.2
  · rintro (k | ⟨b, k⟩)
    · exact hc k
    · exact (hz' b k).trans hΛ
  · intro b l
    set w : (γ ⊕ Fin (card σ) × γ) ⊕ (σ ⊕ Fin r) → F := Sum.elim (Sum.elim c fun p => z' p.1 p.2) x with hw
    have hφ : w ∘ Sum.elim (fun k => .inl (.inl k)) (fun j => .inr (.inl (𝓛.e j))) = Sum.elim c t := by
      funext k
      rcases k with k | j
      · rfl
      · simp [hw, htx]
    have theta_pos_1 : Quo_100 (G g) w ϑ := by
      refine quotient_size_of_reindex (Sum.map Sum.inl id) ?_
      convert hq using 2
      funext k
      rcases k with k | j <;> rfl
    have hm := h₁ F γ σ _ 𝓛.s r 𝒮 c t ϑ (z' b) l w (G g) _ hφ (fun k => .inl (.inr (b, k))) rfl (.inr l)
      h_loc_18029.2.1 h_loc_18029.2.2.1 (h_loc_18029.2.2.2.1 l) theta_pos_1 hreg
    exact quot_of_size_mono hsize.1 hm
  · refine h₂ F γ σ r 𝓛 c₀ x V A h_loc_14065 ρ hρ 𝒮 c t ϑ htx h_loc_18213 h_arg_11738 z' Λ (h_le_7423.trans hΛ) hlo_136 fun b => ?_
    refine ⟨(h_arg_1396 b).1, fun I v hI wed_100 l => ⟨((h_arg_1396 b).2 I v hI wed_100 l).1, fun w hw => ?_⟩⟩
    exact (((h_arg_1396 b).2 I v hI wed_100 l).2 w hw).trans (Real.exp_le_exp.mpr hΛ)

end w_arith.Variants_1.FieldPointFunctor.number_field_integrality_condition_34
