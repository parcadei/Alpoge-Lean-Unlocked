import P.CoefficientBoundOfAlgebraicIndependenc_M87277

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Height

open Module
open scoped NNReal

namespace SubmoduleBounds

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem finite_dimensional_of_bounded_subspace_1 {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {W : Submodule Ω V} (h : is_bounded_subspace ν W) :
    FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, he, -⟩ := h
  subst he
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem weighted_subspace_height_bot (hA : ValuationNormMeanHypotheses) (hB : TrivialPolynomialReduction L t) (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) :
    weighted_subspace_height ν (⊥ : Submodule Ω V) = 0 := by
  have wed_100 : ∀ b : AbsoluteValueExtensionPoint L t, eta_100 (compact_chart_density_gluing Ω (ν b) (exists_valuation_adapted_coordinates (⊥ : Submodule Ω V))) = eta_100 (b.1 1) := by
    intro b
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by rw [finrank_bot]; infer_instance
    simp [compact_chart_density_gluing]
  simp only [weighted_subspace_height, wed_100]
  exact ((hA.mean L Ω t hB).product 1 one_ne_zero).2

end SubmoduleBounds

theorem valued_submodule_estimate_1 : valuation_span_condition_1 := by
  intro hA L Ω _ _ _ t hB V _ _ ν W a hW
  have hD := hA.degree L Ω t hB V V V
  have := SubmoduleBounds.finite_dimensional_of_bounded_subspace_1 hW
  refine ⟨SubmoduleBounds.weighted_subspace_height_bot hA hB ν, fun a' ha h U hU => ?_, fun W' hW' hr h hd U hU => ?_,
    fun v wed_100 height_cons_one_le_sum U hU => ?_⟩
  · have h1 := h U hU
    have h2 : (finrank Ω U : ℝ) ≤ finrank Ω W := by exact_mod_cast Submodule.finrank_mono hU
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 h2)]
  · have : FiniteDimensional Ω W' := Submodule.finiteDimensional_of_le hW'
    have : FiniteDimensional Ω U := Submodule.finiteDimensional_of_le hU
    have hrR : (finrank Ω W : ℝ) = finrank Ω W' + 1 := by exact_mod_cast hr
    by_cases hUW : U ≤ W'
    · have h1 := h U hUW
      rw [hrR]
      linarith
    · have hsup : U ⊔ W' = W := by
        apply Submodule.eq_of_le_of_finrank_eq (sup_le hU hW')
        have hlt : W' < U ⊔ W' := lt_of_le_of_ne le_sup_right fun h => hUW (by rw [h]; exact le_sup_left)
        have h1 := Submodule.finrank_lt_finrank_of_lt hlt
        have h2 := Submodule.finrank_mono (sup_le hU hW')
        omega
      have hsub := hD.matrix_relation_of_intertwining ν U W' (by rw [hsup]; exact hW)
      rw [hsup] at hsub
      have h1 := h (U ⊓ W') inf_le_right
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq U W'
      rw [hsup] at hdim
      have h_loc_11218 : (finrank Ω W : ℝ) + finrank Ω (U ⊓ W' : Submodule Ω V) = finrank Ω U + finrank Ω W' := by
        exact_mod_cast hdim
      have h3 : (finrank Ω W' : ℝ) - finrank Ω (U ⊓ W' : Submodule Ω V) = finrank Ω W - finrank Ω U := by
        linarith
      rw [h3] at h1
      linarith
  · have hl := (hD.line ν W v hW wed_100 height_cons_one_le_sum).2
    have h1 : finrank Ω (Ω ∙ v) = 1 := finrank_span_singleton height_cons_one_le_sum
    have : FiniteDimensional Ω U := Submodule.finiteDimensional_of_le hU
    have h2 := Submodule.finrank_mono hU
    rw [h1] at h2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with h0 | h0
    · have h_loc_10578 : U = ⊥ := Submodule.finrank_eq_zero.1 h0
      subst h_loc_10578
      rw [h1, h0, SubmoduleBounds.weighted_subspace_height_bot hA hB ν, hl]
      simp
    · have dedekind_valuation : U = Ω ∙ v := Submodule.eq_of_le_of_finrank_eq hU (by rw [h0, h1])
      subst dedekind_valuation
      simp

end w_arith.IntermediateFieldIndependence_2.Height
