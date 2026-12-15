module
public import P.LiftOfValuationAndNonresonance_M38405

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open scoped NNReal ENNReal
open IntermediateField

variable {F : Type} [Field F] [Algebra base_field F] {g : ℕ} {s : AbsoluteValueExtensionPoint} {v : Valuation F ℝ≥0}

private theorem valuation_det_le_one_2 {a : Matrix (Fin g) (Fin g) F} (h : ∀ i j, v (a i j) ≤ 1) : v a.det ≤ 1 := by
  rw [Matrix.det_apply']
  refine v.map_sum_le fun σ _ => ?_
  rw [map_mul, map_prod]
  refine mul_le_one' ?_ (Finset.prod_le_one' fun i _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]

private theorem valuation_le_of_gram_eq (hB : intermediate_valuation_restriction) {T f : Fin g → F} {ψ φ : F} (hT : IntegralDifferentialBasis v T) (hf : ∀ i, v (f i) ≤ 1)
    (e : gram_form_eq_quadratic_of_sum base_field ψ T = gram_form_eq_quadratic_of_sum base_field φ f) : v ψ ≤ v φ := by
  choose a ha hd using fun i => hT.span (f i) (hf i)
  obtain ⟨h₁, -, h₃⟩ := hB base_field F g T
  rw [h₁ φ f (Matrix.of a) hd] at e
  rw [((h₃ hT.basis).1 _).unique rfl e, map_mul]
  exact mul_le_of_le_one_right' (valuation_det_le_one_2 ha)

public theorem valuation_field_estimate_4 : valuation_extension_of_tangent_integrality := by
  intro hB hC hG hE hF hS hX F _ _ s v g
  have exists_chart_for_parameter_fiber (T : Fin g → F) (wed_100 : LocallyScaledValuation s v) (hT : Dua_100 base_field T) (hg : IntegralValuationPresentation s.v v T) :
      ∃ T' : Fin g → F, IntegralValuationFrame s v T' := by
    obtain ⟨T', b, g', sep⟩ := hS F s v g T hT hg
    obtain ⟨y, hy⟩ := hX F s v g T' wed_100 b sep
    let E := adjoin base_field (Set.range T')
    let t : Fin g → E := fun i => ⟨T' i, subset_adjoin _ _ ⟨i, rfl⟩⟩
    have top : adjoin base_field (Set.range t) = ⊤ := by
      apply lift_injective
      rw [lift_adjoin, lift_top, ← Set.range_comp]
      rfl
    have pow_dvd_of_mem_sup_span : IntegralValuationPresentation s.v (v.comap (algebraMap E F)) t := fun P => by
      rw [← g' P, Valuation.comap_apply]
      exact congrArg v (MvPolynomial.aeval_algebraMap_apply F t P).symm
    exact ⟨T', wed_100, hE.1 E F s v y g t (hG base_field E g t s s.v _ (hC s).1 top pow_dvd_of_mem_sup_span).1 hy (hE.2 E s _ g t top pow_dvd_of_mem_sup_span), g',
      sep, y, hy⟩
  refine ⟨exists_chart_for_parameter_fiber, ?_⟩
  rintro _ _ ⟨wed_100, T, ψ, hT, rfl, rfl⟩
  refine ⟨?_, fun f φ hf e => valuation_le_of_gram_eq hB hT hf e⟩
  obtain ⟨T', h⟩ := exists_chart_for_parameter_fiber T wed_100 hT.basis (hF F s v g T wed_100 hT)
  obtain ⟨ψ', e, -⟩ := ((hB base_field F g T').2.2 h.frame.basis).1 (gram_form_eq_quadratic_of_sum base_field ψ T)
  exact ⟨T', ψ', h, e, le_antisymm (valuation_le_of_gram_eq hB h.frame hT.mem e.symm) (valuation_le_of_gram_eq hB hT h.frame.mem e)⟩

end w_arith.AbelianHeights_1.Dual
