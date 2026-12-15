import P.FiniteSupportFieldCondition_M06217
import P.Core_M99874

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Variants_1

open Module
open scoped NNReal Classical

open SubmoduleSystem in
theorem reduction_of_valuation_hypotheses : Ground_1 → CoordinateFrameHypotheses → simultaneous_model_existence_condition → Variants_1.finsupp_field_condition_1 := by
  intro G K N L Ω F _ _ _ _ _ _ t ht hg C
  have W := (SubmoduleSystem.done G K).1
  have exists_valuation_comparison_family := fun γ : Ω ≃ₐ[C.N.1] Ω => (W.submodule_valuation_condition_1 Ω F C.X ⟨C.ρ γ, γ.toRingEquiv, C.map_aeval_eq_aeval_map_of_compatible γ⟩ (C.fix γ)).2
  obtain ⟨r, e, he, li, inv, -⟩ := polynomial_relation_of_witt_and_dedekind G.valuation_group_data L Ω F t ht hg C (C.X.R 1 0) (G.has_100.field_algebra_condition_18 _ _ _)
    fun γ => (exists_valuation_comparison_family γ).1 1
  refine ⟨fun b => (valuation_linear_independence_criterion G K N W.frame_valuation L Ω F t ht hg C b 1 zero_le_one).1, C.N, r, e, he,
    fun γ b b' h a => ((exists_valuation_comparison_family γ).2 1 b.1 b'.1 h _).trans (congrArg _ ?_),
    valuation_rank_of_independence_and_basis G K N W.frame_valuation (absolute_value_condition_of_radial_contraction_1 G.has_100) (valuation_independence G K.gaussSum) L Ω F t ht hg C 1 zero_le_one r e li
      fun j => he ▸ Submodule.subset_span ⟨j, rfl⟩⟩
  simp only [map_sum, Algebra.smul_def, map_mul, C.map_aeval_eq_aeval_map_of_compatible, inv]

end w_arith.IntermediateFieldIndependence_2.Variants_1
