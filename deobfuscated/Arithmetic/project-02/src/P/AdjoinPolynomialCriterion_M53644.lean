import P.GradedOperatorExpansion_M36065
import P.ExistsFiniteFiberOffExceptionalSet_M85140

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem adjoin_polynomial_criterion : polynomial_field_hypothesis := by
  intro G K hF hR L Ω F _ _ _ _ _ _ t hB X b S M hM S' M' hM' j h1 h2 π hπ
  have hm := K.move L Ω F t hB X b S' M' hM' F j h1
  rw [show b.1.comap j.τ.toRingHom = b.1 from Valuation.ext h2] at hm
  obtain ⟨I, ist_101, ite_101, e, he, map_tensor_action_1⟩ := hF L Ω F t hB X b S M hM S' _ hm π fun i => Valuation.ext (hπ i)
  have r := hR L Ω F t hB X b S M hM S' _ hm e map_tensor_action_1
  refine ⟨I, ist_101, ite_101, ?_⟩
  rw [← he]
  refine ⟨fun β => (r β).2.1, fun x β => (r β).1 x, fun β => Eq.trans ?_ (r β).2.2, e.bijective,
    fun β f hf => ((map_tensor_action_1 β).2 f hf).1⟩
  exact congrArg (fun a => eta_100 (M'.v _ a)) (j.σ.apply_symm_apply _).symm

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
