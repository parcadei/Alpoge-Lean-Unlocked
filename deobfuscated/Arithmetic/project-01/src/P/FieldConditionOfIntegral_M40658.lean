import P.DoubleMemIffLocalCondition_M25814
import P.BoundedAlgebraicListPresentation_M34646
import P.FrobeniusDerivativeCriterion_M15881

namespace shafarevich_finiteness_3

open NumberField IntermediateField Eff_100 NumberFieldEmbeddings_1

theorem field_condition_of_integral {L b} (h : intermediate_field_list_bound L b) : bounded_algebraic_list_presentation L b := by
  intro α _ δ d o
  have e {x} {A : AbelianVariety_1 ℚ⟮α⟯} : CompatiblePolynomialPresentation x A ↔ NumberFieldEmbeddings_1.CompatiblePolynomialPresentation x A.to_abelian_variety_2 :=
    and_congr_right' (and_congr_right' box_cone_iff_affine_ratio_cover)
  obtain ⟨p, q⟩ := h α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o)
    (δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom)
  exact ⟨fun x hx => (p x hx).elim fun A k => ⟨to_abelian_variety_1 A, double_mem_iff_local_condition.2 k.1, e.2 k.2⟩,
    fun _ good => (q _ (double_mem_iff_local_condition.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩

theorem number_field_computation_property : intermediate_field_computation_condition := ⟨NumberFieldEmbeddings_1.number_field_computation_property.1, fun c =>
  (NumberFieldEmbeddings_1.number_field_computation_property.2 c).imp (fun k G b => (k G b).imp fun _ h => ⟨h.1, field_condition_of_integral h.2⟩)
    fun k G => (k G).imp fun _ h => ⟨h.1, fun b => field_condition_of_integral (h.2 b)⟩⟩

end shafarevich_finiteness_3
