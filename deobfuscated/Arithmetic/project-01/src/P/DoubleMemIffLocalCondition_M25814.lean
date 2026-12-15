import P.ThetaValueCompatibility_M39927
import P.DifferentialMembershipIff_M69118
import P.ExistsProjectiveDataAtBlowupStage_M96811

namespace shafarevich_finiteness_3

open NumberField IntermediateField Eff_100 NumberFieldEmbeddings_1

theorem double_mem_iff_local_condition {K : Ground_1} [NumberField K] {A : AbelianVariety_1 K} {b : ℕ} {δ : 𝓞 K} :
    A.ThetaValueCompatibility b δ ↔ NumberFieldEmbeddings_1.ThetaValueCompatibility b (δ : K) A.to_abelian_variety_2 :=
  and_congr_right' (forall_congr' fun w => ⟨fun h E u => period_cover_representation.1 (h ((norm_eq_one_iff_not_mem_ideal E δ).1 u)), fun h u =>
    (PairedCoreHypotheses.nonempty_tagged_preservation w).elim fun E => period_cover_representation.2 (h ⟨E.p, E.e, E.above⟩ ((norm_eq_one_iff_not_mem_ideal _ δ).2 u))⟩)

theorem field_condition_of_integral_condition {L b} (h : bounded_field_list L b) : algebraic_list_bound L b := by
  intro α _ δ d o
  have e {x} {A : AbelianVariety_1 ℚ⟮α⟯} : CompatiblePolynomialPresentation x A ↔ NumberFieldEmbeddings_1.CompatiblePolynomialPresentation x A.to_abelian_variety_2 :=
    and_congr_right' (and_congr_right' box_cone_iff_affine_ratio_cover)
  have c : (((2 * δ : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : Algebraic_1) = 2 * ((δ : ℚ⟮α⟯) : Algebraic_1) := rfl
  obtain ⟨p, q⟩ := h α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o)
    (δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom)
  rw [← c] at p q
  exact ⟨fun x hx => (p x hx).elim fun A k => ⟨to_abelian_variety_1 A, double_mem_iff_local_condition.2 k.1, e.2 k.2⟩,
    fun _ good => (q _ (double_mem_iff_local_condition.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩

theorem number_field_computability : computable_algebraic_lists_of_coding := fun c => (NumberFieldEmbeddings_1.number_field_computability c).imp
  (fun k G b => (k G b).imp fun _ h => ⟨h.1, field_condition_of_integral_condition h.2⟩)
  fun k G => (k G).imp fun _ h => ⟨h.1, fun b => field_condition_of_integral_condition (h.2 b)⟩

end shafarevich_finiteness_3
