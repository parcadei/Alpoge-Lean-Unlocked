import P.ProjectiveImageCriterion_M51939
import P.RealAbsoluteValueEstimate_M35961

noncomputable section

namespace w_arith.EffectiveForm_1

open Module IntermediateFieldIndependence_2 IntermediateField DynamicalSetting_1 ValuedFieldExtensions_5 ValuedFieldExtensions_5.Data_1 ValuedFieldExtensions_5.IntegralZeroSetBounds
open scoped Classical

theorem finite_subfield_polynomial_relation : polynomial_extension_condition_3 := by
  intro o nhds_within_eq_of_generation_bounds k K _ _ _ _ X s b hb L
  have pd := nhds_within_eq_of_generation_bounds.frobenius_filtration_independence_bound k K
  have cl := o.exists_map_of_projective_relations.has_100
  have fin := finite_grid_zero_set cl o.val.relation_of_nonmembership hb L
  have h (c : k) := pd.zeros _ (sub_ne_zero.mpr (frame_ne_constant X c))
  have le (c : k) : (h c).1.toFinset.card ≤ finrank_adjoin_le_card_of_galois_labels X := by
    rw [← Set.ncard_eq_toFinset_card _ (h c).1]
    refine (h c).2.1.trans ?_
    rw [sub_eq_add_neg, ← map_neg]
    exact (pd.add _ _).trans (by rw [pd.const, (pd.rank _ (frame_ne_constant X)).1]; rfl)
  refine ⟨fin.toFinset.card, ?_, fun i => fin.toFinset.equivFin.symm i, ?_⟩
  · refine le_trans (Finset.card_le_card (t := Finset.univ.biUnion fun t : Fin s × Fin s × Fin (L + 1) =>
      (h (b t.1 + (t.2.2 : ℕ) * (b t.2.1 - b t.1))).1.toFinset) fun y hy => ?_) ?_
    · obtain ⟨h1, -, i, j, l, hl, h2⟩ := fin.mem_toFinset.mp hy
      exact Finset.mem_biUnion.mpr ⟨(i, j, ⟨l, by omega⟩), Finset.mem_univ _,
        (Set.Finite.mem_toFinset _).mpr (h2 ▸ cl.field_extension_condition_31 k K y _ h1)⟩
    · exact (Finset.card_biUnion_le_card_mul _ _ _ fun t _ => le _).trans (by simp [mul_assoc])
  · ext y
    exact ⟨fun ⟨i, e⟩ => e ▸ fin.mem_toFinset.mp (fin.toFinset.equivFin.symm i).2,
      fun hy => ⟨fin.toFinset.equivFin ⟨y, fin.mem_toFinset.mpr hy⟩, by simp⟩⟩

end w_arith.EffectiveForm_1
