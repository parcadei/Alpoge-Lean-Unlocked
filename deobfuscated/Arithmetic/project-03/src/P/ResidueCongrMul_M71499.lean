module
public import P.ReducedPeriodEntry_M52602

@[expose] public section

noncomputable section

namespace Corollaries_1.Curves_1

open w_arith.V

namespace weighted_filtration_pullback_condition

variable {L F : Type} [Field L] [Field F] (z : FieldValuedPoint L F)

private theorem val_eq_hom_of_mem {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [FieldValuedPoint.val, h]

private theorem has_value_at_add {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hb, val_eq_hom_of_mem z (z.A.add_mem ha hb), ← map_add]
  rfl

private theorem residue_congr_mul {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hb, val_eq_hom_of_mem z (z.A.mul_mem ha hb), ← map_mul]
  rfl

private theorem val_flip_signs {a : L} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [val_eq_hom_of_mem z ha, val_eq_hom_of_mem z (z.A.neg_mem ha), ← map_neg]
  rfl

private theorem place_val_zero : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z z.A.zero_mem, ← map_zero z.φ]
  rfl

private theorem val_100 : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z z.A.one_mem, ← map_one z.φ]
  rfl

end weighted_filtration_pullback_condition

open weighted_filtration_pullback_condition in
theorem number_field_tower_property : weighted_filtration_pullback_condition := by
  intro L F M _ _ _ _ N S z hz
  refine ⟨{
    V := fun α ρ l => {a | a ∈ z.A ∧ z.val a ∈ S.V α ρ l}
    mono := fun α ρ ρ' l l' hρ hl a ha => ⟨ha.1, S.mono α ρ ρ' l l' hρ hl ha.2⟩
    zero_mem := fun α ρ l => ⟨z.A.zero_mem, by rw [place_val_zero]; exact S.zero_mem α ρ l⟩
    one_mem := ⟨z.A.one_mem, by rw [val_100]; exact S.one_mem⟩
    neg_mem := fun α ρ l a ha => ⟨z.A.neg_mem ha.1, by rw [val_flip_signs z ha.1]; exact S.neg_mem α ρ l _ ha.2⟩
    add_mem := fun α ρ l a b ha hb =>
      ⟨z.A.add_mem ha.1 hb.1, by rw [has_value_at_add z ha.1 hb.1]; exact S.add_mem α ρ l _ _ ha.2 hb.2⟩
    mul_mem := fun α β ρ ρ' l l' a b ha hb =>
      ⟨z.A.mul_mem ha.1 hb.1, by rw [residue_congr_mul z ha.1 hb.1]; exact S.mul_mem α β ρ ρ' l l' _ _ ha.2 hb.2⟩
    inv_mem := fun j hj => by
      have e : algebraMap ℚ L (j : ℚ)⁻¹ = (j : L)⁻¹ := by simp
      refine ⟨e ▸ (hz j hj).1, ?_⟩
      rw [e, (hz j hj).2]
      simpa using S.inv_mem j hj }, fun α ρ l a => Iff.rfl⟩

end Corollaries_1.Curves_1
