module
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.DifferentialCoverTransform_M59972

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasureFamilies
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem relative_point_data_reduce_power {E : BlowupSequenceOpenCover L} {m r e : ℕ} (h0 : E.RelativeDifferentialPointData m r (E.P ^ e))
    (h4 : E.RelativeDifferentialPointData m r (E.P ^ e * E.Υ ^ 4)) : E.RelativeDifferentialPointData m r (E.P ^ e * E.Υ ^ 2) := by
  obtain ⟨a1, a2, -⟩ := h0
  obtain ⟨-, -, a3⟩ := h4
  have h_le_468 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hle : E.P ^ e ≤ E.P ^ e * E.Υ ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos h_le_468 2)
  refine ⟨a1.trans (by exact_mod_cast hle), a2.trans hle, Or.inl ?_⟩
  have h23 : E.P ^ e * E.Υ ^ 2 * E.Υ ≤ E.P ^ e * E.Υ ^ 4 := by
    rw [mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_le_468 (by norm_num))
  rcases a3 with a3 | a3
  · exact h23.trans ((Nat.le_mul_of_pos_right _ h_le_468).trans a3)
  · exact h23.trans a3.le

theorem encoding_size_bounds_transfer {E : BlowupSequenceOpenCover L} {m q q' : ℕ} {a b : galois_weight_type L} (ha : E.EncodingSizeBounds m a q) (hb : E.EncodingSizeBounds m b q') :
    E.EncodingSizeBounds m a q' :=
  ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, hb.2.2.2.2⟩

theorem residue_specialization_apply_1 (E : BlowupSequenceOpenCover L) (r : ℕ) {q : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (o : characteristic_locus) (j : E.w.D) :
    E.exists_residue_specialization r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  simp only [BlowupSequenceOpenCover.exists_residue_specialization, basis_coordinates_mod, repr_lift_apply]
  push_cast
  rfl

theorem val_cast_eq_cast_hom {n q : ℕ} [NeZero q] (h : n ∣ q) (x : ZMod q) :
    ((x.val : ℕ) : ZMod n) = ZMod.castHom h (ZMod n) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem residue_specialization_eq_cast_hom (E : BlowupSequenceOpenCover L) (r : ℕ) {q : ℕ} [NeZero q] (d : E.P ^ r ∣ q) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q)
    (o : characteristic_locus) (j : E.w.D) : E.exists_residue_specialization r X o j = ZMod.castHom d (ZMod (E.P ^ r)) (X o j) := by
  rw [residue_specialization_apply_1, val_cast_eq_cast_hom d]

theorem witt_modulus_transition (E : BlowupSequenceOpenCover L) {r e : ℕ} (hr : r ≤ e) {q₂ h_loc_24714 q₀ exists_ring_realization_of_stabilizer : ℕ} [NeZero q₂] [NeZero h_loc_24714]
    (h₂ : E.P ^ e ∣ q₂) (h₄ : E.P ^ e ∣ h_loc_24714)
    (X : characteristic_locus → mem_of_coordinate_extension E.w.D q₂) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D q₀) (H' : characteristic_locus → mem_of_coordinate_extension E.w.D exists_ring_realization_of_stabilizer) :
    E.exists_residue_specialization r (E.add_residue_representatives (E.combine_residues_mod_target r (fun ω j => -X ω j) H' h_loc_24714) (E.add_residue_representatives X Y)) = E.exists_residue_specialization r Y := by
  have h_le_7967 : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hr
  have d₂ : E.P ^ r ∣ q₂ := h_le_7967.trans h₂
  have h_le_4040 : E.P ^ r ∣ h_loc_24714 := h_le_7967.trans h₄
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  funext o j
  rw [residue_specialization_eq_cast_hom E r h_le_4040, residue_specialization_apply_1]
  simp only [BlowupSequenceOpenCover.add_residue_representatives, BlowupSequenceOpenCover.combine_residues_mod_target, map_add, map_natCast]
  rw [val_cast_eq_cast_hom d₂, map_add, map_natCast, residue_specialization_eq_cast_hom E r d₂, map_neg]
  push_cast
  have hz : ((E.P : ZMod (E.P ^ r))) ^ r = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [ZMod.natCast_zmod_val, hz, zero_mul, add_zero]
  abel

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasureFamilies

end
