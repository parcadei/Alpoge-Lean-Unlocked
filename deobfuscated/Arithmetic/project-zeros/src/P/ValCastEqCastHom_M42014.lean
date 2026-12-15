module
public import P.CombineCoordinateFamilies_M58192
public import P.MeasureOrLe_M28963

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldMeasure_15.MeasuredPlaces

theorem val_cast_eq_cast_hom {n m : ℕ} [NeZero n] (h : m ∣ n) (a : ZMod n) :
    ((a.val : ℕ) : ZMod m) = ZMod.castHom h (ZMod m) a := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem prime_pow_dvd_top (E : BlowupSequenceOpenCover L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) : E.P ^ r ∣ E.top :=
  pow_dvd_pow _ hr

theorem top_eq_pow_mul_slice_count (E : BlowupSequenceOpenCover L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) : E.top = E.P ^ r * E.slice_count r := by
  unfold BlowupSequenceOpenCover.top BlowupSequenceOpenCover.slice_count
  rw [← pow_add, Nat.add_sub_cancel' hr]

theorem witt_matrix_coordinate_bound (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {coordinate_field_condition_var h_loc_24982 : ι → ℕ} [∀ i, NeZero (coordinate_field_condition_var i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (coordinate_field_condition_var i)) (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (h_loc_24982 i))
    (H : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊) (hX : ∀ i, E.P ^ r ∣ coordinate_field_condition_var i) (i : ι) :
    E.exists_residue_specialization r (lift_coordinate_family E G (witt_matrix_coordinates E G r D H) (fun l => combine_coordinate_families (X l) (D l)) i) = E.matrix_prime_power_coordinates G r X i := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  funext o j
  rw [PlaceDistributions.residue_specialization_apply_1, val_cast_eq_cast_hom (prime_pow_dvd_top E hr)]
  simp only [lift_coordinate_family, witt_matrix_coordinates, combine_coordinate_families, map_add, map_sum, map_mul, map_intCast, Nat.cast_add, Nat.cast_mul]
  simp only [map_natCast, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  have hx : ∀ l, ((((X l o j - (((D l o j).val : ℕ) : ZMod (coordinate_field_condition_var l))).val : ℕ) : ZMod (E.P ^ r))) =
      E.exists_residue_specialization r (X l) o j - E.exists_residue_specialization r (D l) o j := by
    intro l
    rw [val_cast_eq_cast_hom (hX l), map_sub, map_natCast, PlaceDistributions.residue_specialization_apply_1, PlaceDistributions.residue_specialization_apply_1,
      val_cast_eq_cast_hom (hX l)]
  simp only [hx, BlowupSequenceOpenCover.matrix_prime_power_coordinates, Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end NumberFieldMeasure_15.MeasuredPlaces

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
