module
public import P.CombineCoordinateFamilies_M58192
public import P.SurjectiveOfDetOne_M60251

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldMeasure_15

theorem coordinate_family_estimate_1 (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {coordinate_field_condition_var h_loc_24982 : ι → ℕ}
    [∀ i, NeZero (coordinate_field_condition_var i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (coordinate_field_condition_var i)) (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (h_loc_24982 i))
    (H : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊) (hX : ∀ i, E.P ^ r ∣ coordinate_field_condition_var i)
    (hD : ∀ i, E.P ^ r ∣ h_loc_24982 i) (i : ι) :
    E.exists_residue_specialization r (lift_coordinate_family E G (witt_matrix_coordinates E G r D H) (fun l => combine_coordinate_families (X l) (D l)) i) = E.matrix_prime_power_coordinates G r X i :=
  MeasuredPlaces.witt_matrix_coordinate_bound E G r X D H hr hX i

theorem coordinate_field_extension_bound (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {coordinate_field_condition_var h_loc_24982 : ι → ℕ} [∀ i, NeZero (coordinate_field_condition_var i)] [∀ i, NeZero (h_loc_24982 i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (coordinate_field_condition_var i))
    (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (h_loc_24982 i)) (H : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (hD : ∀ i, E.P ^ r ∣ h_loc_24982 i) (hG : G.det = 1)
    (h : siegel_uniformization_1 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω))))) :
    (∀ i, siegel_uniformization_1 (combine_coordinate_families (X i) (D i))) ∧ E.coordinate_extension_condition (lift_coordinate_family E G (witt_matrix_coordinates E G r D H) (fun l => combine_coordinate_families (X l) (D l))) ∧
      siegel_uniformization_1 (fun ω => ((fun i => combine_coordinate_families (X i) (D i) ω), ((fun i => D i ω), (fun i => H i ω)))) ∧
      siegel_uniformization_1 (fun ω => ((fun i => combine_coordinate_families (X i) (D i) ω),
        (fun i => lift_coordinate_family E G (witt_matrix_coordinates E G r D H) (fun l => combine_coordinate_families (X l) (D l)) i ω))) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h1 := FiniteMeasureModels.siegel_uniformization_comp_equiv h
    (MeasuredPlaces.residue_function_prod_equiv (D := E.w.D) (coordinate_field_condition_var := coordinate_field_condition_var) (h_loc_24982 := h_loc_24982) (Y := ι → mem_of_coordinate_extension E.w.D (E.slice_count r)))
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · have hb : padic_coefficient_condition (((Pi.evalAddMonoidHom (fun l => mem_of_coordinate_extension E.w.D (coordinate_field_condition_var l)) i).comp
        (AddMonoidHom.fst _ ((∀ l, mem_of_coordinate_extension E.w.D (h_loc_24982 l)) × (ι → mem_of_coordinate_extension E.w.D (E.slice_count r))))) :
        _ → mem_of_coordinate_extension E.w.D (coordinate_field_condition_var i)) := by
      refine prime_condition_of_surjective _ fun c => ⟨(Pi.single i c, 0), ?_⟩
      simp
    exact h1.comp hb
  · let Φ := (AddMonoidHom.id (∀ l, mem_of_coordinate_extension E.w.D (coordinate_field_condition_var l))).prodMap
      ((MeasuredPlaces.prime_power_coordinate_hom E G r hD).prodMap (AddMonoidHom.id (ι → mem_of_coordinate_extension E.w.D (E.slice_count r))))
    have hΦ : Function.Surjective Φ := by
      simp only [Φ, AddMonoidHom.coe_prodMap, AddMonoidHom.coe_id]
      exact Function.surjective_id.prodMap ((MeasuredPlaces.surjective_of_det_one E G r hD hG).prodMap Function.surjective_id)
    have h2 := h1.comp (prime_condition_of_surjective Φ hΦ)
    have h3 := FiniteMeasureModels.siegel_uniformization_comp_equiv h2
      (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (MeasuredPlaces.residue_map_bijective_of_rank_bound E ι hr)))
    have h4 := FiniteMeasureModels.siegel_uniformization_comp_equiv h3 (MeasuredPlaces.fiber_translation_equiv (fun y : ∀ l, mem_of_coordinate_extension E.w.D (coordinate_field_condition_var l) =>
      fun i j => ∑ l, (G i l : ZMod E.top) * (((y l j).val : ℕ) : ZMod E.top)))
    have h5 := h4.comp (prime_condition_of_surjective (AddMonoidHom.snd _ _) Prod.snd_surjective)
    unfold BlowupSequenceOpenCover.coordinate_extension_condition
    convert h5 using 1
    funext o i j
    simp only [lift_coordinate_family, witt_matrix_coordinates, MeasuredPlaces.coordinate_extension_apply_1 E G r hD]
    rfl
  · convert h1 using 1
    funext o
    rfl
  · let Φ := (AddMonoidHom.id (∀ l, mem_of_coordinate_extension E.w.D (coordinate_field_condition_var l))).prodMap
      ((MeasuredPlaces.prime_power_coordinate_hom E G r hD).prodMap (AddMonoidHom.id (ι → mem_of_coordinate_extension E.w.D (E.slice_count r))))
    have hΦ : Function.Surjective Φ := by
      simp only [Φ, AddMonoidHom.coe_prodMap, AddMonoidHom.coe_id]
      exact Function.surjective_id.prodMap ((MeasuredPlaces.surjective_of_det_one E G r hD hG).prodMap Function.surjective_id)
    have h2 := h1.comp (prime_condition_of_surjective Φ hΦ)
    have h3 := FiniteMeasureModels.siegel_uniformization_comp_equiv h2
      (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (MeasuredPlaces.residue_map_bijective_of_rank_bound E ι hr)))
    have h4 := FiniteMeasureModels.siegel_uniformization_comp_equiv h3 (MeasuredPlaces.fiber_translation_equiv (fun y : ∀ l, mem_of_coordinate_extension E.w.D (coordinate_field_condition_var l) =>
      fun i j => ∑ l, (G i l : ZMod E.top) * (((y l j).val : ℕ) : ZMod E.top)))
    convert h4 using 1
    funext o
    refine Prod.ext rfl ?_
    funext i j
    simp only [lift_coordinate_family, witt_matrix_coordinates, MeasuredPlaces.coordinate_extension_apply_1 E G r hD]
    rfl

end NumberFieldMeasure_15

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
