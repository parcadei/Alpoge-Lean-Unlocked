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

namespace HadamardFieldMeasure

theorem coordinate_membership_bound : ∀ E : BlowupSequenceOpenCover L,
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Matrix ι ι ℤ) (coordinate_field_condition_var h_loc_24982 : ι → ℕ) [∀ i, NeZero (coordinate_field_condition_var i)]
      [∀ i, NeZero (h_loc_24982 i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (coordinate_field_condition_var i)) (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (h_loc_24982 i))
      (H : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)),
      (r : ℝ) ≤ E.Z ^ 3 → G.det = 1 → (∀ i, E.P ^ r ∣ h_loc_24982 i) →
      siegel_uniformization_1 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      siegel_uniformization_1 (exi_114 (fun ω i => NumberFieldMeasure_15.witt_matrix_coordinates E G r D H i ω) (fun ω i => NumberFieldMeasure_15.combine_coordinate_families (X i) (D i) ω)) := by
  intro E ι _ _ r G coordinate_field_condition_var h_loc_24982 _ _ X D H hlo_128 hG hD h
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hr : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
    have h' : (r : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := hlo_128.trans ((pow_le_pow_right₀ map_zeta_ratio (by norm_num)).trans (Nat.le_ceil _))
    exact_mod_cast h'
  have h1 := FiniteMeasureModels.siegel_uniformization_comp_equiv h
    (NumberFieldMeasure_15.MeasuredPlaces.residue_function_prod_equiv (D := E.w.D) (coordinate_field_condition_var := coordinate_field_condition_var) (h_loc_24982 := h_loc_24982) (Y := ι → mem_of_coordinate_extension E.w.D (E.slice_count r)))
  let Φ := (AddMonoidHom.id (∀ l, mem_of_coordinate_extension E.w.D (coordinate_field_condition_var l))).prodMap
    ((NumberFieldMeasure_15.MeasuredPlaces.prime_power_coordinate_hom E G r hD).prodMap (AddMonoidHom.id (ι → mem_of_coordinate_extension E.w.D (E.slice_count r))))
  have hΦ : Function.Surjective Φ := by
    simp only [Φ, AddMonoidHom.coe_prodMap, AddMonoidHom.coe_id]
    exact Function.surjective_id.prodMap
      ((NumberFieldMeasure_15.MeasuredPlaces.surjective_of_det_one E G r hD hG).prodMap Function.surjective_id)
  have h2 := h1.comp (prime_condition_of_surjective Φ hΦ)
  have h3 := FiniteMeasureModels.siegel_uniformization_comp_equiv h2
    (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (NumberFieldMeasure_15.MeasuredPlaces.residue_map_bijective_of_rank_bound E ι hr)))
  have h4 := FiniteMeasureModels.siegel_uniformization_comp_equiv h3 (Equiv.prodComm _ _)
  convert h4 using 1
  funext o
  refine Prod.ext ?_ rfl
  funext i j
  simp only [NumberFieldMeasure_15.witt_matrix_coordinates, NumberFieldMeasure_15.MeasuredPlaces.coordinate_extension_apply_1 E G r hD]
  rfl

end HadamardFieldMeasure

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
