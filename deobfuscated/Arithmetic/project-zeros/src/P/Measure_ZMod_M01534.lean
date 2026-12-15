module
public import P.FiniteMeasureScaleBounds_M03453
public import P.FrameMassUnionLeSum_M72227
public import P.BoundedParameterSetAtZero_M54249
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

variable {w : com_125.FlatUltrafilterModel} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem split {Q₂ Q measure_index_size : ℕ} [NeZero Q₂] [NeZero Q] [NeZero measure_index_size]
    (y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂)) (y₀ : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size))
    (y₁ : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q)) (A : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂)
    (B' : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q) (Z : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size)
    (hU : siegel_uniformization_1 fun o => (A o, (B' o, Z o))) :
    matrix_family_bilinear_form (y.Y A ⊞₂ (y₀.Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')) (y.Y A ⊞₂ y₁.Y (fun o => combine_residue_families_1 (B' o) (Z o))) = isi_100 (y.Y A) ^ 2 + matrix_family_bilinear_form (y₀.Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') (y₁.Y (fun o => combine_residue_families_1 (B' o) (Z o))) ∧
      matrix_family_bilinear_form (y.Y A ⊞₂ (y₀.Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')) (y.Y A) = isi_100 (y.Y A) ^ 2 ∧
      matrix_family_bilinear_form (y.Y (fun o => combine_residue_families_1 (A o) (combine_residue_families_1 (B' o) (Z o))) ⊞₂ (y₀.Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')) (y.Y (fun o => combine_residue_families_1 (A o) (combine_residue_families_1 (B' o) (Z o)))) = isi_100 (y.Y (fun o => combine_residue_families_1 (A o) (combine_residue_families_1 (B' o) (Z o)))) ^ 2 ∧
      isi_100 (y.Y (fun o => combine_residue_families_1 (A o) (combine_residue_families_1 (B' o) (Z o)))) = isi_100 (y.Y A) := by
  obtain ⟨hA, hV, hI⟩ := uniform_pair_iff.1 hU
  obtain ⟨hB, int_109, -⟩ := uniform_pair_iff.1 hV
  have h_mem_481 : siegel_uniformization_1 fun o => combine_residue_families_1 (B' o) (Z o) :=
    siegel_uniformization_translate (A := B') (V := Z) hV fun z α => ((z α).val : ZMod Q)
  have hU' : siegel_uniformization_1 fun o => (combine_residue_families_1 (A o) (combine_residue_families_1 (B' o) (Z o)), (B' o, Z o)) := by
    refine siegel_uniformization_1.siegel_uniformization_of_ker_eq hU fun ω ω' => ?_
    constructor
    · intro h
      simp only [Prod.mk.injEq] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨by rw [h1, h2, h3], h2, h3⟩
    · intro h
      simp only [Prod.mk.injEq] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨?_, h2, h3⟩
      funext α
      have := congrFun h1 α
      simp only [combine_residue_families_1] at this
      rw [h2, h3] at this
      exact add_right_cancel this
  obtain ⟨hA', -, hI'⟩ := uniform_pair_iff.1 hU'
  have h_loc_2979 : observable_relation Z (fun o => (B' o, Z o)) := fun ω ω' h => congrArg Prod.snd h
  have spec_sup_to_inverse : observable_relation B' (fun o => (B' o, Z o)) := fun ω ω' h => congrArg Prod.fst h
  have h_loc_19925 : observable_relation (fun o => combine_residue_families_1 (B' o) (Z o)) (fun o => (B' o, Z o)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [h.1, h.2]
  have hs : bou_100 (fun o => (B' o, Z o)) (y₀.Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') :=
    (box_cone_and_is_closed_of_bounded_parameters _).1.box _ (_root_.ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FiniteMeasureSum_3.bounded_parameter_of_observable_relation h_loc_2979 (y₀.fix Z int_109)) _ (_root_.ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FiniteMeasureSum_3.bounded_parameter_of_observable_relation spec_sup_to_inverse (bounded_parameter_set_of_loc hB.1))
  have ht : bou_100 (fun o => (B' o, Z o)) (y₁.Y fun o => combine_residue_families_1 (B' o) (Z o)) :=
    _root_.ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FiniteMeasureSum_3.bounded_parameter_of_observable_relation h_loc_19925 (y₁.fix _ h_mem_481)
  have h0 : bou_100 (fun o => (B' o, Z o)) (0 : w.A.M.F) := (box_cone_and_is_closed_of_bounded_parameters _).1.zero
  have n746359 : mem_polar_cone_1 (y.Y A) := mem_polar_cone_of_eq_zero w.A.prod (y.mean A hA)
  have h_loc_16534 : mem_polar_cone_1 (y.Y A ⊞₂ y.Y A) := mem_polar_cone_of_eq_zero w.A.prod (by rw [Mri_100.filtration_sum_projection, y.mean A hA, add_zero])
  have h_loc_550 : mem_polar_cone_1 (y.Y fun o => combine_residue_families_1 (A o) (combine_residue_families_1 (B' o) (Z o))) := mem_polar_cone_of_eq_zero w.A.prod (y.mean _ hA')
  have h_loc_4671 : mem_polar_cone_1 ((y.Y fun o => combine_residue_families_1 (A o) (combine_residue_families_1 (B' o) (Z o))) ⊞₂
      (y.Y fun o => combine_residue_families_1 (A o) (combine_residue_families_1 (B' o) (Z o)))) :=
    mem_polar_cone_of_eq_zero w.A.prod (by rw [Mri_100.filtration_sum_projection, y.mean _ hA', add_zero])
  have transformed_component := y.fix A hA
  have h_loc_15632 := y.fix _ hA'
  refine ⟨?_, ?_, ?_, int_108 y _ _ hA' hA⟩
  · rw [(polar_cone_of_indep hI n746359 n746359 h_loc_16534 transformed_component transformed_component hs ht).2.1, pairing_self_eq_norm_sq]
  · have := (polar_cone_of_indep hI n746359 n746359 h_loc_16534 transformed_component transformed_component hs h0).2.1
    rwa [box_zero_eq_top, matrix_family_pairing_comm _ (0 : w.A.M.F), bilinear_form_zero_left, add_zero, pairing_self_eq_norm_sq] at this
  · have := (polar_cone_of_indep hI' h_loc_550 h_loc_550 h_loc_4671 h_loc_15632 h_loc_15632 hs h0).2.1
    rwa [box_zero_eq_top, matrix_family_pairing_comm _ (0 : w.A.M.F), bilinear_form_zero_left, add_zero, pairing_self_eq_norm_sq] at this

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures
