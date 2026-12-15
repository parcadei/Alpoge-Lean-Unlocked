module

public import P.WeightedSequenceElement_M13559
public import P.PolynomialExpressionBoundMapOfMonomial_M36053
public import P.SiegelUniformizationOfSameFibers_M60428

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1.WittRootIndices
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : BlowupSequenceOpenCover L}

def colored_weight_sequence (F : E.WeightSequenceData) {m : ℕ} (C : characteristic_locus → Fin m) (j : ℕ) :=
  fun ω => ((fun i : Fin (j + 1) => F.X.δ i ω), ((fun i : Fin F.S.r => F.X.H i ω), C ω))

def indexed_weight_sequence (F : E.WeightSequenceData) (j : ℕ) := fun ω => (F.X.exists_residue_specialization (j + 1) ω, F.X.V ω, F.X.A ω)

theorem observable_weight_coordinate (F : E.WeightSequenceData) {m : ℕ} (C : characteristic_locus → Fin m)
    (hC : observable_relation C (fun ω => (F.X.V ω, F.X.A ω)))
    (h_le_2823 : observable_relation (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    {j : ℕ} (hj : j < F.S.r) : witt_lift_matrix_condition E.w.W (colored_weight_sequence F C j) = witt_lift_matrix_condition E.w.W (indexed_weight_sequence F j) := by
  have h1 := Local_1.ResidueConfigurations_1.invariant_pair_family.residue_triple_to_digits F.X j hj
  have h2 := Local_1.ResidueConfigurations_1.invariant_pair_family.digits_to_residue_triple F.X j hj
  have hH := Local_1.ResidueConfigurations_1.invariant_pair_family.observable_coordinates_of_pair F.X
  apply valuation_matrix_eq_of_same_fibers
  · intro ω ω' h
    simp only [indexed_weight_sequence, Prod.mk.injEq] at h
    have e2 := h2 ω ω' (by simp only [Prod.mk.injEq]; exact h)
    simp only [Prod.mk.injEq] at e2
    have scaled_pairing_coeff_square_bound := hH ω ω' (by simp only [Prod.mk.injEq]; exact ⟨h.2.1, h.2.2⟩)
    have assemble_modular_levels := hC ω ω' (by simp only [Prod.mk.injEq]; exact ⟨h.2.1, h.2.2⟩)
    simp only [colored_weight_sequence, Prod.mk.injEq]
    exact ⟨e2.1, scaled_pairing_coeff_square_bound, assemble_modular_levels⟩
  · intro ω ω' h
    simp only [colored_weight_sequence, Prod.mk.injEq] at h
    have h_loc_1089 := h_le_2823 ω ω' (by simp only [Prod.mk.injEq]; exact h.2)
    simp only [Prod.mk.injEq] at h_loc_1089
    have e1 := h1 ω ω' (by simp only [Prod.mk.injEq]; exact ⟨h.1, h_loc_1089⟩)
    simp only [Prod.mk.injEq] at e1
    simp only [indexed_weight_sequence, Prod.mk.injEq]
    exact e1

theorem uniform_weight_observable_bound (F : E.WeightSequenceData) {m : ℕ} (C : characteristic_locus → Fin m)
    (hU : siegel_uniformization_1 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : observable_relation C (fun ω => (F.X.V ω, F.X.A ω)))
    (h_le_2823 : observable_relation (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    ∃ 𝒦 : Set E.w.W.M.F, AdditivePairingCone 𝒦 ∧ (∀ i < F.S.r, witt_lift_matrix_condition E.w.W (F.X.δ i) ∈ 𝒦) ∧
      (∀ i < F.S.r, witt_lift_matrix_condition E.w.W (F.X.H i) ∈ 𝒦) ∧ witt_lift_matrix_condition E.w.W C ∈ 𝒦 ∧
      (∀ j < F.S.r, witt_lift_matrix_condition E.w.W (fun ω => (F.X.δ j ω, F.X.H j ω)) = witt_lift_matrix_condition E.w.W (F.X.δ j) ⊞₂ witt_lift_matrix_condition E.w.W (F.X.H j)) ∧
      ∀ j < F.S.r, witt_lift_matrix_condition E.w.W (colored_weight_sequence F C j) = prime_power_fiber_scaling_finset_sum (Finset.range (j + 1)) (fun i => witt_lift_matrix_condition E.w.W (F.X.δ i)) ⊞₂
        (prime_power_fiber_scaling_finset_sum (Finset.range F.S.r) (fun i => witt_lift_matrix_condition E.w.W (F.X.H i)) ⊞₂ witt_lift_matrix_condition E.w.W C) :=
  GaloisSubfields.galois_weight_observable_bound F C hU hC h_le_2823

theorem joint_weight_observable_bound (F : E.WeightSequenceData) {m : ℕ} (C : characteristic_locus → Fin m)
    (hU : siegel_uniformization_1 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : observable_relation C (fun ω => (F.X.V ω, F.X.A ω)))
    (h_le_2823 : observable_relation (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    weighted_sequence_element F ⊞₂ coloring_weight F C =
      prime_power_fiber_scaling_finset_sum (Finset.range F.S.r) fun j => (F.σ j - F.σ (j + 1)).toNNReal • witt_lift_matrix_condition E.w.W (colored_weight_sequence F C j) := by
  classical
  obtain ⟨𝒦, h, hδ, hH, mem_of_coeff_mem, h_loc_7251, h_loc_13034⟩ := uniform_weight_observable_bound F C hU hC h_le_2823
  have h0 : ∀ j, F.S.r ≤ j → F.σ j = 0 := fun j hj => F.finite_matrix_identity_3 j (F.r_eq ▸ hj)
  let d : ℕ → E.w.W.M.F := fun i => if i < F.S.r then witt_lift_matrix_condition E.w.W (F.X.δ i) else 0
  let e : ℕ → E.w.W.M.F := fun i => if i < F.S.r then witt_lift_matrix_condition E.w.W (F.X.H i) else 0
  have hd : ∀ i, d i ∈ 𝒦 := fun i => by
    by_cases hi : i < F.S.r
    · simp only [d, hi, ↓reduceIte]; exact hδ i hi
    · simp only [d, hi, ↓reduceIte]; exact h.zero
  have he : ∀ i, e i ∈ 𝒦 := fun i => by
    by_cases hi : i < F.S.r
    · simp only [e, hi, ↓reduceIte]; exact hH i hi
    · simp only [e, hi, ↓reduceIte]; exact h.zero
  have key := FiniteEnumeration.finset_sum_character_smul_add h hd he mem_of_coeff_mem F.σ F.scale_witness h0
  have eT : weighted_sequence_element F = prime_power_fiber_scaling_finset_sum (Finset.range F.S.r) fun j => (F.σ j).toNNReal • (d j ⊞₂ e j) := by
    rw [PrimeAverages.sum_character_range_eq_univ h fun i _ => h.smul _ _ (h.box _ (hd i) _ (he i))]
    unfold weighted_sequence_element
    refine PrimeAverages.finset_sum_character_congr_1 fun j _ => ?_
    simp only [d, e, j.isLt, ↓reduceIte]
    rw [h_loc_7251 j j.isLt]
  have eA : coloring_weight F C = (prime_power_fiber_scaling_finset_sum (Finset.range F.S.r) fun j => (F.σ 0 - F.σ j).toNNReal • e j) ⊞₂
      (F.σ 0).toNNReal • witt_lift_matrix_condition E.w.W C := by
    rw [PrimeAverages.sum_character_range_eq_univ h fun i _ => h.smul _ _ (he i)]
    unfold coloring_weight
    congr 1
    refine PrimeAverages.finset_sum_character_congr_1 fun j _ => ?_
    simp only [e, j.isLt, ↓reduceIte]
  rw [eT, eA, key]
  refine PrimeAverages.finset_sum_character_congr_1 fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [h_loc_13034 j hj']
  congr 2
  · exact PrimeAverages.finset_sum_character_congr_1 fun i hi => by
      simp only [d, lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.1 hi)) hj', ↓reduceIte]
  · congr 1
    exact PrimeAverages.finset_sum_character_congr_1 fun i hi => by simp only [e, Finset.mem_range.1 hi, ↓reduceIte]

theorem valuation_weight_coordinate_eq (F : E.WeightSequenceData) :
    ∃ 𝒦 : Set E.w.W.M.F, AdditivePairingCone 𝒦 ∧ (∀ j < F.S.r, witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) F.X.indexed_characteristic_locus) ∈ 𝒦) ∧
      witt_lift_matrix_condition E.w.W F.X.V ∈ 𝒦 ∧ witt_lift_matrix_condition E.w.W F.X.A ∈ 𝒦 ∧
      ∀ j < F.S.r, witt_lift_matrix_condition E.w.W (indexed_weight_sequence F j) = witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) F.X.indexed_characteristic_locus) ⊞₂ (witt_lift_matrix_condition E.w.W F.X.V ⊞₂ witt_lift_matrix_condition E.w.W F.X.A) := by
  obtain ⟨𝒦, h, hr, wed_100, ha⟩ := NumberFieldGalois.valuation_matrices_mem F
  refine ⟨𝒦, h, fun j hj => ?_, wed_100, ha, fun j _ => FieldMeasureDecomposition.valuation_pair_sum_identity F j⟩
  rw [FieldMeasureDecomposition.indexed_valuation_eq_residue]
  exact hr j hj

theorem valuation_weight_sum_identity (F : E.WeightSequenceData) :
    weight_sequence_element F = prime_power_fiber_scaling_finset_sum (Finset.range F.S.r) fun j => (F.σ j - F.σ (j + 1)).toNNReal • witt_lift_matrix_condition E.w.W (indexed_weight_sequence F j) := by
  obtain ⟨𝒦, h, hg, wed_100, ha, hsplit⟩ := valuation_weight_coordinate_eq F
  have h0 : ∀ j, F.S.r ≤ j → F.σ j = 0 := fun j hj => F.finite_matrix_identity_3 j (F.r_eq ▸ hj)
  have hva : witt_lift_matrix_condition E.w.W F.X.V ⊞₂ witt_lift_matrix_condition E.w.W F.X.A ∈ 𝒦 := h.box _ wed_100 _ ha
  have hG : (prime_power_fiber_scaling_finset_sum (Finset.range F.S.r) fun j => (F.σ j - F.σ (j + 1)).toNNReal • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) F.X.indexed_characteristic_locus))
      ∈ 𝒦 := FiniteEnumeration.finset_sum_mem_cone h fun j hj => h.smul _ _ (hg j (Finset.mem_range.1 hj))
  rw [PrimeAverages.finset_sum_character_congr_1 (v := fun j => (F.σ j - F.σ (j + 1)).toNNReal • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) F.X.indexed_characteristic_locus) ⊞₂
      (F.σ j - F.σ (j + 1)).toNNReal • (witt_lift_matrix_condition E.w.W F.X.V ⊞₂ witt_lift_matrix_condition E.w.W F.X.A)) fun j hj => by
        rw [hsplit j (Finset.mem_range.1 hj), smul_metric_cone_box],
    PrimeAverages.pair_finset_sum h (fun j hj => h.smul _ _ (hg j (Finset.mem_range.1 hj))) (fun j _ => h.smul _ _ hva),
    FiniteEnumeration.sum_smul_eq_sum_smul_const h hva, Finset.range_eq_Ico, FiniteEnumeration.bounded_filtration_square_formula F.σ F.scale_witness h0 (Nat.zero_le _),
    ← Finset.range_eq_Ico]
  unfold weight_sequence_element WeightSequenceData.lagrange_numerator BlowupSequenceOpenCover.scaled_coordinate_measure
  rw [← F.r_eq, smul_metric_cone_box]
  exact h.indep_pair_reassoc hG (h.smul _ _ wed_100) (h.smul _ _ ha)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1.WittRootIndices

end
