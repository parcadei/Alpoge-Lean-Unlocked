module
public import P.DistinctCoordinateModuliAux_M66157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.WittRootMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem coordinate_residue_family (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y)
    (a : ι → galois_weight_type L) (m : ℕ) {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z)) (hx : q x = n₁) (hz : ∀ z, z ≠ x → q z = n₂) (blo_104 : E.coordinate_extension_condition X)
    (hF : ∀ z, E.EncodingSizeBounds m (a z) (q z)) :
    E.residue_family_element a q X = E.ℛ.pow_100 (a x) n₁ (cast_coordinate_family hx (X x)) ⊞₂ E.ℛ.pow_100 (a y) n₂ (cast_coordinate_family (hz y hxy.symm) (X y)) ⊞₂
      E.residue_family_element (fun z : pair_index_type x y => a z.1) (fun _ => n₂) (fun z => cast_coordinate_family (hz z.1 z.2.1) (X z.1)) := by
  let U := cast_coordinate_family hx (X x)
  let Y₀ := cast_coordinate_family (hz y hxy.symm) (X y)
  let T₀ : pair_index_type x y → characteristic_locus → mem_of_coordinate_extension E.w.D n₂ := fun z => cast_coordinate_family (hz z.1 z.2.1) (X z.1)
  let a' : Option (Option (pair_index_type x y)) → galois_weight_type L := fun o => match o with
    | none => a x
    | some none => a y
    | some (some z) => a z.1
  let qq := GaloisMeasureFamilies.nested_option_cases (ι := pair_index_type x y) n₁ n₂ n₂
  let vector_action_mul_apply : ∀ o, characteristic_locus → mem_of_coordinate_extension E.w.D (qq o) := GaloisMeasureFamilies.extended_coordinate_family U Y₀ T₀
  have complex_real_data : siegel_uniformization_1 fun ω => (U ω, Y₀ ω, fun z => T₀ z ω) := distinct_coordinate_moduli_aux E hxy q X hx hz blo_104
  have hJX : E.coordinate_extension_condition vector_action_mul_apply := GaloisMeasureFamilies.galois_coordinate_relation _ _ _ complex_real_data
  have h_loc_15316 : ∀ o, E.EncodingSizeBounds m (a' o) (qq o) := by
    intro o
    rcases o with _ | _ | z
    · show E.EncodingSizeBounds m (a x) n₁
      rw [← hx]
      exact hF x
    · show E.EncodingSizeBounds m (a y) n₂
      rw [← hz y hxy.symm]
      exact hF y
    · show E.EncodingSizeBounds m (a z.1) n₂
      rw [← hz z.1 z.2.1]
      exact hF z.1
  have hX' := joint_iff_marginals_and_independence.1 hJX
  have hxo : ∀ o, mem_polar_cone_1 (E.ℛ.pow_100 (a' o) (qq o) (vector_action_mul_apply o)) ∧ bou_100 (vector_action_mul_apply o) (E.ℛ.pow_100 (a' o) (qq o) (vector_action_mul_apply o)) := by
    intro o
    have hT : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (a' o) :=
      ⟨(h_loc_15316 o).1, (h_loc_15316 o).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (h_loc_15316 o).2.2.2.1⟩
    exact ⟨E.ℛ.preserved_under_nonneg_shift (vector_action_mul_apply o) hT (h_loc_15316 o).2.2.2.2 (hX'.1 o), E.ℛ.fix (vector_action_mul_apply o) hT (h_loc_15316 o).2.2.2.2 (hX'.1 o)⟩
  have hD : E.w.W.IsDense := E.w.toMaskedCoefficientBounds.is_dense_of_hypotheses
  obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar hX'.2 hxo
  let e : Option (Option (pair_index_type x y)) ≃ ι := invariant_siegel_sum hxy
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ o, E.ℛ.pow_100 (a (e o)) (q (e o)) (X (e o)) = E.ℛ.pow_100 (a' o) (qq o) (vector_action_mul_apply o) := by
    intro o
    rcases o with _ | _ | z
    · show E.ℛ.pow_100 (a x) (q x) (X x) = E.ℛ.pow_100 (a x) n₁ (cast_coordinate_family hx (X x))
      exact power_basis_bound_cast E hx (a x) _
    · show E.ℛ.pow_100 (a y) (q y) (X y) = E.ℛ.pow_100 (a y) n₂ Y₀
      exact power_basis_bound_cast E _ (a y) _
    · show E.ℛ.pow_100 (a z.1) (q z.1) (X z.1) = E.ℛ.pow_100 (a z.1) n₂ (T₀ z)
      exact power_basis_bound_cast E _ (a z.1) _
  calc E.residue_family_element a q X = prime_power_fiber_scaling_finset_sum Finset.univ (fun i => E.ℛ.pow_100 (a i) (q i) (X i)) := rfl
    _ = prime_power_fiber_scaling_finset_sum (Finset.univ.map e.toEmbedding) (fun i => E.ℛ.pow_100 (a i) (q i) (X i)) := by
      rw [Finset.map_univ_equiv]
    _ = prime_power_fiber_scaling_finset_sum Finset.univ (fun o => E.ℛ.pow_100 (a (e o)) (q (e o)) (X (e o))) :=
      PrimeAverages.sum_character_map h_loc_5357 e.toEmbedding (fun o _ => by
        show E.ℛ.pow_100 (a (e o)) (q (e o)) (X (e o)) ∈ 𝒦
        rw [exists_ad_nilpotent_eigenvector_of_row_pairings o]
        exact hmem o)
    _ = prime_power_fiber_scaling_finset_sum Finset.univ (fun o => E.ℛ.pow_100 (a' o) (qq o) (vector_action_mul_apply o)) := by
      congr 1
      funext o
      exact exists_ad_nilpotent_eigenvector_of_row_pairings o
    _ = _ := GaloisMeasureFamilies.sum_option_option h_loc_5357 _ hmem

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.WittRootMeasure

end
