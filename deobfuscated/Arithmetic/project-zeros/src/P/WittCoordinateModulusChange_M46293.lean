module

public import P.PairedCoordinateValue_M45825
public import P.LiftChangeIndex_M20150
public import P.PadicCoefficientPi_M81318
public import P.EventFunctionalMono_M01722
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.NumberFieldGaloisActions

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem witt_coordinate_modulus_change : ∀ infinite_place_bounds_1 : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (eval_sum_elim_eq_algebra_map_mul : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q) (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q'),
      E.galois_coordinate_compatibility_1 infinite_place_bounds_1 eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses →
    ∀ r : ℕ, E.RelativeDifferentialPointData m r q' → ∀ k : κ, ∃ Ê : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r),
      siegel_uniformization_1 (fun o => (Ê o, (fun k' => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k' o), fun b : {b : ι // b ≠ eval_sum_elim_eq_algebra_map_mul k} => SiegelGeometryCoreHypotheses b.1 o)) ∧
      thi_100 (fun o => Ê o ≠ E.exists_residue_specialization r (X k) o) ≤ E.sc.τ / 8 := by
  intro infinite_place_bounds_1
  obtain ⟨c, hc⟩ := BlowupSequenceOpenCover.exists_uniform_residue_lift (L := L)
  refine ⟨c, ?_⟩
  intro E hE ι κ _ _ _ _ eval_sum_elim_eq_algebra_map_mul m q q' _ _ X SiegelGeometryCoreHypotheses hF r hS k
  obtain ⟨hU, hV⟩ := lift_change_index E eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses infinite_place_bounds_1 hF
  have hU' : siegel_uniformization_1 (fun o => (SiegelGeometryCoreHypotheses (eval_sum_elim_eq_algebra_map_mul k) o, ((fun k' => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k' o),
      fun b : {b : ι // b ≠ eval_sum_elim_eq_algebra_map_mul k} => SiegelGeometryCoreHypotheses b.1 o))) := by
    have h1 := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hU
      ((Equiv.prodCongr (Equiv.piSplitAt (eval_sum_elim_eq_algebra_map_mul k) fun _ : ι => mem_of_coordinate_extension E.w.D q') (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))))
    exact h1
  obtain ⟨W, hWU, hW⟩ := hc E hE r q' (SiegelGeometryCoreHypotheses (eval_sum_elim_eq_algebra_map_mul k))
    (fun o => ((fun k' => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k' o), fun b : {b : ι // b ≠ eval_sum_elim_eq_algebra_map_mul k} => SiegelGeometryCoreHypotheses b.1 o)) hU' hS.2.1
  let G : ((κ → mem_of_coordinate_extension E.w.D q) × ({b : ι // b ≠ eval_sum_elim_eq_algebra_map_mul k} → mem_of_coordinate_extension E.w.D q')) → mem_of_coordinate_extension E.w.D (E.P ^ r) :=
    fun v => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ r) (exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (v.1 k))
  let e : mem_of_coordinate_extension E.w.D (E.P ^ r) × ((κ → mem_of_coordinate_extension E.w.D q) × ({b : ι // b ≠ eval_sum_elim_eq_algebra_map_mul k} → mem_of_coordinate_extension E.w.D q')) ≃
      mem_of_coordinate_extension E.w.D (E.P ^ r) × ((κ → mem_of_coordinate_extension E.w.D q) × ({b : ι // b ≠ eval_sum_elim_eq_algebra_map_mul k} → mem_of_coordinate_extension E.w.D q')) :=
    { toFun := fun p => (p.1 + G p.2, p.2)
      invFun := fun p => (p.1 - G p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  refine ⟨fun o => W o + E.exists_residue_specialization r (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k) o, ?_, ?_⟩
  · exact Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hWU e
  · have hk := (hV k).2.2 r
    have h0 := Ari_102.PrimeLocalAnalysis.ResidueSums.frame_weight_nonneg fun o => W o ≠ E.exists_residue_specialization r (SiegelGeometryCoreHypotheses (eval_sum_elim_eq_algebra_map_mul k)) o
    have hle := Ari_102.PrimeLocalAnalysis.ResidueSums.measure_le_add_of_cover (A := fun o => W o + E.exists_residue_specialization r (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k) o ≠ E.exists_residue_specialization r (X k) o)
      (B := fun o => W o ≠ E.exists_residue_specialization r (SiegelGeometryCoreHypotheses (eval_sum_elim_eq_algebra_map_mul k)) o)
      (C := fun o => E.exists_residue_specialization r (X k) o ≠ E.exists_residue_specialization r (SiegelGeometryCoreHypotheses (eval_sum_elim_eq_algebra_map_mul k)) o + E.exists_residue_specialization r (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k) o)
      (fun o hB hC hA => by
        push_neg at hB hC
        exact hA (by rw [hB, hC]))
    linarith

end ExtendedRiemannHypothesis_1.NumberFieldGaloisActions

end
