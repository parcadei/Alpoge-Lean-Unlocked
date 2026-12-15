module

public import P.PairedCoordinateValue_M45825
public import P.ExistsUniformAffineRelationBound_M42479
public import P.DifferentialCoverTransform_M59972

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.NumberFieldGaloisActions

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem lift_change_index (E : BlowupSequenceOpenCover L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (eval_sum_elim_eq_algebra_map_mul : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q)
    (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q') (infinite_place_bounds_1 : ℕ) (hF : E.galois_coordinate_compatibility_1 infinite_place_bounds_1 eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses) :
    siegel_uniformization_1 (fun o => ((fun b => SiegelGeometryCoreHypotheses b o), fun k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o)) ∧
    ∀ k : κ, observable_relation (X k) (exi_114 (SiegelGeometryCoreHypotheses (eval_sum_elim_eq_algebra_map_mul k)) (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k)) ∧
      thi_100 (fun o => E.w.conjugate_integer_family 1 (X k) o ≠ E.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses (eval_sum_elim_eq_algebra_map_mul k)) o + E.w.conjugate_integer_family 1 (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k) o) ≤
        E.sc.τ / 32 ∧
      ∀ r : ℕ, thi_100 (fun o => E.exists_residue_specialization r (X k) o ≠ E.exists_residue_specialization r (SiegelGeometryCoreHypotheses (eval_sum_elim_eq_algebra_map_mul k)) o + E.exists_residue_specialization r (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k) o) ≤
        E.sc.τ / 32 := by
  obtain ⟨-, -, hU, -, -, -, -, -, -, hdi_100, -, -⟩ := hF
  have hA : ∀ k o, E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o =
      X k o + basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) q (-exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (SiegelGeometryCoreHypotheses (eval_sum_elim_eq_algebra_map_mul k) o)) := fun _ _ => rfl
  refine ⟨?_, fun k => ?_⟩
  ·
    let s : (ι → mem_of_coordinate_extension E.w.D q') → κ → mem_of_coordinate_extension E.w.D q :=
      fun filtration_height_data k => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) q (-exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (filtration_height_data (eval_sum_elim_eq_algebra_map_mul k)))
    let e : (κ → mem_of_coordinate_extension E.w.D q) × (ι → mem_of_coordinate_extension E.w.D q') ≃ (ι → mem_of_coordinate_extension E.w.D q') × (κ → mem_of_coordinate_extension E.w.D q) :=
      { toFun := fun p => (p.2, p.1 + s p.2)
        invFun := fun p => (p.2 - s p.1, p.1)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact FiniteMeasureModels.siegel_uniformization_comp_equiv hU e
  · have h_loc_7251 : siegel_uniformization_1 (exi_114 (X k) (SiegelGeometryCoreHypotheses (eval_sum_elim_eq_algebra_map_mul k))) := by
      have h := FiniteMeasureModels.siegel_uniformization_comp_equiv hU
        ((Equiv.prodCongr (Equiv.piSplitAt k fun _ => mem_of_coordinate_extension E.w.D q)
          (Equiv.piSplitAt (eval_sum_elim_eq_algebra_map_mul k) fun _ => mem_of_coordinate_extension E.w.D q')).trans (Equiv.prodProdProdComm _ _ _ _))
      exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h
    have hB : ∀ c : mem_of_coordinate_extension E.w.D q', basis_coordinate_size (E.w.is_transcendence_basis_sum_elim 1) ((fun c => -exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) c) c) ≤ q' := by
      intro c
      have h := residual_coordinate_size_lt (E.w.is_transcendence_basis_sum_elim 1) c
      have he : basis_coordinate_size (E.w.is_transcendence_basis_sum_elim 1) (-exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) c) = basis_coordinate_size (E.w.is_transcendence_basis_sum_elim 1) (exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) c) := by
        unfold basis_coordinate_size; simp
      simp only [he]
      omega
    obtain ⟨-, hpr⟩ := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.uniformization_of_place_bounds (X k) (SiegelGeometryCoreHypotheses (eval_sum_elim_eq_algebra_map_mul k)) h_loc_7251 (fun c => -exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) c) hB
    have exi_115 : thi_100 (fun o => E.w.conjugate_integer_family 1 (X k) o ≠ E.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses (eval_sum_elim_eq_algebra_map_mul k)) o + E.w.conjugate_integer_family 1 (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k) o) =
        thi_100 (fun o => E.w.conjugate_integer_family 1 (E.w.galois_translate 1 (X k) ((fun c => -exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) c) ∘ SiegelGeometryCoreHypotheses (eval_sum_elim_eq_algebra_map_mul k))) o ≠
          E.w.conjugate_integer_family 1 (X k) o + (fun c => -exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) c) (SiegelGeometryCoreHypotheses (eval_sum_elim_eq_algebra_map_mul k) o)) := by
      refine FiniteMeasureModels.frame_matrix_congr fun o => ?_
      change _ ≠ _ ↔ E.w.conjugate_integer_family 1 (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k) o ≠ _
      constructor <;> intro h h' <;> apply h <;> linear_combination -h'
    have tan_101 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have noe_100 : (Fintype.card E.w.D : ℝ) * q' / q ≤ E.sc.τ / 32 := by
      rw [div_le_iff₀ tan_101]; linarith
    have h_loc_4353 := exi_115 ▸ hpr.trans noe_100
    refine ⟨?_, h_loc_4353, fun r => ?_⟩
    · intro ω ω' h
      have h1 : SiegelGeometryCoreHypotheses (eval_sum_elim_eq_algebra_map_mul k) ω = SiegelGeometryCoreHypotheses (eval_sum_elim_eq_algebra_map_mul k) ω' := congrArg Prod.fst h
      have h2 : E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k ω = E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k ω' := congrArg Prod.snd h
      have key : ∀ o, X k o = E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o - basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) q (-exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (SiegelGeometryCoreHypotheses (eval_sum_elim_eq_algebra_map_mul k) o)) :=
        fun o => by rw [hA, add_sub_cancel_right]
      rw [key ω, key ω', h2, h1]
    · refine le_trans (Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono ?_) h_loc_4353
      intro o h h'
      apply h
      show basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ r) (E.w.conjugate_integer_family 1 (X k) o) =
        basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ r) (E.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses (eval_sum_elim_eq_algebra_map_mul k)) o) +
          basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ r) (E.w.conjugate_integer_family 1 (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k) o)
      rw [h', basis_coordinates_mod_add]

end ExtendedRiemannHypothesis_1.NumberFieldGaloisActions

end
