module
public import P.CombineCoordinateFamilies_M58192
public import P.ExistsUniformWittBound_M26608

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldMeasure_15

theorem transfer : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (c : ι → galois_weight_type L) (s : galois_weight_type L) (G : Matrix ι ι ℤ)
      (q q' h_loc_24982 : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (h_loc_24982 i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (W : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q' i)) (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (h_loc_24982 i))
      (H : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.EncodingSizeBounds m s (q i)) → (∀ i, E.EncodingSizeBounds m s (h_loc_24982 i)) → (∀ i, E.EncodingSizeBounds m (c i) (q' i)) →
      (∀ i, E.EncodingSizeBounds m (c i) E.top) → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s → (∀ i, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.RelativeDifferentialPointData m r (q i)) → (∀ i, E.RelativeDifferentialPointData m r (q' i)) → (∀ i, E.RelativeDifferentialPointData m r (h_loc_24982 i)) → (∀ i, E.P ^ r ∣ h_loc_24982 i) →
      E.coordinate_extension_condition X → E.coordinate_extension_condition W → siegel_uniformization_1 (fun ω => ((fun i => D i ω), (fun i => H i ω))) →
      (∀ i, thi_100 (fun ω => E.exists_residue_specialization r (W i) ω ≠ E.matrix_prime_power_coordinates G r X i ω) ≤ E.sc.τ / 16) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) h_loc_24982 D)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c (fun _ => E.top) (witt_matrix_coordinates E G r D H))) ≤
        matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h_loc_6413⟩ := exists_uniform_affine_relation_bounds (L := L) κ (k + κ + 2)
  obtain ⟨c₂, h_arg_1374⟩ := ResidueRepresentatives.exists_uniform_witt_bound_2 (L := L) κ
  obtain ⟨c₃, hN⟩ := ResidueRepresentatives.exists_coordinate_family_bound (L := L) κ
  obtain ⟨c₄, h_loc_19450⟩ := ResidueRepresentatives.exists_uniform_coordinate_comparison (L := L)
  refine ⟨k', max c₁ (max c₂ (max c₃ c₄)), ?_⟩
  intro E hE ι _ _ m r c s G q q' h_loc_24982 _ _ _ X W D H hcard hr h_arg_5322 dif_105 hFs h_arg_4717 hFc h_arg_8625 hRs h_le_7125 h_loc_16225 h_arg_13565 h_arg_2883
    height_ratio_le hX hW h_loc_20087 hres
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (le_max_left _ _)
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_loc_13482 : E.AffineRelationSystem c₃ := hE.mono (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have h_ne_zero_608 : E.AffineRelationSystem c₄ := hE.mono (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have h_loc_14692 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h3 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact_mod_cast (le_trans hr h3).trans (Nat.le_ceil _)
  obtain ⟨IsHypersurfacePresentation, HeightAxioms, h_arg_7952, h_loc_19329⟩ := h_arg_1374 E h_loc_11752 r q h_loc_24982 X D H hcard hr (fun i => (h_loc_16225 i).2.1) height_ratio_le hX h_loc_20087
  rw [h_loc_19450 E h_ne_zero_608 m r G s c h_loc_24982 D IsHypersurfacePresentation H HeightAxioms h_arg_4717 h_arg_8625 dif_105 h_loc_14692 height_ratio_le h_loc_20087 h_arg_7952]
  have h_loc_23773 : E.coordinate_extension_condition IsHypersurfacePresentation := Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.exists_level_three_translate h_arg_7952
  have h_loc_11438 : E.coordinate_extension_condition (witt_matrix_coordinates E G r IsHypersurfacePresentation HeightAxioms) := ResidueRepresentatives.slice_coordinate_family_bound E G r IsHypersurfacePresentation HeightAxioms h_loc_14692 height_ratio_le dif_105 h_arg_7952
  have h_le_1469 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have h1 : dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) h_loc_24982 IsHypersurfacePresentation)) ≤
      (E.Z ^ (k + κ + 2))⁻¹ := by
    refine h_loc_6413 E h_loc_9427 m r (fun _ => s) q h_loc_24982 X IsHypersurfacePresentation hcard hFs h_arg_4717 (fun _ => hRs) h_loc_16225 h_arg_2883 hX h_loc_23773 ?_
    intro i
    have hp := h_loc_19329 i
    have hτ : 0 ≤ E.sc.τ := by
      by_contra h_gt_3
      have hneg := lt_of_not_ge h_gt_3
      have : E.sc.τ / (32 * E.Z ^ κ) < 0 := div_neg_of_neg_of_pos hneg (by positivity)
      linarith [Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.frame_weight_nonneg (fun ω => E.exists_residue_specialization r (IsHypersurfacePresentation i) ω ≠ E.exists_residue_specialization r (X i) ω)]
    calc thi_100 (fun o => E.exists_residue_specialization r (X i) o ≠ E.exists_residue_specialization r (IsHypersurfacePresentation i) o)
        = thi_100 (fun ω => E.exists_residue_specialization r (IsHypersurfacePresentation i) ω ≠ E.exists_residue_specialization r (X i) ω) := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.frame_matrix_congr (fun ω => ne_comm)
      _ ≤ E.sc.τ / (32 * E.Z ^ κ) := hp
      _ ≤ E.sc.τ / 8 := div_le_div_of_nonneg_left hτ (by norm_num) (by nlinarith)
  have h2 : dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c (fun _ => E.top) (witt_matrix_coordinates E G r IsHypersurfacePresentation HeightAxioms))) ≤
      (E.Z ^ (k + κ + 2))⁻¹ := by
    refine h_loc_6413 E h_loc_9427 m r c q' (fun _ => E.top) W (witt_matrix_coordinates E G r IsHypersurfacePresentation HeightAxioms) hcard hFc h_arg_8625 h_le_7125 h_arg_13565
      (fun i => ResidueRepresentatives.relative_differential_point_data_of_bounds E (h_arg_2883 i)) hW h_loc_11438 ?_
    intro i
    rw [ResidueRepresentatives.matrix_slice_estimate E G r IsHypersurfacePresentation HeightAxioms h_loc_14692 height_ratio_le i]
    exact ResidueRepresentatives.mixed_modulus_matrix_estimate E κ G r X W IsHypersurfacePresentation hcard hres h_loc_19329 i
  have hn1 : isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q X)) ≤ E.Z ^ (κ + 1) := hN E h_loc_13482 m (fun _ => s) q X hcard hFs hX
  have hn2 : isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element c (fun _ => E.top) (witt_matrix_coordinates E G r IsHypersurfacePresentation HeightAxioms))) ≤ E.Z ^ (κ + 1) :=
    hN E h_loc_13482 m c (fun _ => E.top) (witt_matrix_coordinates E G r IsHypersurfacePresentation HeightAxioms) hcard h_arg_8625 h_loc_11438
  have h_cont_63 := ResidueRepresentatives.product_pairing_distance_bound (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) h_loc_24982 IsHypersurfacePresentation))
    (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c (fun _ => E.top) (witt_matrix_coordinates E G r IsHypersurfacePresentation HeightAxioms)))
    (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W))
  rw [dist_comm] at h1
  rw [dist_comm] at h2
  have exists_normalized_moment_derivative := dist_nonneg (x := E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) h_loc_24982 IsHypersurfacePresentation)) (y := E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q X))
  have has_deriv_at_linear_mul_difference := dist_nonneg (x := E.S.dist_le_of_rare_residue_error (E.residue_family_element c (fun _ => E.top) (witt_matrix_coordinates E G r IsHypersurfacePresentation HeightAxioms)))
    (y := E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W))
  have h_le_1157 : 0 ≤ isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q X)) := dist_nonneg
  have h_le_3137 : 0 ≤ isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element c (fun _ => E.top) (witt_matrix_coordinates E G r IsHypersurfacePresentation HeightAxioms))) := dist_nonneg
  have hlo_102 : (E.Z ^ (k + κ + 2))⁻¹ * E.Z ^ (κ + 1) * 2 ≤ (E.Z ^ k)⁻¹ := by
    have ten_101 : E.Z ^ (k + κ + 2) = E.Z ^ k * E.Z ^ (κ + 1) * E.Z := by ring
    rw [ten_101]
    have matrix_comparison_of_local_data : 0 < E.Z ^ k := pow_pos h_diff _
    have h_loc_8506 : 0 < E.Z ^ (κ + 1) := pow_pos h_diff _
    field_simp
    nlinarith
  have e1 := mul_le_mul h1 hn2 h_le_3137 (by positivity)
  have e2 := mul_le_mul hn1 h2 has_deriv_at_linear_mul_difference (by positivity)
  nlinarith [h_cont_63, e1, e2, hlo_102]

end NumberFieldMeasure_15

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
