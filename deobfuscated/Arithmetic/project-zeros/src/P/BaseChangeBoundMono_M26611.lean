module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.PairingComm_M99936
public import P.AugmentedMatrixWeightBound_M04766
public import P.ExistsCoordinateExtensionThreshold_M52229

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem base_change_bound_mono : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → galois_weight_type L) (s : galois_weight_type L) (G : Matrix ι ι ℤ)
      (q q' q'' : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (W : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q' i)) (W' : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q'' i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.EncodingSizeBounds m (a i) (q i)) → (∀ i, E.EncodingSizeBounds m s (q i)) → (∀ i, E.EncodingSizeBounds m (c i) (q' i)) →
      (∀ i, E.EncodingSizeBounds m (c i) (q'' i)) → (∀ i τ j μ, a i τ j μ ≤ s τ j μ) →
      (∀ i, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (a i)) → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s → (∀ i, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.RelativeDifferentialPointData m r (q i)) → (∀ i, E.RelativeDifferentialPointData m r (q' i)) → (∀ i, E.RelativeDifferentialPointData m r (q'' i)) →
      E.coordinate_extension_condition X → E.coordinate_extension_condition W → E.coordinate_extension_condition W' →
      (∀ i, thi_100 (fun ω => E.exists_residue_specialization r (W i) ω ≠ E.matrix_prime_power_coordinates G r X i ω) ≤ E.sc.τ / 16) →
      (∀ i, thi_100 (fun ω => E.exists_residue_specialization r (W' i) ω ≠ E.matrix_prime_power_coordinates G r X i ω) ≤ E.sc.τ / 16) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) ≤
        matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q'' W')) + (E.Z ^ k)⁻¹ :=
  NumberFieldMeasure.exists_mixed_matrix_threshold

theorem exists_affine_relation_constants : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r : ℕ) (s : galois_weight_type L) (G : Matrix (Option μ) (Option μ) ℤ)
      (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i))
      (W : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q' i)), G = 1 ∨ G = augmented_integer_matrix_1 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.EncodingSizeBounds m s (q i)) → (∀ i, E.EncodingSizeBounds m s (q' i)) → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.RelativeDifferentialPointData m r (q i)) → (∀ i, E.RelativeDifferentialPointData m r (q' i)) → E.coordinate_extension_condition X → E.coordinate_extension_condition W →
      (∀ i, thi_100 (fun ω => E.exists_residue_specialization r (W i) ω ≠ E.matrix_prime_power_coordinates G r X i ω) ≤ E.sc.τ / 16) →
      dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q' W)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q X)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := exists_uniform_affine_relation_bounds (L := L) κ k
  obtain ⟨k₂, c₂, h₂⟩ := NumberFieldMeasure.augmented_matrix_weight_bound (L := L) κ k
  refine ⟨max k₁ k₂, max c₁ c₂, fun E hE μ _ _ m r s G q q' _ _ X W hG hcard hr hfX h_mem_1994 h_mem_1440 h_le_2865 h_ne_zero_245 h_loc_15354 h_le_3896
    hres => ?_⟩
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith [E.number_field_measure_eq]
  have h_le_6116 : ∀ k₀ ≤ max k₁ k₂, E.galois_weight_bound_1 m r (E.Z ^ k₀)⁻¹ s := fun k₀ hk =>
    galois_weight_bound_1.mono le_rfl le_rfl (inv_anti₀ (by positivity) (pow_le_pow_right₀ map_zeta_ratio hk)) h_mem_1440
  rcases hG with rfl | rfl
  · refine h₁ E (hE.mono (le_max_left _ _)) m r (fun _ => s) q' q W X hcard (fun i => h_mem_1994 i) (fun i => hfX i)
      (fun _ => h_le_6116 k₁ (le_max_left _ _)) h_ne_zero_245 h_le_2865 h_le_3896 h_loc_15354 fun i => ?_
    have h1 : E.matrix_prime_power_coordinates 1 r X i = E.exists_residue_specialization r (X i) := by
      funext ω
      simp [matrix_prime_power_coordinates, Matrix.one_apply]
    have hτ := E.sc.tau_pos
    have hi := hres i
    rw [h1] at hi
    linarith
  · exact h₂ E (hE.mono (le_max_right _ _)) m r s _ q q' X W rfl hcard hr hfX h_mem_1994 (h_le_6116 k₂ (le_max_right _ _))
      h_le_2865 h_ne_zero_245 h_loc_15354 h_le_3896 hres

theorem uniform_coordinate_family_card_bound : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → galois_weight_type L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.EncodingSizeBounds m (b i) (q i)) → (∀ i, E.EncodingSizeBounds m (c i) (q i)) → (∀ i, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.RelativeDifferentialPointData m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) → E.coordinate_extension_condition X →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q X)) ≤ ∑ i, galois_weight_bound_2 m (c i) + (E.Z ^ k)⁻¹ :=
  NumberFieldMeasure.exists_coordinate_extension_threshold

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
