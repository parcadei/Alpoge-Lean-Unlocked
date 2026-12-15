module
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.ResidueSpecializationApply_M88676
public import P.SumOptionOption_M44447
public import P.GaloisCoordinateRelation_M94374
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_witt_prime_power_bounds : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : galois_weight_type L) (b : ι → galois_weight_type L)
      (X : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
      (H H' : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.EncodingSizeBounds m s₀ (E.P ^ e) → E.EncodingSizeBounds m s₀ (E.P ^ e * E.Υ ^ 2) → E.EncodingSizeBounds m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.EncodingSizeBounds m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.EncodingSizeBounds m (b z) (E.P ^ e)) →
      E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s₀ → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (b z)) →
      E.RelativeDifferentialPointData m r (E.P ^ e) → E.RelativeDifferentialPointData m r (E.P ^ e * E.Υ ^ 4) →
      siegel_uniformization_1 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives X Y) ⊞₂ E.ℛ.pow_100 s₀ _ Y ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T))
          (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives X Y) ⊞₂ E.ℛ.pow_100 s₀ _ (E.add_residue_representatives (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.add_residue_representatives X Y)) ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c, hM⟩ := exists_uniform_affine_relation_bounds (L := L) (κ + 2) k
  refine ⟨k', c, fun E hE ι _ _ m r e s₀ s₁ b X Y H H' T hι hr twisted_real_part_cosine_bound hs eq_zero_of_rat_mul_integral h_loc_6604 hf1 h_le_807 hfb hlo_118 hR1 hRb hS0 integral_polynomial_data_1 hU => ?_⟩
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have hS2 : E.RelativeDifferentialPointData m r (E.P ^ e * E.Υ ^ 2) := GaloisMeasureFamilies.relative_point_data_reduce_power hS0 integral_polynomial_data_1
  have h_loc_22772 : E.EncodingSizeBounds m s₀ (E.P ^ e * E.Υ ^ 4) := GaloisMeasureFamilies.encoding_size_bounds_transfer eq_zero_of_rat_mul_integral h_le_807
  have hres : E.exists_residue_specialization r (E.add_residue_representatives (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.add_residue_representatives X Y)) =
      E.exists_residue_specialization r Y := GaloisMeasureFamilies.witt_modulus_transition E twisted_real_part_cosine_bound (Dvd.intro _ rfl) (Dvd.intro _ rfl) X Y H'
  have hD : E.w.W.IsDense := E.w.toMaskedCoefficientBounds.is_dense_of_hypotheses
  let a : Option (Option ι) → galois_weight_type L := fun i => match i with
    | none => s₁ | some none => s₀ | some (some z) => b z
  let q := GaloisMeasureFamilies.nested_option_cases (ι := ι) (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (E.P ^ e)
  let q' := GaloisMeasureFamilies.nested_option_cases (ι := ι) (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (E.P ^ e)
  let prepend_coordinate_pair : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i) := GaloisMeasureFamilies.extended_coordinate_family (E.add_residue_representatives X Y) Y T
  let h_loc_7752 : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q' i) := GaloisMeasureFamilies.extended_coordinate_family (E.add_residue_representatives X Y)
    (E.add_residue_representatives (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.add_residue_representatives X Y)) T
  have blo_104 : E.coordinate_extension_condition prepend_coordinate_pair :=
    GaloisMeasureFamilies.galois_coordinate_relation _ _ _ (GaloisMeasureFamilies.witt_family_comparison E X Y H H' T hU)
  have hJ' : E.coordinate_extension_condition h_loc_7752 :=
    GaloisMeasureFamilies.galois_coordinate_relation _ _ _ (GaloisMeasureFamilies.witt_prime_power_reduction E r e twisted_real_part_cosine_bound X Y H H' T hU)
  have h_loc_15316 : ∀ i, E.EncodingSizeBounds m (a i) (q i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, eq_zero_of_rat_mul_integral, hfb z]
  have h_loc_4263 : ∀ i, E.EncodingSizeBounds m (a i) (q' i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, h_loc_22772, hfb z]
  have reg : ∀ {qq : Option (Option ι) → ℕ} [∀ i, NeZero (qq i)] (vector_action_mul_apply : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (qq i)),
      E.coordinate_extension_condition vector_action_mul_apply → (∀ i, E.EncodingSizeBounds m (a i) (qq i)) →
      E.residue_family_element a qq vector_action_mul_apply = E.ℛ.pow_100 (a none) (qq none) (vector_action_mul_apply none) ⊞₂ E.ℛ.pow_100 (a (some none)) (qq (some none)) (vector_action_mul_apply (some none)) ⊞₂
        prime_power_fiber_scaling_finset_sum Finset.univ fun z => E.ℛ.pow_100 (a (some (some z))) (qq (some (some z))) (vector_action_mul_apply (some (some z))) := by
    intro qq _ vector_action_mul_apply hX hF
    have hX' := joint_iff_marginals_and_independence.1 hX
    have hx : ∀ i, mem_polar_cone_1 (E.ℛ.pow_100 (a i) (qq i) (vector_action_mul_apply i)) ∧ bou_100 (vector_action_mul_apply i) (E.ℛ.pow_100 (a i) (qq i) (vector_action_mul_apply i)) := by
      intro i
      have hT : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (a i) :=
        ⟨(hF i).1, (hF i).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (hF i).2.2.2.1⟩
      exact ⟨E.ℛ.preserved_under_nonneg_shift (vector_action_mul_apply i) hT (hF i).2.2.2.2 (hX'.1 i), E.ℛ.fix (vector_action_mul_apply i) hT (hF i).2.2.2.2 (hX'.1 i)⟩
    obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar hX'.2 hx
    exact GaloisMeasureFamilies.sum_option_option h_loc_5357 _ hmem
  have e1 := reg prepend_coordinate_pair blo_104 h_loc_15316
  have e2 := reg h_loc_7752 hJ' h_loc_4263
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hcard : (Fintype.card (Option (Option ι)) : ℝ) ≤ E.Z ^ (κ + 2) := by
    simp only [Fintype.card_option]
    push_cast
    have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
    rw [pow_add]
    have h2 : (10000 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have h3 : (10000 : ℝ) * E.Z ^ κ ≤ E.Z ^ κ * E.Z ^ 2 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have hpr : ∀ i, thi_100 (fun o => E.exists_residue_specialization r (prepend_coordinate_pair i) o ≠ E.exists_residue_specialization r (h_loc_7752 i) o) ≤ E.sc.τ / 8 := by
    intro i
    have h0 : thi_100 (fun o => E.exists_residue_specialization r (prepend_coordinate_pair i) o ≠ E.exists_residue_specialization r (h_loc_7752 i) o) = 0 := by
      rcases i with _ | _ | z
      · show thi_100 (fun o => E.exists_residue_specialization r (E.add_residue_representatives X Y) o ≠ E.exists_residue_specialization r (E.add_residue_representatives X Y) o) = 0
        simp [thi_100]
      · show thi_100 (fun o => E.exists_residue_specialization r Y o ≠
          E.exists_residue_specialization r (E.add_residue_representatives (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.add_residue_representatives X Y)) o) = 0
        rw [hres]
        simp [thi_100]
      · show thi_100 (fun o => E.exists_residue_specialization r (T z) o ≠ E.exists_residue_specialization r (T z) o) = 0
        simp [thi_100]
    rw [h0]
    have := E.sc.tau_pos
    linarith
  have h_le_8100 : ∀ i, E.RelativeDifferentialPointData m r (q i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, hS0, hS0]
  have h_loc_18761 : ∀ i, E.RelativeDifferentialPointData m r (q' i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, integral_polynomial_data_1, hS0]
  have h_mem_1440 : ∀ i, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (a i) := by
    intro i; rcases i with _ | _ | z
    exacts [hR1, hlo_118, hRb z]
  have key := hM E hE m r a q q' prepend_coordinate_pair h_loc_7752 hcard h_loc_15316 h_loc_4263 h_mem_1440 h_le_8100 h_loc_18761 blo_104 hJ' hpr
  rw [e1, e2] at key
  exact key

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasures

end
