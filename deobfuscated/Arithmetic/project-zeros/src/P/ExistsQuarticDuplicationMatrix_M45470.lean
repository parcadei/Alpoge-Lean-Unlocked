module
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.NumField_Measure_M01237
public import P.UniformizationOfEncodingBounds_M69489
public import P.ExistsSiegelUniformizationExtension_M85948
public import P.ResidueSpecializationApply_M58901
public import P.UniformizationReorderQuadruple_M54941
public import P.CompletionLimitOfLieRelations_M38294
public import P.WittResidueExtension_M79580
public import P.ResidueMapPreservesInvariants_M93060

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.DirectSumLogBound
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem uniformization_weighted_bound {R : Type*} [MetricSpace R] [MetricCone R] [Had_100 R] (x y : R) :
    isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  have h := dist_translate_scaled_sum x y (0 : R) 0
  have h0 : (0 : R) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem value_direct_sum_ge_log_card {R : Type*} [MetricSpace R] [MetricCone R] [Had_100 R] (A A'' U B B' h_arg_1344 : R) (δ N : ℝ)
    (hU : dist U B ≤ δ) (hA : dist A A'' ≤ δ) (hK : matrix_family_bilinear_form A'' B ≤ matrix_family_bilinear_form A'' B' + δ) (hB' : dist h_arg_1344 B' ≤ δ)
    (n746359 : isi_100 A ≤ N) (power_bounds_of_rank_le : isi_100 B ≤ N) (h_loc_9824 : isi_100 B' ≤ N) :
    matrix_family_bilinear_form A U ≤ matrix_family_bilinear_form A h_arg_1344 + δ * (1 + 4 * N) := by
  have f1 := (abs_le.1 (MetricCone.pairing_sub_profile_bound A U B)).2
  have f2 := (abs_le.1 (MetricCone.pairing_sub_profile_bound B A A'')).2
  have map_ring_bifiltration_exp_mul_exp := (abs_le.1 (MetricCone.pairing_sub_profile_bound B' A'' A)).2
  have lie_bracket_matrix_intertwine := (abs_le.1 (MetricCone.pairing_sub_profile_bound A B' h_arg_1344)).2
  rw [MetricCone.matrix_family_pairing_comm B A, MetricCone.matrix_family_pairing_comm B A''] at f2
  rw [MetricCone.matrix_family_pairing_comm B' A'', MetricCone.matrix_family_pairing_comm B' A] at map_ring_bifiltration_exp_mul_exp
  have g1 : isi_100 A * dist U B ≤ N * δ := mul_le_mul n746359 hU dist_nonneg ((MetricCone.matrix_norm_nonneg A).trans n746359)
  have g2 : isi_100 B * dist A A'' ≤ N * δ := mul_le_mul power_bounds_of_rank_le hA dist_nonneg ((MetricCone.matrix_norm_nonneg B).trans power_bounds_of_rank_le)
  have lift_compatibility_of_intertwining : isi_100 B' * dist A'' A ≤ N * δ :=
    mul_le_mul h_loc_9824 (by rw [dist_comm]; exact hA) dist_nonneg ((MetricCone.matrix_norm_nonneg B').trans h_loc_9824)
  have level_subgroup_of_matrix_and_polynomial : isi_100 A * dist B' h_arg_1344 ≤ N * δ :=
    mul_le_mul n746359 (by rw [dist_comm]; exact hB') dist_nonneg ((MetricCone.matrix_norm_nonneg A).trans n746359)
  linarith

theorem valuation_derivation_change_le {Z : ℝ} (int_109 : 100 ≤ Z) (k κ : ℕ) :
    (Z ^ (k + κ + 3))⁻¹ * (1 + 4 * (2 * Z + Z ^ (κ + 1))) ≤ (Z ^ k)⁻¹ := by
  have h_diff : 0 < Z := by linarith
  have h1 : Z ≤ Z ^ (κ + 1) := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (κ + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : 1 ≤ Z ^ (κ + 1) := le_trans (by linarith) h1
  have hZ2 : (13 : ℝ) ≤ Z ^ 2 := by nlinarith
  have h3 : Z ^ (κ + 1) * 13 ≤ Z ^ (κ + 1) * Z ^ 2 := mul_le_mul_of_nonneg_left hZ2 (by positivity)
  have hW : 1 + 4 * (2 * Z + Z ^ (κ + 1)) ≤ Z ^ (κ + 1) * Z ^ 2 := by linarith
  have ten_101 : Z ^ (k + κ + 3) = Z ^ k * (Z ^ (κ + 1) * Z ^ 2) := by ring
  rw [ten_101]
  have hpos : 0 < Z ^ (κ + 1) * Z ^ 2 := by positivity
  have hk : 0 < Z ^ k := by positivity
  have h_lt_1150 := hpos.ne'
  have hk' := hk.ne'
  calc (Z ^ k * (Z ^ (κ + 1) * Z ^ 2))⁻¹ * (1 + 4 * (2 * Z + Z ^ (κ + 1)))
      ≤ (Z ^ k * (Z ^ (κ + 1) * Z ^ 2))⁻¹ * (Z ^ (κ + 1) * Z ^ 2) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
    _ = (Z ^ k)⁻¹ := by field_simp

theorem exists_quartic_duplication_matrix : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (a₁ a₀ s₁ s₀ : galois_weight_type L) (a b : ν → galois_weight_type L)
      (X : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
      (T : ν → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.EncodingSizeBounds m a₁ (E.P ^ e * E.Υ ^ 2) → E.EncodingSizeBounds m a₀ (E.P ^ e) → E.EncodingSizeBounds m a₀ (E.P ^ e * E.Υ ^ 4) →
      E.EncodingSizeBounds m s₀ (E.P ^ e) → E.EncodingSizeBounds m s₀ (E.P ^ e * E.Υ ^ 2) → E.EncodingSizeBounds m s₁ (E.P ^ e) →
      E.EncodingSizeBounds m s₁ (E.P ^ e * E.Υ ^ 2) → E.EncodingSizeBounds m s₁ (E.P ^ e * E.Υ ^ 4) →
      (∀ z, E.EncodingSizeBounds m (a z) (E.P ^ e)) → (∀ z, E.EncodingSizeBounds m (b z) (E.P ^ e)) →
      E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ a₁ → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ a₀ → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s₀ →
      E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (a z)) →
      (∀ z, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (b z)) →
      E.RelativeDifferentialPointData m r (E.P ^ e) → E.RelativeDifferentialPointData m r (E.P ^ e * E.Υ ^ 2) → E.RelativeDifferentialPointData m r (E.P ^ e * E.Υ ^ 4) →
      siegel_uniformization_1 (fun ω => (X ω, Y ω, fun z => T z ω)) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 a₁ _ X ⊞₂ E.ℛ.pow_100 a₀ _ Y ⊞₂ E.residue_family_element a (fun _ => E.P ^ e) T))
               (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives X Y) ⊞₂ E.ℛ.pow_100 s₀ _ Y ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T)) ≤
        matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 a₁ _ X ⊞₂ E.ℛ.pow_100 a₀ _ Y ⊞₂ E.residue_family_element a (fun _ => E.P ^ e) T))
          (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₀ _ X ⊞₂ E.ℛ.pow_100 s₁ _ Y ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, hSt⟩ := star (L := L) κ (k + κ + 3)
  obtain ⟨k₂, c₂, hR⟩ := LocalHaar.witt_residue_extension (L := L) κ (k + κ + 3)
  obtain ⟨c₃, hK⟩ := ArithmeticModulus.completion_limit_of_lie_relations (L := L) κ (k + κ + 3)
  obtain ⟨c₄, hN1⟩ := exists_uniform_different_bound_1 (L := L)
  obtain ⟨h_loc_8047, h_mem_1729⟩ := exists_uniform_index_card_bound (L := L) κ
  refine ⟨max k₁ k₂, c₁ + c₂ + c₃ + c₄ + h_loc_8047, ?_⟩
  intro E hE ν _ _ m r e a₁ a₀ s₁ s₀ a b X Y T hν hr twisted_real_part_cosine_bound hs h_arg_9851 h_arg_8105 h_arg_5935 h_arg_761 h_arg_1192 fs₁ h_arg_11836 h_arg_4663 fa fb
    h_arg_1758 h_arg_11960 rs₀ rs₁ bounded_relation_complexity_of_section_coordinate norm_leading_coeff_mul_le h_arg_12962 h_arg_3071 h_arg_11896 hU
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (by omega)
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono (by omega)
  have h_loc_13482 : E.AffineRelationSystem c₃ := hE.mono (by omega)
  have h_ne_zero_608 : E.AffineRelationSystem c₄ := hE.mono (by omega)
  have h_loc_17701 : E.AffineRelationSystem h_loc_8047 := hE.mono (by omega)
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : (0 : ℝ) ≤ E.Z := by linarith
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have hl₁ : (E.Z ^ (max k₁ k₂))⁻¹ ≤ (E.Z ^ k₁)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ map_zeta_ratio (le_max_left _ _))
  have hl₂ : (E.Z ^ (max k₁ k₂))⁻¹ ≤ (E.Z ^ k₂)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ map_zeta_ratio (le_max_right _ _))
  have m₁ : ∀ s, E.galois_weight_bound_1 m r (E.Z ^ (max k₁ k₂))⁻¹ s → E.galois_weight_bound_1 m r (E.Z ^ k₁)⁻¹ s :=
    fun s h => galois_weight_bound_1.mono le_rfl le_rfl hl₁ h
  have m₂ : ∀ s, E.galois_weight_bound_1 m r (E.Z ^ (max k₁ k₂))⁻¹ s → E.galois_weight_bound_1 m r (E.Z ^ k₂)⁻¹ s :=
    fun s h => galois_weight_bound_1.mono le_rfl le_rfl hl₂ h
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  obtain ⟨H, hH⟩ := LocalMeasures.exists_siegel_uniformization_extension (Θ := mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) _ hU
  have h_loc_13516 := AdelicMeasure_2.uniformization_reorder_quadruple hH
  have h_loc_7251 := FieldDensityBounds.witt_coordinate_extension_estimate_1 E r e X Y H T twisted_real_part_cosine_bound h_loc_13516
  have hUV : siegel_uniformization_1 (fun ω => (X ω, E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4) ω, fun z => T z ω)) := by
    have h1 := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_7251
      ({ toFun := fun p => (p.1, fun j => p.2.1 j - (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
         invFun := fun p => (p.1, fun j => p.2.1 j + (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
         left_inv := fun p => by simp
         right_inv := fun p => by simp } :
        mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 4) × (ν → mem_of_coordinate_extension E.w.D (E.P ^ e)) ≃
          mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 4) × (ν → mem_of_coordinate_extension E.w.D (E.P ^ e)))
    convert h1 using 1
    funext ω
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j
    show _ = E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X ω j - (((X ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
    simp [BlowupSequenceOpenCover.add_residue_representatives]
  have h_loc_6993 : siegel_uniformization_1 X := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun ω => (Y ω, fun z => T z ω)) hU
  have h_loc_12477 := FiniteMeasureModels.uniformization_right (E := X) (E' := fun ω => (Y ω, fun z => T z ω)) hU
  have h_loc_7414 : siegel_uniformization_1 Y := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun ω (z : ν) => T z ω) h_loc_12477
  have polynomial_of_parameters : ∀ z, siegel_uniformization_1 (T z) := (joint_iff_marginals_and_independence.1 (FiniteMeasureModels.uniformization_right (E := Y) (E' := fun ω (z : ν) => T z ω) h_loc_12477)).1
  have h_loc_9419 : siegel_uniformization_1 (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) :=
    FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun ω (z : ν) => T z ω)
      (FiniteMeasureModels.uniformization_right (E := X) (E' := fun ω => (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4) ω, fun z => T z ω)) hUV)
  have theta_coefficient_1 : siegel_uniformization_1 (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X) :=
    FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun ω (z : ν) => T z ω) (FiniteMeasureModels.uniformization_right (E := X) h_loc_7251)
  have n1 : ∀ (q : ℕ) [NeZero q] (s : galois_weight_type L) (W : characteristic_locus → mem_of_coordinate_extension E.w.D q), E.EncodingSizeBounds m s q → siegel_uniformization_1 W →
      isi_100 (E.ℛ.pow_100 s q W) ≤ E.Z := by
    intro q _ s W hf hw
    exact (pow_le_pow_iff_left₀ (MetricCone.matrix_norm_nonneg _) h_diff two_ne_zero).1 (hN1 E h_ne_zero_608 m q s W hf hw)
  have polynomial_bound_by_sixth_power : ∀ x₁ x₂ x₃ : E.w.W.M.F, isi_100 x₁ ≤ E.Z → isi_100 x₂ ≤ E.Z → isi_100 x₃ ≤ E.Z ^ (κ + 1) →
      isi_100 (E.S.dist_le_of_rare_residue_error (x₁ ⊞₂ x₂ ⊞₂ x₃)) ≤ 2 * E.Z + E.Z ^ (κ + 1) := by
    intro x₁ x₂ x₃ h₁ h₂ h₃
    have hn : isi_100 (E.S.dist_le_of_rare_residue_error (x₁ ⊞₂ x₂ ⊞₂ x₃)) = isi_100 (x₁ ⊞₂ x₂ ⊞₂ x₃) := (E.S.res.residue_map_preserves_invariants _).2
    rw [hn]
    have := uniformization_weighted_bound (x₁ ⊞₂ x₂) x₃
    have := uniformization_weighted_bound x₁ x₂
    linarith
  have h_loc_19241 := h_mem_1729 E h_loc_17701 m a (fun _ => E.P ^ e) T hν fa polynomial_of_parameters
  have h_loc_4911 := h_mem_1729 E h_loc_17701 m b (fun _ => E.P ^ e) T hν fb polynomial_of_parameters
  have hd : dist (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives X Y) ⊞₂ E.ℛ.pow_100 s₀ _ Y ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T))
      (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.pow_100 s₀ _ X ⊞₂
        E.residue_family_element b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ (k + κ + 3))⁻¹ :=
    (hSt E h_loc_9427 m r e s₀ s₁ b X Y H T hν hr twisted_real_part_cosine_bound hs h_arg_761 h_arg_1192 h_arg_11836 h_arg_4663 fb (m₁ _ rs₀) (m₁ _ rs₁)
      (fun z => m₁ _ (norm_leading_coeff_mul_le z)) h_arg_12962 h_arg_11896 h_loc_13516).1
  have hA := hR E h_loc_11752 m r e a₁ a₀ a X Y H T hν hr twisted_real_part_cosine_bound h_arg_9851 h_arg_8105 h_arg_5935 fa (m₂ _ h_arg_1758) (m₂ _ h_arg_11960)
    (fun z => m₂ _ (bounded_relation_complexity_of_section_coordinate z)) h_arg_12962 h_arg_3071 h_arg_11896 h_loc_13516
  have hB := hR E h_loc_11752 m r e s₀ s₁ b X Y H T hν hr twisted_real_part_cosine_bound h_arg_1192 fs₁ h_arg_4663 fb (m₂ _ rs₀) (m₂ _ rs₁)
    (fun z => m₂ _ (norm_leading_coeff_mul_le z)) h_arg_12962 h_arg_3071 h_arg_11896 h_loc_13516
  have h_loc_7200 := hK E h_loc_13482 m r e a₁ a₀ s₁ s₀ a b X (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) T hν hr twisted_real_part_cosine_bound h_arg_9851 h_arg_5935
    h_arg_4663 h_arg_1192 fa fb h_arg_12962 h_arg_3071 h_arg_11896 hUV
  rw [binary_sum_comm (E.ℛ.pow_100 s₁ _ (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4))) (E.ℛ.pow_100 s₀ _ X)] at h_loc_7200
  have key := value_direct_sum_ge_log_card _ _ _ _ _ _ _ (2 * E.Z + E.Z ^ (κ + 1)) hd hA h_loc_7200 hB
    (polynomial_bound_by_sixth_power _ _ _ (n1 _ _ _ h_arg_9851 h_loc_6993) (n1 _ _ _ h_arg_8105 h_loc_7414) h_loc_19241)
    (polynomial_bound_by_sixth_power _ _ _ (n1 _ _ _ h_arg_4663 theta_coefficient_1) (n1 _ _ _ h_arg_1192 h_loc_6993) h_loc_4911)
    (polynomial_bound_by_sixth_power _ _ _ (n1 _ _ _ h_arg_1192 h_loc_6993) (n1 _ _ _ h_arg_4663 h_loc_9419) h_loc_4911)
  have := valuation_derivation_change_le int_109 k κ
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.DirectSumLogBound

end
