module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.ExistsUniformEncodingBounds_M49480
public import P.LocalSizeAddLe_M12783
public import P.ExistsUniformEncodingBounds_M40757
public import P.BilinearFormLowerBound_M42036
public import P.JointUniformizationModulusBound_M61650
public import P.LocalHeightSumBound_M25212
public import P.ResidueDistanceBilinearForm_M36043
public import P.FinsetSumCharacterCongr_M50030

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticOrbit
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem scale_error_le_inv_pow (E : BlowupSequenceOpenCover L) (K : ℕ) (hE : E.AffineRelationSystem (K + 2)) : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ K)⁻¹ := by
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have h_mem_894 : 0 < E.sc.T := lt_of_lt_of_le one_pos hT
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have hcR : K + 2 ≤ E.nat_matrix_to_real := hE.1
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ map_zeta_ratio (by omega)) hE.2.1
  have hsplit : E.sc.T ^ E.nat_matrix_to_real = E.sc.T ^ (E.nat_matrix_to_real - 2) * E.sc.T ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have h1 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 :=
    mul_le_mul_of_nonneg_right he (by positivity)
  rw [hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at h1
  refine h1.trans ((inv_anti₀ (by positivity) (pow_le_pow_right₀ hT (by omega : K ≤ E.nat_matrix_to_real - 2))).trans ?_)
  exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos map_zeta_ratio) _) (pow_le_pow_left₀ (by linarith) hZT K)


set_option maxHeartbeats 400000 in
theorem exists_uniform_galois_weight_bound : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r : ℕ) (a s : galois_weight_type L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → galois_weight_type.power_series_evaluation_condition E.g m a → galois_weight_type.power_series_evaluation_condition E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ τ j μ, a τ j μ ≤ s τ j μ) → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s → E.RelativeDifferentialPointData m r E.top →
      ∀ (D D' A : characteristic_locus → mem_of_coordinate_extension E.w.D E.top) (W : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count E.υ)),
        siegel_uniformization_1 D → siegel_uniformization_1 (exi_114 W D') → siegel_uniformization_1 A → thi_100 (fun ω => E.exists_residue_specialization r D ω ≠ E.exists_residue_specialization r D' ω) ≤ E.sc.τ / 8 →
        thi_100 (fun ω => E.w.conjugate_integer_family 1 A ω ≠ E.w.conjugate_integer_family 1 W ω + 1 * E.w.conjugate_integer_family 1 D' ω) ≤ E.sc.τ / 8 →
        galois_weight_pairing_2 m a a - (E.Z ^ k)⁻¹ ≤ matrix_family_bilinear_form (E.commute_or_bounded_common_multiple a (E.slice_count E.υ) W ⊞₂ E.commute_or_bounded_common_multiple s E.top D) (E.commute_or_bounded_common_multiple a E.top A) := by
  intro k
  obtain ⟨cF, hF⟩ := exists_uniform_encoding_bounds (L := L)
  obtain ⟨c1, h1⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.card_residue_family_bound (L := L) 1 (k + 3)
  obtain ⟨cN, hN⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_1.sq_common_multiple_le_pairing_add (L := L)
  obtain ⟨cG, hG⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_1.galois_self_pairing_le_cube (L := L)
  refine ⟨k + 3, cF + c1 + cN + cG + k + 5, ?_⟩
  intro E hE m r a s hm1 h_loc_17113 hmn h_arg_1445 h_arg_14823 hr hle h_mem_1440 h_le_8100 D D' A W hD h_loc_7224 hA hres h_loc_20222
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) int_109
  have h_mem_666 : 0 < E.Z := by linarith
  have h_ne_zero_1079 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have h_loc_7573 : 2 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have h_loc_6344 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 3))⁻¹ := scale_error_le_inv_pow E (k + 3) (hE.mono (by omega))
  obtain ⟨h_loc_10277, h_le_1732⟩ := hF E (hE.mono (by omega)) m r a hm1 h_loc_17113 hmn h_arg_1445 hr h_le_8100
  obtain ⟨h_loc_23778, h_loc_15195⟩ := hF E (hE.mono (by omega)) m r s hm1 h_loc_17113 hmn h_arg_14823 hr h_le_8100
  have htA : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a := ⟨hm1, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_arg_1445⟩
  have htS : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m s := ⟨hm1, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_arg_14823⟩
  have h_loc_4788 : SmallRangeSequence E.w E.sc m E.top := h_loc_10277.2.2.2.2
  have h_loc_7615 : SmallRangeSequence E.w E.sc m (E.slice_count E.υ) := h_le_1732.2.2.2.2
  have hD' : siegel_uniformization_1 D' := h_loc_7224.snd
  set ε : ℝ := (E.Z ^ (k + 3))⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have congruent_one_pow : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ map_zeta_ratio)
  have h_le_8451 : (E.Z ^ k)⁻¹ = ε * E.Z ^ 3 := by
    rw [hε, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  have s1 : dist (E.commute_or_bounded_common_multiple s E.top D) (E.commute_or_bounded_common_multiple s E.top D') ≤ ε := h_mem_1440 E.top E.top D D' h_le_8100 h_le_8100 hD hD' hres
  let finite_type_of_open_fiber_point : Bool → ℕ := fun b => cond b E.top (E.slice_count E.υ)
  have hq : ∀ b, NeZero (finite_type_of_open_fiber_point b) := fun b => by
    cases b
    · exact E.slice_count_ne_zero _
    · exact E.top_ne_zero_1
  let prepend_coordinate_pair : ∀ b, characteristic_locus → mem_of_coordinate_extension E.w.D (finite_type_of_open_fiber_point b) := fun b => Bool.rec (motive := fun b => characteristic_locus → mem_of_coordinate_extension E.w.D (finite_type_of_open_fiber_point b)) W D' b
  let prepend_two_weights : Bool → galois_weight_type L := fun b => cond b s a
  have h_loc_15316 : ∀ b, E.EncodingSizeBounds m (prepend_two_weights b) (finite_type_of_open_fiber_point b) := fun b => by
    cases b
    · exact h_le_1732
    · exact h_loc_23778
  have blo_104 : E.coordinate_extension_condition prepend_coordinate_pair := by
    let e : (mem_of_coordinate_extension E.w.D (E.slice_count E.υ) × mem_of_coordinate_extension E.w.D E.top) ≃ (∀ b, mem_of_coordinate_extension E.w.D (finite_type_of_open_fiber_point b)) :=
      { toFun := fun p b => Bool.rec (motive := fun b => mem_of_coordinate_extension E.w.D (finite_type_of_open_fiber_point b)) p.1 p.2 b
        invFun := fun f => (f false, f true)
        left_inv := fun p => rfl
        right_inv := fun f => funext fun b => by cases b <;> rfl }
    have := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_7224 e
    unfold BlowupSequenceOpenCover.coordinate_extension_condition
    convert this using 1
    funext o b
    cases b <;> rfl
  have hcard : (Fintype.card Bool : ℝ) ≤ E.Z ^ 1 := by simp; linarith
  have s2 := h1 E (hE.mono (by omega)) m prepend_two_weights finite_type_of_open_fiber_point prepend_coordinate_pair hcard h_loc_15316 blo_104
  have h_loc_9053 : ∀ {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (u : Bool → X),
      prime_power_fiber_scaling_finset_sum Finset.univ u = u false ⊞₂ u true := by
    intro X _ _ _ u
    rw [Fintype.univ_bool, Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures.sum_pair_eq_binary_sum (by decide) u, Ari_102.MetricCone.binary_sum_comm]
  rw [BlowupSequenceOpenCover.residue_family_element, h_loc_9053, h_loc_9053] at s2
  change dist (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 a (E.slice_count E.υ) W ⊞₂ E.ℛ.pow_100 s E.top D'))
    (E.commute_or_bounded_common_multiple a (E.slice_count E.υ) W ⊞₂ E.commute_or_bounded_common_multiple s E.top D') ≤ ε at s2
  have mul_vec_eq_zero_of_det_ne_zero := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.joint_uniformization_modulus_bound E.ℛ h_ne_zero_1079 htA htS hle h_loc_7615 h_loc_4788 h_loc_4788 h_loc_7224 hA 1 (Or.inl rfl) h_loc_20222
  have h_le_3643 := (ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.residue_distance_le E.S _ _).trans mul_vec_eq_zero_of_det_ne_zero
  set u := E.ℛ.pow_100 a E.top A with hu
  set v := E.ℛ.pow_100 s E.top D' with wed_100
  set x := E.ℛ.pow_100 a (E.slice_count E.υ) W with hx
  set vanish_of_mul_vec_eq_zero := E.commute_or_bounded_common_multiple a (E.slice_count E.υ) W ⊞₂ E.commute_or_bounded_common_multiple s E.top D with hV0
  set Y := E.S.dist_le_of_rare_residue_error (u ⊞₂ v) with hY
  set U := E.commute_or_bounded_common_multiple a E.top A with hU
  have d1 : dist vanish_of_mul_vec_eq_zero (E.commute_or_bounded_common_multiple a (E.slice_count E.υ) W ⊞₂ E.commute_or_bounded_common_multiple s E.top D') ≤ ε := by
    have := Ari_102.MetricCone.dist_translate_scaled_sum (E.commute_or_bounded_common_multiple a (E.slice_count E.υ) W) (E.commute_or_bounded_common_multiple s E.top D) (E.commute_or_bounded_common_multiple a (E.slice_count E.υ) W)
      (E.commute_or_bounded_common_multiple s E.top D')
    rw [dist_self, zero_add] at this
    exact this.trans s1
  have d2 : dist (E.commute_or_bounded_common_multiple a (E.slice_count E.υ) W ⊞₂ E.commute_or_bounded_common_multiple s E.top D') (E.S.dist_le_of_rare_residue_error (x ⊞₂ v)) ≤ ε := by
    rw [dist_comm]; exact s2
  have d3 : dist (E.S.dist_le_of_rare_residue_error (x ⊞₂ v)) Y ≤ ε := by
    rw [dist_comm]; exact h_le_3643.trans h_loc_6344
  have double_variable_polynomial : dist vanish_of_mul_vec_eq_zero Y ≤ 3 * ε := by
    have t1 := dist_triangle vanish_of_mul_vec_eq_zero (E.commute_or_bounded_common_multiple a (E.slice_count E.υ) W ⊞₂ E.commute_or_bounded_common_multiple s E.top D') (E.S.dist_le_of_rare_residue_error (x ⊞₂ v))
    have t2 := dist_triangle vanish_of_mul_vec_eq_zero (E.S.dist_le_of_rare_residue_error (x ⊞₂ v)) Y
    linarith
  have g1 : isi_100 u ^ 2 + matrix_family_bilinear_form u v ≤ matrix_family_bilinear_form Y U := residue_error_pairing_add E.S u v
  have g2 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.siegel_coordinate_bound E.ℛ h_ne_zero_1079 h_loc_7573 htA htA h_loc_4788 hA
  rw [Ari_102.MetricCone.pairing_self_eq_norm_sq] at g2
  have lift_compatibility_of_intertwining := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.galois_pair_comparison E.ℛ h_ne_zero_1079 htA htS h_loc_4788 h_loc_4788 hA hD'
  have directional_valuation : galois_weight_pairing_2 m a a - 3 * ε ≤ matrix_family_bilinear_form Y U := by
    have := (abs_le.mp g2).1
    linarith
  have hTi : (E.sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) E.sc.hundred_le_thirtieth_power)
  have h_loc_478 : E.Z ^ 3 + 1 ≤ (E.Z ^ 2) ^ 2 := by nlinarith
  have number_field_pair_height : isi_100 U ≤ E.Z ^ 2 := by
    have n1 := hN E (hE.mono (by omega)) m E.top a A h_loc_10277 hA
    have power_growth_estimate_of_le_pow := hG E (hE.mono (by omega)) m a h_arg_1445 h_loc_17113
    have h0 : 0 ≤ isi_100 U := dist_nonneg
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).mp (by linarith)
  have integral_field_realization_norm_of_coords : isi_100 (E.commute_or_bounded_common_multiple s E.top D') ≤ E.Z ^ 2 := by
    have n1 := hN E (hE.mono (by omega)) m E.top s D' h_loc_23778 hD'
    have power_growth_estimate_of_le_pow := hG E (hE.mono (by omega)) m s h_arg_14823 h_loc_17113
    have h0 : 0 ≤ isi_100 (E.commute_or_bounded_common_multiple s E.top D') := dist_nonneg
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).mp (by linarith)
  have value_group_bound_le : isi_100 u ≤ E.Z ^ 2 := by rw [← ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S u]; exact number_field_pair_height
  have h_le_1382 : isi_100 v ≤ E.Z ^ 2 := by rw [← ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S v]; exact integral_field_realization_norm_of_coords
  have log_growth_bound_1 : isi_100 Y ≤ 2 * E.Z ^ 2 := by
    rw [hY, ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S]
    have := Ari_102.MetricCone.dist_translate_scaled_sum u v 0 0
    rw [Ari_102.MetricCone.zero_box_add_1] at this
    unfold isi_100 at value_group_bound_le h_le_1382 ⊢
    linarith
  have h_le_3129 : isi_100 vanish_of_mul_vec_eq_zero ≤ isi_100 Y + dist vanish_of_mul_vec_eq_zero Y := by
    unfold isi_100
    have := dist_triangle vanish_of_mul_vec_eq_zero Y 0
    linarith
  have Lp := local_height_sum_bound vanish_of_mul_vec_eq_zero Y U
  have h_mem_1729 : isi_100 vanish_of_mul_vec_eq_zero + isi_100 Y + isi_100 U ≤ 5 * E.Z ^ 2 + 3 * ε := by linarith
  have lie_103 : 0 ≤ isi_100 vanish_of_mul_vec_eq_zero + isi_100 Y + isi_100 U :=
    add_nonneg (add_nonneg dist_nonneg dist_nonneg) dist_nonneg
  have height_bound_prod : dist vanish_of_mul_vec_eq_zero Y * (isi_100 vanish_of_mul_vec_eq_zero + isi_100 Y + isi_100 U) ≤ 3 * ε * (5 * E.Z ^ 2 + 3 * ε) :=
    mul_le_mul double_variable_polynomial h_mem_1729 lie_103 (by positivity)
  have hL := (abs_le.mp Lp).1
  have hz : 3 + 15 * E.Z ^ 2 + 9 ≤ E.Z ^ 3 := by nlinarith
  have h_loc_102 : 3 + 15 * E.Z ^ 2 + 9 * ε ≤ E.Z ^ 3 := by linarith
  have key : 3 * ε + 3 * ε * (5 * E.Z ^ 2 + 3 * ε) ≤ ε * E.Z ^ 3 :=
    calc 3 * ε + 3 * ε * (5 * E.Z ^ 2 + 3 * ε) = ε * (3 + 15 * E.Z ^ 2 + 9 * ε) := by ring
      _ ≤ ε * E.Z ^ 3 := mul_le_mul_of_nonneg_left h_loc_102 hε0
  rw [h_le_8451]
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticOrbit

end
