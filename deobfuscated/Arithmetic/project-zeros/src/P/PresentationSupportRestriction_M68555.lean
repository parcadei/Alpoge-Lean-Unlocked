module

public import P.ExistsResidueSpecialization_M80458
public import P.ExistsUniformAffineRelationBound_M42479
public import P.IndependentPairApproximation_M55734
public import P.WeightedMatrixConditionResidue_M40657
public import P.ConePairingEq_M89077
public import P.ObservableRelationPrimePowerZeroOne_M72875
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.ResidueMapPreservesInvariants_M93060
public import P.PreservedUnderNonnegShift_M98724
public import P.ResidueWeightEqSucc_M71103
public import P.AlgebraicIndependentOfAdjoinEqTop_M59505
public import P.ExistsMaximalIdealOfValuation_M49636

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ModularMeasure_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def lift {D : Type} {Ω M : ℕ} (X : characteristic_locus → mem_of_coordinate_extension D Ω) (V : characteristic_locus → mem_of_coordinate_extension D M) : characteristic_locus → mem_of_coordinate_extension D (Ω * M) :=
  fun o j => (((X o j).val + Ω * (V o j).val : ℕ) : ZMod (Ω * M))

theorem siegel_uniformization_lift {D : Type} [Fintype D] [DecidableEq D] {Ω M : ℕ} [NeZero Ω] [NeZero M] (X : characteristic_locus → mem_of_coordinate_extension D Ω)
    (V : characteristic_locus → mem_of_coordinate_extension D M) (h : siegel_uniformization_1 (exi_114 X V)) : siegel_uniformization_1 (lift X V) :=
  (EquivariantArithmeticFamily.exists_uniform_affine_relation_bound_1 X V h).1

theorem conjugate_integer_family_lift (E : BlowupSequenceOpenCover L) {Ω M : ℕ} [NeZero Ω] [NeZero M] (X : characteristic_locus → mem_of_coordinate_extension E.w.D Ω)
    (V : characteristic_locus → mem_of_coordinate_extension E.w.D M) (o : characteristic_locus) :
    E.w.conjugate_integer_family 1 (lift X V) o = 1 * E.w.conjugate_integer_family 1 X o + (Ω : 𝓞 L) * exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (V o) := by
  simp only [Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, com_125.Field.exists_uniform_adjoint_residual_bound, lift, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hx : (X o j).val < Ω := ZMod.val_lt _
  have wed_100 : (V o j).val < M := ZMod.val_lt _
  have hlt : (X o j).val + Ω * (V o j).val < Ω * M := by
    calc (X o j).val + Ω * (V o j).val < Ω + Ω * (V o j).val := by omega
      _ = Ω * ((V o j).val + 1) := by ring
      _ ≤ Ω * M := Nat.mul_le_mul_left _ wed_100
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem entropy_uniform_eq_card_mul_log {D : Type} [Fintype D] [DecidableEq D] {M : ℕ} [NeZero M] (V : characteristic_locus → mem_of_coordinate_extension D M) (hV : siegel_uniformization_1 V) :
    H V = Fintype.card D * Real.log M := by
  rw [siegel_uniformization_1.H hV, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]

theorem card_mul_log_top_le_pow_seven (E : BlowupSequenceOpenCover L) : (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) ≤ E.Z ^ 7 := by
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_loc_11658 : 5 ≤ E.P := E.five_le_of_matrix_bound
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast (by omega : 1 ≤ E.P)
  have h_loc_13041 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h_loc_13041
  have h_loc_24871 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
    rw [BlowupSequenceOpenCover.top, Nat.cast_pow, Real.log_pow]
  have a1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ map_zeta_ratio (by norm_num)
  have a2 : 2 * E.Z ^ 6 ≤ E.Z ^ 7 := by
    rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 6, E.number_field_measure_eq]
  rw [htop]
  calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
      = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hceil (hd.trans h_loc_24871) (by positivity) (by positivity)
    _ = E.Z ^ 6 + E.Z := by ring
    _ ≤ E.Z ^ 7 := by linarith

theorem presentation_support_restriction : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m : ℕ) (a : galois_weight_type L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → galois_weight_type.power_series_evaluation_condition E.g m a →
      ∀ (Ω M N : ℕ) [NeZero Ω] [NeZero M] [NeZero N], SmallRangeSequence E.w E.sc m Ω → SmallRangeSequence E.w E.sc m (Ω * M) →
        SmallRangeSequence E.w E.sc m N → Ω * M ≤ E.top → ∀ (X : characteristic_locus → mem_of_coordinate_extension E.w.D Ω) (V : characteristic_locus → mem_of_coordinate_extension E.w.D M)
        {Θ : Type} [Fintype Θ] (W : characteristic_locus → Θ) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D N), siegel_uniformization_1 (exi_114 V (exi_114 X W)) →
        observable_relation Y (exi_114 X W) → siegel_uniformization_1 Y →
        dist (E.commute_or_bounded_common_multiple a (Ω * M) (lift X V)) (E.commute_or_bounded_common_multiple a N Y) ≤ (E.Z ^ k')⁻¹ →
          dist (E.commute_or_bounded_common_multiple a Ω X) (E.commute_or_bounded_common_multiple a N Y) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨2 * k + 10, 2 * k + 12, ?_⟩
  intro E hE m a hm h_loc_17113 hmn ha Ω M N _ _ _ h_mem_2487 h_le_7908 hN hle X V Θ _ W Y h_arg_13529 hY h_mem_1021 hd
  haveI : E.w.toMaskedCoefficientBounds.W.IsDense := E.w.toMaskedCoefficientBounds.is_dense_of_hypotheses
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have hV : siegel_uniformization_1 V := h_arg_13529.exists_level_three_translate
  have h_le_2645 : siegel_uniformization_1 (exi_114 X W) := h_arg_13529.snd
  have hX : siegel_uniformization_1 X := h_le_2645.exists_level_three_translate
  have h_loc_11174 : PrimeLocalAnalysis.Indep V X := Indep.mono h_arg_13529.alg_100 (ModularMeasure_3.random_variable_relation_refl V) (ModularMeasure_3.observable_relation_prime_power_zero_one X W)
  have h_loc_2253 : siegel_uniformization_1 (exi_114 X V) := ModularMeasure_3.uniformization_of_pair_transform hX hV h_loc_11174.symm
  have hL : siegel_uniformization_1 (lift X V) := siegel_uniformization_lift X V h_loc_2253
  have global_bound_of_local_estimates : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a := ⟨hm, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, ha⟩
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have analytic_polynomial_condition_94 : H V = Fintype.card E.w.D * Real.log M := entropy_uniform_eq_card_mul_log V hV
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have h_le_2254 : Real.log (M : ℝ) ≤ Real.log ((Ω * M : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_left M (NeZero.pos Ω))
  have h_loc_10472 : Real.log ((Ω * M : ℕ) : ℝ) ≤ Real.log (E.top : ℝ) :=
    Real.log_le_log (by exact_mod_cast Nat.mul_pos (NeZero.pos Ω) (NeZero.pos M)) (by exact_mod_cast hle)
  have hHT : H V ≤ E.sc.T ^ 2 := by
    rw [analytic_polynomial_condition_94]
    calc (Fintype.card E.w.D : ℝ) * Real.log (M : ℝ)
        ≤ (Fintype.card E.w.D : ℝ) * Real.log ((Ω * M : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h_le_2254 has_matrix_derivative_at_ratio
      _ ≤ E.sc.T := h_le_7908.2
      _ ≤ E.sc.T ^ 2 := le_self_pow₀ pol_110 (by norm_num)
  have h_mem_1333 : H V ≤ E.Z ^ 7 := by
    rw [analytic_polynomial_condition_94]
    exact (mul_le_mul_of_nonneg_left (h_le_2254.trans h_loc_10472) has_matrix_derivative_at_ratio).trans (card_mul_log_top_le_pow_seven E)
  have hshift := E.ℛ.independent_pair_approximation hc1 global_bound_of_local_estimates h_mem_2487 h_le_7908 h_loc_2253 hL hHT 1 (Or.inl rfl)
    (fun v => (Ω : 𝓞 L) * com_125.Field.exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) v) (by
      rw [ModularMeasure_3.measure_eq_zero_of_forall_not_1 (fun o h => h (conjugate_integer_family_lift E X V o))]
      exact div_nonneg E.sc.tau_pos.le (by norm_num))
  set ε : ℝ := (E.Z ^ (2 * k + 10))⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have h_loc_6344 : E.sc.e * E.sc.T ^ 2 ≤ ε := by
    have he1 : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
    have hcR : 2 * k + 12 ≤ E.nat_matrix_to_real := hE.1
    have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ map_zeta_ratio (by omega)).trans hE.2.1
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ ≤ (E.sc.T ^ (2 * k + 10 + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega))) (by positivity)
      _ = (E.sc.T ^ (2 * k + 10))⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ ε := inv_anti₀ (pow_pos h_diff _) (pow_le_pow_left₀ h_diff.le hZT _)
  have hd₁ : dist (E.ℛ.pow_100 a (Ω * M) (lift X V) ⊞₂ witt_lift_matrix_condition E.w.W V) (E.ℛ.pow_100 a Ω X ⊞₂ witt_lift_matrix_condition E.w.W V) ≤ ε :=
    hshift.trans h_loc_6344
  obtain ⟨matrix_reindex_condition, hIs, residue_pair_value_1⟩ := siegel_uniformization_1.periodic_relation_of_coefficients hV h_arg_13529.alg_100
  have htop : matrix_reindex_condition.top E.w.W = witt_lift_matrix_condition E.w.W V := FilteredNilpotentGenerators.Is.top (W := E.w.W) hIs
  have h_loc_8599 : Mri_100.compatible_ring_filtrations (witt_lift_matrix_condition E.w.W V) (matrix_reindex_condition.exi_106 E.w.W) := htop ▸ FilteredNilpotentGenerators.adj_100 (W := E.w.W) matrix_reindex_condition
  have h_loc_10527 : matrix_reindex_condition.uniform_polynomial_criterion E.w.W (E.ℛ.pow_100 a Ω X) :=
    bou_100.exists_common_exceptional_integer (bou_100.mono (E.ℛ.fix X global_bound_of_local_estimates h_mem_2487 hX) (ModularMeasure_3.observable_relation_prime_power_zero_one X W)) residue_pair_value_1
  have h_loc_2404 : matrix_reindex_condition.uniform_polynomial_criterion E.w.W (E.ℛ.pow_100 a N Y) := bou_100.exists_common_exceptional_integer (bou_100.mono (E.ℛ.fix Y global_bound_of_local_estimates hN h_mem_1021) hY) residue_pair_value_1
  have hkx : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition E.w.W V) (matrix_reindex_condition.exi_106 E.w.W) (E.ℛ.pow_100 a Ω X) := htop ▸ FilteredNilpotentGenerators.local_affine_relation h_loc_10527
  have h_loc_646 : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition E.w.W V) (matrix_reindex_condition.exi_106 E.w.W) (E.ℛ.pow_100 a N Y) := htop ▸ FilteredNilpotentGenerators.local_affine_relation h_loc_2404
  have hxf : matrix_family_bilinear_form (witt_lift_matrix_condition E.w.W V) (E.ℛ.pow_100 a Ω X) = 0 := by
    rw [← htop]; exact bilinear_form_eq_zero_of_polar_1 (FilteredNilpotentGenerators.preserved_under_nonneg_shift matrix_reindex_condition).1 (FilteredNilpotentGenerators.power_series_evaluation_conditions matrix_reindex_condition).1 h_loc_10527
  have hyf : matrix_family_bilinear_form (witt_lift_matrix_condition E.w.W V) (E.ℛ.pow_100 a N Y) = 0 := by
    rw [← htop]; exact bilinear_form_eq_zero_of_polar_1 (FilteredNilpotentGenerators.preserved_under_nonneg_shift matrix_reindex_condition).1 (FilteredNilpotentGenerators.power_series_evaluation_conditions matrix_reindex_condition).1 h_loc_2404
  have h_loc_8280 : Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds (witt_lift_matrix_condition E.w.W V) := com_125.Field.Quantitative_1.valuation_condition_of_local_1 (h := E.w.toMaskedCoefficientBounds) hV.1
  have h_loc_655 : Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds (matrix_reindex_condition.exi_106 E.w.W) := com_125.Field.Quantitative_1.filtered_generators_condition (h := E.w.toMaskedCoefficientBounds) matrix_reindex_condition
  obtain ⟨h_arg_13634, -, h_arg_9381⟩ := E.S.weighted_matrix_condition_residue_1 h_loc_8280 h_loc_655 h_loc_8599 hkx
  obtain ⟨h_arg_11449, h_arg_6984, -⟩ := E.S.weighted_matrix_condition_residue_1 h_loc_8280 h_loc_655 h_loc_8599 h_loc_646
  have h_loc_339 := E.S.masked_pair_compatibility h_loc_8280 h_loc_655 h_loc_8599
  have hfm : (witt_lift_matrix_condition E.w.W V).mul_volume_ball_le_lintegral_of_circle_average = 0 := com_125.Field.Quantitative_1.satisfies_masked_bounds.projection_eq_zero_of_galois h_loc_8280
  have hgm := E.S.res.residue_map_preserves_invariants (witt_lift_matrix_condition E.w.W V)
  have exists_bounded_lattice_generators_1 : isi_100 (witt_lift_matrix_condition E.w.W V) ≤ E.Z ^ 4 := by
    have h2 : isi_100 (witt_lift_matrix_condition E.w.W V) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
      rw [local_value_sq_eq hV.1]
      calc H V ≤ E.Z ^ 7 := h_mem_1333
        _ ≤ E.Z ^ 8 := pow_le_pow_right₀ map_zeta_ratio (by norm_num)
        _ = (E.Z ^ 4) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (by positivity) two_ne_zero).mp h2
  set δ := dist (E.commute_or_bounded_common_multiple a (Ω * M) (lift X V)) (E.commute_or_bounded_common_multiple a N Y) with hδ
  have prime_bound_le : 0 ≤ δ := dist_nonneg
  have h_loc_20135 : matrix_family_bilinear_form (E.commute_or_bounded_common_multiple a (Ω * M) (lift X V)) (E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W V)) ≤ isi_100 (witt_lift_matrix_condition E.w.W V) * δ := by
    have h := pairing_sub_profile_bound (E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W V)) (E.commute_or_bounded_common_multiple a (Ω * M) (lift X V)) (E.commute_or_bounded_common_multiple a N Y)
    rw [hgm.2] at h
    have hy0 : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W V)) (E.commute_or_bounded_common_multiple a N Y) = 0 := by rw [matrix_family_pairing_comm, h_arg_6984, matrix_family_pairing_comm, hyf]
    rw [matrix_family_pairing_comm, ← sub_zero (matrix_family_bilinear_form _ _), ← hy0]
    exact (le_abs_self _).trans h
  have h_loc_24610 : -(isi_100 (witt_lift_matrix_condition E.w.W V) * ε) ≤ matrix_family_bilinear_form (E.ℛ.pow_100 a (Ω * M) (lift X V)) (witt_lift_matrix_condition E.w.W V) := by
    have hb := h_loc_8599.pairing_add_of_complementary hkx h_loc_8599.weighted_matrix_condition_self
    rw [hxf, zero_add, pairing_self_eq_norm_sq] at hb
    have h1 := pairing_sub_profile_bound (witt_lift_matrix_condition E.w.W V) (E.ℛ.pow_100 a (Ω * M) (lift X V) ⊞₂ witt_lift_matrix_condition E.w.W V)
      (E.ℛ.pow_100 a Ω X ⊞₂ witt_lift_matrix_condition E.w.W V)
    have h2 := pairing_sub_profile_bound (witt_lift_matrix_condition E.w.W V) (E.ℛ.pow_100 a (Ω * M) (lift X V))
      (E.ℛ.pow_100 a (Ω * M) (lift X V) ⊞₂ witt_lift_matrix_condition E.w.W V)
    rw [dist_add_right_1] at h2
    have form_nonneg_of_mem : 0 ≤ isi_100 (witt_lift_matrix_condition E.w.W V) := matrix_norm_nonneg _
    have h_loc_21736 := (abs_le.mp (h1.trans (mul_le_mul_of_nonneg_left hd₁ form_nonneg_of_mem))).1
    have h2' := (abs_le.mp h2).1
    rw [matrix_family_pairing_comm]
    nlinarith
  have h_loc_12853 := EquivariantResidueModel.lifted_pairing_bound E.S.res (E.ℛ.pow_100 a (Ω * M) (lift X V)) (witt_lift_matrix_condition E.w.W V)
  simp only [Mri_100.exists_maximal_ideal_of_valuation, hgm.1, hfm, neg_zero, Mri_100.scalar_action_zero, Mri_100.pairing_translate_left, mul_zero, add_zero] at h_loc_12853
  set ρ : ℝ := (E.Z ^ (k + 3))⁻¹ with hρ
  have h_lt_505 : 0 ≤ ρ := by positivity
  have h_lt_774 : ε ≤ ρ := inv_anti₀ (pow_pos h_diff _) (pow_le_pow_right₀ map_zeta_ratio (by omega))
  have ten_101 : E.Z ^ 4 * ε = ρ ^ 2 := by
    rw [hε, hρ]; field_simp; ring
  have hs : dist (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 a (Ω * M) (lift X V) ⊞₂ witt_lift_matrix_condition E.w.W V))
      (E.commute_or_bounded_common_multiple a (Ω * M) (lift X V) ⊞₂ E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W V)) ≤ 2 * ρ := by
    have det_eq_weight_two_minor : dist (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 a (Ω * M) (lift X V) ⊞₂ witt_lift_matrix_condition E.w.W V))
        (E.commute_or_bounded_common_multiple a (Ω * M) (lift X V) ⊞₂ E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W V)) ^ 2 ≤ (2 * ρ) ^ 2 := by
      have h_loc_11568 : δ ≤ ε := hd.trans (le_of_eq rfl)
      have form_nonneg_of_mem : 0 ≤ isi_100 (witt_lift_matrix_condition E.w.W V) := matrix_norm_nonneg _
      calc _ ≤ 2 * (isi_100 (witt_lift_matrix_condition E.w.W V) * δ + isi_100 (witt_lift_matrix_condition E.w.W V) * ε) := by
            have := h_loc_12853; unfold BlowupSequenceOpenCover.commute_or_bounded_common_multiple at h_loc_20135; linarith
        _ ≤ 2 * (E.Z ^ 4 * ε + E.Z ^ 4 * ε) := by gcongr
        _ = (2 * ρ) ^ 2 := by rw [ten_101]; ring
    exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).mp det_eq_weight_two_minor
  have hA : dist (E.commute_or_bounded_common_multiple a Ω X ⊞₂ E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W V)) (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 a (Ω * M) (lift X V) ⊞₂ witt_lift_matrix_condition E.w.W V)) ≤ ε := by
    rw [← h_arg_9381, dist_comm]
    exact (E.S.res.dist_residue_map_le_1 _ _).trans hd₁
  have hC : dist (E.commute_or_bounded_common_multiple a (Ω * M) (lift X V) ⊞₂ E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W V)) (E.commute_or_bounded_common_multiple a N Y ⊞₂ E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W V)) ≤ δ := by
    have := dist_translate_scaled_sum (E.commute_or_bounded_common_multiple a (Ω * M) (lift X V)) (E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W V)) (E.commute_or_bounded_common_multiple a N Y) (E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W V))
    rw [dist_self, add_zero] at this
    exact this
  have hcan : dist (E.commute_or_bounded_common_multiple a Ω X) (E.commute_or_bounded_common_multiple a N Y) =
      dist (E.commute_or_bounded_common_multiple a Ω X ⊞₂ E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W V)) (E.commute_or_bounded_common_multiple a N Y ⊞₂ E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W V)) :=
    (h_loc_339.dist_translate_scaled_sum h_arg_13634 h_arg_11449).symm
  have h_le_8537 : 4 * ρ ≤ (E.Z ^ k)⁻¹ := by
    have h_loc_23581 : (4 : ℝ) ≤ E.Z ^ 3 := le_trans (by norm_num) (le_trans E.number_field_measure_eq (le_self_pow₀ map_zeta_ratio (by norm_num)))
    rw [hρ, pow_add, mul_inv]
    calc 4 * ((E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) = (E.Z ^ k)⁻¹ * (4 * (E.Z ^ 3)⁻¹) := by ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := by
          gcongr
          rw [mul_inv_le_iff₀ (by positivity)]
          linarith
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have h_loc_11568 : δ ≤ ε := hd
  rw [hcan]
  calc _ ≤ dist (E.commute_or_bounded_common_multiple a Ω X ⊞₂ E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W V)) (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 a (Ω * M) (lift X V) ⊞₂ witt_lift_matrix_condition E.w.W V)) +
        dist (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 a (Ω * M) (lift X V) ⊞₂ witt_lift_matrix_condition E.w.W V))
          (E.commute_or_bounded_common_multiple a (Ω * M) (lift X V) ⊞₂ E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W V)) +
        dist (E.commute_or_bounded_common_multiple a (Ω * M) (lift X V) ⊞₂ E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W V)) (E.commute_or_bounded_common_multiple a N Y ⊞₂ E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W V)) :=
        dist_triangle4 _ _ _ _
    _ ≤ ρ + 2 * ρ + ρ := by linarith
    _ ≤ (E.Z ^ k)⁻¹ := by linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ModularMeasure_2

end
