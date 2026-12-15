module

public import P.ExistsResidueSpecialization_M80458
public import P.UniformizationOfEncodingBounds_M69489
public import P.ConePairingEq_M89077
public import P.PairingActionInvariant_M21962
public import P.BilinearFormLowerBound_M42036
public import P.MapToResidueFieldSmul_M56492
public import P.NormalizeEqSelfOfZero_M27767
public import P.NormKroneckerEqMul_M07387
public import P.MatrixFamilyPairingComm_M10674
public import P.MatrixFamilyPairingComm_M50574

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_10
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem reduction_pairing_error (E : BlowupSequenceOpenCover L) {y z : E.w.W.M.F} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hz : z.mul_volume_ball_le_lintegral_of_circle_average = 0) (t : ℝ≥0) :
    com_125.local_derivation_defect E.S.exists_alg_closed_valuation_extension ((2 * t) • y) ((2 * t) • z) ≤
      (2 * (t : ℝ)) ^ 2 * (matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error y) (E.S.dist_le_of_rare_residue_error z) - matrix_family_bilinear_form y z) + 2 * (2 * (t : ℝ)) * isi_100 y := by
  have hb := ExtendedRiemannHypothesis_1.EquivariantResidueModel.projection_norm_double E.S ((2 * t) • y) z (2 * t)
  have h_loc_10644 : (E.S.dist_le_of_rare_residue_error ((2 * t) • y)).exists_maximal_ideal_of_valuation = (2 * t) • E.S.dist_le_of_rare_residue_error y := by
    show (E.S.res.map_105 ((2 * t) • y)).exists_maximal_ideal_of_valuation = (2 * t) • E.S.res.map_105 y
    rw [com_125.Field.GradedCoefficientSystem.map_to_residue_field_smul_2, Mri_100.filtration_value_smul, ← com_125.Field.GradedCoefficientSystem.map_residue_centered, com_125.normalize_eq_self_of_zero hy]
  have bounded_integral_weighted_coeff : (E.S.dist_le_of_rare_residue_error z).exists_maximal_ideal_of_valuation = E.S.dist_le_of_rare_residue_error z := by
    show (E.S.res.map_105 z).exists_maximal_ideal_of_valuation = E.S.res.map_105 z
    rw [← com_125.Field.GradedCoefficientSystem.map_residue_centered, com_125.normalize_eq_self_of_zero hz]
  have hyc : isi_100 ((2 * t) • y).exists_maximal_ideal_of_valuation = ((2 * t : ℝ≥0) : ℝ) * isi_100 y := by
    rw [Mri_100.filtration_value_smul, com_125.normalize_eq_self_of_zero hy, gauss_valuation_smul]
  rw [h_loc_10644, bounded_integral_weighted_coeff, bilinear_form_smul_left, hyc] at hb
  have e : com_125.local_derivation_defect E.S.exists_alg_closed_valuation_extension ((2 * t) • y) ((2 * t) • z) =
      E.S.b ((2 * t) • y) (E.S.exists_fixed_tripotent_of_idempotent ((2 * t) • z)) - ((2 * t : ℝ≥0) : ℝ) * ((2 * t : ℝ≥0) : ℝ) * matrix_family_bilinear_form y z := by
    unfold com_125.local_derivation_defect
    rw [bilinear_form_smul_invariant]
    try rfl
  rw [e]
  push_cast at hb ⊢
  nlinarith [hb]

theorem sq_div_scale_le_hundredth {Z P Q d : ℝ} (int_109 : 100 ≤ Z) (hP1 : 1 ≤ P) (h_ne_zero_368 : 0 < Q) (has_matrix_derivative_at_ratio : 0 ≤ d)
    (hd : d ≤ Q * P * Z * Z ^ 2) : d ^ 2 / (2 * (Q * P * (P * Z ^ 7))) ≤ Q / 100 := by
  have h_diff : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have exc_101 : 0 < Q * P * (P * Z ^ 7) := mul_pos (mul_pos h_ne_zero_368 hP0) (mul_pos hP0 (pow_pos h_diff 7))
  rw [div_le_iff₀ (by linarith)]
  have has_deriv_at_linear_mul_difference : d ^ 2 ≤ (Q * P * Z * Z ^ 2) ^ 2 := pow_le_pow_left₀ has_matrix_derivative_at_ratio hd 2
  have hh : 0 ≤ Q ^ 2 * P ^ 2 * Z ^ 6 * (Z / 50 - 1) := mul_nonneg (by positivity) (by linarith)
  linarith [has_deriv_at_linear_mul_difference, hh]

theorem quadratic_error_bound_2 {Z P Q ε ny nz Δ : ℝ} (int_109 : 100 ≤ Z) (hP1 : 1 ≤ P) (h_ne_zero_368 : 0 < Q)
    (hε : ε ≤ 2 / (P ^ 4 * Z ^ 24)) (hny : ny ≤ Z) (hnz : nz ≤ Z)
    (hΔ : Δ ≤ (2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * ny +
      ((2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * nz)) :
    Δ ≤ 16 * (Q ^ 2 / Z ^ 10) + 8 * (Q * P ^ 2 * Z ^ 8) := by
  have h_diff : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hZ' : Z ≠ 0 := h_diff.ne'
  have hP' : P ≠ 0 := hP0.ne'
  have exc_101 : 0 < Q * P * (P * Z ^ 7) := mul_pos (mul_pos h_ne_zero_368 hP0) (mul_pos hP0 (pow_pos h_diff 7))
  have h1 : (2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε ≤ (2 * (Q * P * (P * Z ^ 7))) ^ 2 * (2 / (P ^ 4 * Z ^ 24)) :=
    mul_le_mul_of_nonneg_left hε (by positivity)
  have h2 : 2 * (2 * (Q * P * (P * Z ^ 7))) * ny ≤ 2 * (2 * (Q * P * (P * Z ^ 7))) * Z :=
    mul_le_mul_of_nonneg_left hny (by linarith)
  have h3 : 2 * (2 * (Q * P * (P * Z ^ 7))) * nz ≤ 2 * (2 * (Q * P * (P * Z ^ 7))) * Z :=
    mul_le_mul_of_nonneg_left hnz (by linarith)
  have e1 : (2 * (Q * P * (P * Z ^ 7))) ^ 2 * (2 / (P ^ 4 * Z ^ 24)) = 8 * (Q ^ 2 / Z ^ 10) := by
    field_simp; ring
  have e2 : 2 * (2 * (Q * P * (P * Z ^ 7))) * Z = 4 * (Q * P ^ 2 * Z ^ 8) := by ring
  rw [e1] at h1
  rw [e2] at h2 h3
  linarith [h1, h2, h3, hΔ]

theorem delta_div_scale_le_fiftieth {Z P Q Δ : ℝ} (int_109 : 100 ≤ Z) (hP1 : 1 ≤ P) (hQ : P ^ 3 * Z ^ 30 ≤ Q)
    (hΔ : Δ ≤ 16 * (Q ^ 2 / Z ^ 10) + 8 * (Q * P ^ 2 * Z ^ 8)) : Δ / (4 * (Q * P * (P * Z ^ 7))) ≤ Q / 50 := by
  have h_diff : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have h_ne_zero_368 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_diff 30)) hQ
  have exc_101 : 0 < Q * P * (P * Z ^ 7) := mul_pos (mul_pos h_ne_zero_368 hP0) (mul_pos hP0 (pow_pos h_diff 7))
  have h_le_4131 : 1600 ≤ Z ^ 10 := by
    have := pow_le_pow_left₀ (by norm_num) int_109 10; norm_num at this; linarith
  have h_le_8778 : 200 ≤ Z ^ 29 := by
    have := pow_le_pow_left₀ (by norm_num) int_109 29; norm_num at this; linarith
  have h_loc_4302 : 1 ≤ P ^ 3 := one_le_pow₀ hP1
  have h_loc_3635 : 1 ≤ P ^ 2 * Z ^ 7 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) (one_le_pow₀ (by linarith))
  have h_loc_17510 : 200 * Z ≤ Q := by
    have ha : 1 * Z ^ 30 ≤ P ^ 3 * Z ^ 30 := mul_le_mul_of_nonneg_right h_loc_4302 (pow_nonneg h_diff.le 30)
    have hb : Z * 200 ≤ Z * Z ^ 29 := mul_le_mul_of_nonneg_left h_le_8778 h_diff.le
    have e : Z * Z ^ 29 = Z ^ 30 := by ring
    linarith
  rw [div_le_iff₀ (by linarith)]
  have h_lt_382 : 16 * (Q ^ 2 / Z ^ 10) ≤ Q ^ 2 / 100 := by
    have := div_le_div_of_nonneg_left (sq_nonneg Q) (by norm_num : (0 : ℝ) < 1600) h_le_4131
    linarith
  have hA : Q ^ 2 / 100 ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
    have h := mul_le_mul_of_nonneg_left h_loc_3635 (sq_nonneg Q)
    have := sq_nonneg Q
    have e : Q ^ 2 * (P ^ 2 * Z ^ 7) = Q ^ 2 * P ^ 2 * Z ^ 7 := by ring
    linarith
  have hB : 8 * (Q * P ^ 2 * Z ^ 8) ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
    have h0 : 0 ≤ Q * P ^ 2 * Z ^ 7 := by positivity
    have h := mul_nonneg h0 (sub_nonneg.2 h_loc_17510)
    have e : Q * P ^ 2 * Z ^ 7 * (Q - 200 * Z) = Q ^ 2 * P ^ 2 * Z ^ 7 - 200 * (Q * P ^ 2 * Z ^ 8) := by ring
    linarith
  have spe_100 : Q / 50 * (4 * (Q * P * (P * Z ^ 7))) = 4 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by ring
  rw [spe_100]
  linarith

theorem bezout_mul_sqrt_delta_le {Z P Q Δ exists_bezout_on_zero_locus : ℝ} (int_109 : 100 ≤ Z) (hP1 : 1 ≤ P) (hQ : P ^ 3 * Z ^ 30 ≤ Q)
    (hΔ : Δ ≤ 16 * (Q ^ 2 / Z ^ 10) + 8 * (Q * P ^ 2 * Z ^ 8)) (hns : exists_bezout_on_zero_locus ≤ 2 * Z) :
    exists_bezout_on_zero_locus * √(Δ / 2) ≤ Q / 25 := by
  have h_diff : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hZ' : Z ≠ 0 := h_diff.ne'
  have h_ne_zero_368 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_diff 30)) hQ
  have h_le_5337 : 40000 ≤ Z ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) int_109 8; norm_num at this; linarith
  have h_le_8012 : 20000 ≤ Z ^ 20 := by
    have := pow_le_pow_left₀ (by norm_num) int_109 20; norm_num at this; linarith
  have h_loc_4302 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
  have h_le_3344 : 20000 * P ^ 2 * Z ^ 10 ≤ Q := by
    have ha : P ^ 2 * Z ^ 30 ≤ P ^ 3 * Z ^ 30 := mul_le_mul_of_nonneg_right h_loc_4302 (pow_nonneg h_diff.le 30)
    have hb : P ^ 2 * Z ^ 10 * 20000 ≤ P ^ 2 * Z ^ 10 * Z ^ 20 :=
      mul_le_mul_of_nonneg_left h_le_8012 (by positivity)
    have e : P ^ 2 * Z ^ 10 * Z ^ 20 = P ^ 2 * Z ^ 30 := by ring
    linarith
  have hsq : √(Δ / 2) ≤ Q / (50 * Z) := by
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg h_ne_zero_368.le (by linarith), ?_⟩
    have h_loc_9582 : 8 * (Q ^ 2 / Z ^ 10) ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      have hz : 40000 * Z ^ 2 ≤ Z ^ 10 := by
        have := mul_le_mul_of_nonneg_left h_le_5337 (sq_nonneg Z)
        have e : Z ^ 2 * Z ^ 8 = Z ^ 10 := by ring
        linarith
      have := div_le_div_of_nonneg_left (sq_nonneg Q) (by positivity : (0 : ℝ) < 40000 * Z ^ 2) hz
      have e : 8 * (Q ^ 2 / (40000 * Z ^ 2)) = Q ^ 2 / (5000 * Z ^ 2) := by ring
      linarith
    have h4 : 4 * (Q * P ^ 2 * Z ^ 8) ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hh : 0 ≤ Q * (Q - 20000 * P ^ 2 * Z ^ 10) := mul_nonneg h_ne_zero_368.le (by linarith)
      have e : Q * (Q - 20000 * P ^ 2 * Z ^ 10) = Q ^ 2 - 20000 * (Q * P ^ 2 * Z ^ 10) := by ring
      have e' : 4 * (Q * P ^ 2 * Z ^ 8) * (5000 * Z ^ 2) = 20000 * (Q * P ^ 2 * Z ^ 10) := by ring
      linarith
    have finite_prime_condition_of_max_valuation_diff : (Q / (50 * Z)) ^ 2 = 2 * (Q ^ 2 / (5000 * Z ^ 2)) := by field_simp; ring
    rw [finite_prime_condition_of_max_valuation_diff]
    linarith
  calc exists_bezout_on_zero_locus * √(Δ / 2) ≤ 2 * Z * (Q / (50 * Z)) :=
        mul_le_mul hns hsq (Real.sqrt_nonneg _) (by linarith)
    _ = Q / 25 := by field_simp; ring

theorem bilinear_vanishes_of_weight_pairing_zero : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m q : ℕ) [NeZero q] (a b : galois_weight_type L) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (n : E.S.X), E.EncodingSizeBounds m a q → E.EncodingSizeBounds m b q →
      siegel_uniformization_1 X → galois_weight_pairing_2 m a b = 0 → matrix_family_bilinear_form (E.commute_or_bounded_common_multiple a q X) (E.commute_or_bounded_common_multiple b q X) ≤ (E.Z ^ k')⁻¹ → E.S.compact_chart_density_gluing n = 0 →
      dist n ProjectiveKobayashiChain.o ≤ E.A * E.Z ^ 2 →
      E.S.b (E.ℛ.pow_100 a q X) n + E.S.b (E.ℛ.pow_100 b q X) n - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.pow_100 a q X ⊞₂ E.ℛ.pow_100 b q X) n := by
  intro k
  obtain ⟨c₀, hc₀⟩ := exists_uniform_different_bound_1 (L := L)
  refine ⟨4 * k + 24, max c₀ (4 * k + 30), fun E hE m q _ a b X n ha hb hX h_loc_3952 h_loc_10644 hvol hdist => ?_⟩
  have h_loc_16118 : E.AffineRelationSystem c₀ := hE.mono (le_max_left _ _)
  have hcR : 4 * k + 30 ≤ E.nat_matrix_to_real := (le_max_right _ _).trans hE.1
  have int_109 := E.number_field_measure_eq
  have h_diff : 0 < E.Z := by linarith
  have map_zeta_ratio : 1 ≤ E.Z := by linarith
  have hZT : E.Z ^ (4 * k + 30) ≤ E.sc.T :=
    (pow_le_pow_right₀ map_zeta_ratio (le_max_right c₀ (4 * k + 30))).trans hE.2.1
  have pol_110 : 1 ≤ E.sc.T := (one_le_pow₀ map_zeta_ratio).trans hZT
  have adj_101 : 0 < E.sc.T := by linarith
  have h_loc_22088 : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := E.log_terms_le_fractional_powers.1.2.2.2.1
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
  have hβ : E.Z ^ (4 * k + 30) ≤ E.g.β := hZT.trans ((le_self_pow₀ pol_110 (by omega)).trans h_loc_22088)
  have h_ne_zero_1056 : 0 < E.g.β := lt_of_lt_of_le (pow_pos h_diff _) hβ
  have hmem : ∀ {a' : galois_weight_type L}, E.EncodingSizeBounds m a' q → (E.ℛ.pow_100 a' q X, E.ℛ.pow_100 a' q X) ∈ finite_ball_pairs E.ℛ E.g :=
    fun hF => ⟨m, q, inferInstance, _, _, X, hF.1, hF.2.1, hF.2.2.2.1, hF.2.2.2.1, hF.2.2.2.2, hX, rfl⟩
  have h_loc_22616 : (E.ℛ.pow_100 a q X).mul_volume_ball_le_lintegral_of_circle_average = 0 := (E.indep.size _ _ (hmem ha)).1.1
  have h_le_1494 : (E.ℛ.pow_100 b q X).mul_volume_ball_le_lintegral_of_circle_average = 0 := (E.indep.size _ _ (hmem hb)).1.1
  have sq_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun hx hy h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at this
  have h_loc_6445 : ∀ {a' : galois_weight_type L}, E.EncodingSizeBounds m a' q → isi_100 (E.ℛ.pow_100 a' q X) ≤ E.Z := fun hF =>
    sq_le (matrix_norm_nonneg _) h_diff.le (hc₀ E h_loc_16118 m q _ X hF hX)
  have global_bound_of_local_estimates : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a := ⟨ha.1, ha.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, ha.2.2.2.1⟩
  have denominator_mul_height_le_prod : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m b := ⟨hb.1, hb.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, hb.2.2.2.1⟩
  have hip := EquivariantArithmeticFamily.siegel_coordinate_bound E.ℛ (by omega) (by omega) global_bound_of_local_estimates denominator_mul_height_le_prod ha.2.2.2.2 hX
  rw [h_loc_3952, sub_zero] at hip
  have h_loc_6344 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (4 * k + 24))⁻¹ := by
    have hT' : E.sc.T ≠ 0 := adj_101.ne'
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (pow_nonneg adj_101.le 2)
      _ ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos adj_101 3) (pow_le_pow_right₀ pol_110 (by omega)))
            (pow_nonneg adj_101.le 2)
      _ = E.sc.T⁻¹ := by field_simp; try ring
      _ ≤ (E.Z ^ (4 * k + 30))⁻¹ := inv_anti₀ (pow_pos h_diff _) hZT
      _ ≤ (E.Z ^ (4 * k + 24))⁻¹ := inv_anti₀ (pow_pos h_diff _) (pow_le_pow_right₀ map_zeta_ratio (by omega))
  have h_loc_456 : (E.Z ^ (4 * k + 24))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ map_zeta_ratio)
  have h_le_2460 : |matrix_family_bilinear_form (E.ℛ.pow_100 a q X) (E.ℛ.pow_100 b q X)| ≤ (E.Z ^ (4 * k + 24))⁻¹ := hip.trans h_loc_6344
  have hny := h_loc_6445 ha
  have hnz := h_loc_6445 hb
  have hns : isi_100 (E.ℛ.pow_100 a q X ⊞₂ E.ℛ.pow_100 b q X) ≤ 2 * E.Z := by
    have h1 := norm_add_sq_1 (E.ℛ.pow_100 a q X) (E.ℛ.pow_100 b q X)
    have h0 := matrix_norm_nonneg (E.ℛ.pow_100 a q X ⊞₂ E.ℛ.pow_100 b q X)
    have h2 := pow_le_pow_left₀ (matrix_norm_nonneg _) hny 2
    have h3 := pow_le_pow_left₀ (matrix_norm_nonneg _) hnz 2
    have h4 := (le_abs_self _).trans (h_le_2460.trans h_loc_456)
    exact sq_le h0 (by linarith) (by nlinarith)
  obtain ⟨P, hP⟩ : ∃ P, P = E.Z ^ k := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ map_zeta_ratio
  have hP0 : 0 < P := by linarith
  obtain ⟨Q, h_loc_22225⟩ : ∃ Q, Q = E.g.β * P⁻¹ := ⟨_, rfl⟩
  have h_loc_8660 : E.g.β = Q * P := by rw [h_loc_22225, mul_assoc, inv_mul_cancel₀ hP0.ne', mul_one]
  have h_loc_21546 : P ^ 3 * E.Z ^ 30 ≤ Q := by
    have h_loc_6294 : E.Z ^ (4 * k + 30) = P ^ 3 * E.Z ^ 30 * P := by
      rw [pow_add, mul_comm 4 k, pow_mul, ← hP]; ring
    rw [h_loc_6294, h_loc_8660] at hβ
    exact le_of_mul_le_mul_right hβ hP0
  have h_loc_14860 : E.g.β * E.Z ^ (k + 7) = Q * P * (P * E.Z ^ 7) := by rw [h_loc_8660, pow_add, ← hP]
  have h_le_4156 : E.Z ^ (4 * k + 24) = P ^ 4 * E.Z ^ 24 := by rw [pow_add, mul_comm 4 k, pow_mul, ← hP]
  set t : ℝ≥0 := (E.g.β * E.Z ^ (k + 7)).toNNReal with ht
  have h_le_6537 : (t : ℝ) = Q * P * (P * E.Z ^ 7) := by
    rw [ht, Real.coe_toNNReal _ (mul_nonneg h_ne_zero_1056.le (pow_nonneg h_diff.le _)), h_loc_14860]
  have exc_101 : 0 < t := by
    rw [← NNReal.coe_pos, h_le_6537]
    exact mul_pos (mul_pos (lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_diff 30)) h_loc_21546) hP0)
      (mul_pos hP0 (pow_pos h_diff 7))
  have h_loc_2874 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.sector_1 E.S.exists_alg_closed_valuation_extension h_loc_22616 h_le_1494 n hvol exc_101
  have hD1 := reduction_pairing_error E h_loc_22616 h_le_1494 t
  have analytic_norm_bound_eq := reduction_pairing_error E h_le_1494 h_loc_22616 t
  rw [matrix_family_pairing_comm (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 b q X)), matrix_family_pairing_comm (E.ℛ.pow_100 b q X)] at analytic_norm_bound_eq
  try push_cast at h_loc_2874
  rw [h_le_6537] at h_loc_2874 hD1 analytic_norm_bound_eq
  have h_le_5183 : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 a q X)) (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 b q X)) ≤ (E.Z ^ (4 * k + 24))⁻¹ := h_loc_10644
  have hε : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 a q X)) (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 b q X)) - matrix_family_bilinear_form (E.ℛ.pow_100 a q X) (E.ℛ.pow_100 b q X) ≤
      2 / (P ^ 4 * E.Z ^ 24) := by
    rw [← h_le_4156, div_eq_mul_inv]
    linarith [neg_abs_le (matrix_family_bilinear_form (E.ℛ.pow_100 a q X) (E.ℛ.pow_100 b q X))]
  have hd : dist n ProjectiveKobayashiChain.o ≤ Q * P * E.Z * E.Z ^ 2 := by
    have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg h_ne_zero_1056.le h_diff.le)
    rw [hA, h_loc_8660] at hdist
    exact hdist
  have h_loc_14118 : ((2 * t) • E.ℛ.pow_100 a q X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, h_loc_22616, mul_zero]
  have h_loc_7189 : ((2 * t) • E.ℛ.pow_100 b q X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, h_le_1494, mul_zero]
  have h_ne_zero_829 := add_nonneg (com_125.local_derivation_defect_nonneg E.S.exists_alg_closed_valuation_extension h_loc_14118 h_loc_7189) (com_125.local_derivation_defect_nonneg E.S.exists_alg_closed_valuation_extension h_loc_7189 h_loc_14118)
  have h_ne_zero_368 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_diff 30)) h_loc_21546
  have h_le_6942 := quadratic_error_bound_2 int_109 hP1 h_ne_zero_368 hε hny hnz (add_le_add hD1 analytic_norm_bound_eq)
  have shifted_commutator_sandwich_eq_zero := sq_div_scale_le_hundredth int_109 hP1 h_ne_zero_368 dist_nonneg hd
  have mul_106 := delta_div_scale_le_fiftieth int_109 hP1 h_loc_21546 h_le_6942
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := bezout_mul_sqrt_delta_le int_109 hP1 h_loc_21546 h_le_6942 hns
  rw [← hP, ← h_loc_22225]
  have h_le_8420 : E.S.b (E.ℛ.pow_100 a q X) n + E.S.b (E.ℛ.pow_100 b q X) n -
      dist n ProjectiveKobayashiChain.o ^ 2 / (2 * (Q * P * (P * E.Z ^ 7))) -
      (com_125.local_derivation_defect E.S.exists_alg_closed_valuation_extension ((2 * t) • E.ℛ.pow_100 a q X) ((2 * t) • E.ℛ.pow_100 b q X) +
        com_125.local_derivation_defect E.S.exists_alg_closed_valuation_extension ((2 * t) • E.ℛ.pow_100 b q X) ((2 * t) • E.ℛ.pow_100 a q X)) / (4 * (Q * P * (P * E.Z ^ 7))) -
      isi_100 (E.ℛ.pow_100 a q X ⊞₂ E.ℛ.pow_100 b q X) *
        √((com_125.local_derivation_defect E.S.exists_alg_closed_valuation_extension ((2 * t) • E.ℛ.pow_100 a q X) ((2 * t) • E.ℛ.pow_100 b q X) +
          com_125.local_derivation_defect E.S.exists_alg_closed_valuation_extension ((2 * t) • E.ℛ.pow_100 b q X) ((2 * t) • E.ℛ.pow_100 a q X)) / 2) ≤
      E.S.b (E.ℛ.pow_100 a q X ⊞₂ E.ℛ.pow_100 b q X) n := h_loc_2874
  linarith [shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, h_le_8420]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_10

end
