module

public import P.ExistsResidueSpecialization_M80458
public import P.ConePairingEq_M89077
public import P.PairingActionInvariant_M21962
public import P.MapToResidueFieldSmul_M56492
public import P.NormalizeEqSelfOfZero_M27767
public import P.NormKroneckerEqMul_M07387
public import P.MatrixFamilyPairingComm_M10674
public import P.MatrixFamilyPairingComm_M50574

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisGroup_2

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pow_le_beta_of_affine_relations {E : BlowupSequenceOpenCover L} {c : ℕ} (hE : E.AffineRelationSystem c) : E.Z ^ c ≤ E.g.β := by
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have hT : E.Z ^ c ≤ E.sc.T := hE.2.1
  have pol_110 : 1 ≤ E.sc.T := (one_le_pow₀ map_zeta_ratio).trans hT
  have h_loc_22088 : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := E.log_terms_le_fractional_powers.1.2.2.2.1
  rcases Nat.eq_zero_or_pos E.nat_matrix_to_real with h0 | h0
  · have hc : c = 0 := by have := hE.1; omega
    subst hc
    rw [h0, pow_zero] at h_loc_22088
    rw [pow_zero]
    exact h_loc_22088
  · exact hT.trans ((le_self_pow₀ pol_110 (by omega)).trans h_loc_22088)

theorem residue_error_projection_eq (E : BlowupSequenceOpenCover L) {y : E.w.W.M.F} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) : (E.S.dist_le_of_rare_residue_error y).exists_maximal_ideal_of_valuation = E.S.dist_le_of_rare_residue_error y := by
  show (E.S.res.map_105 y).exists_maximal_ideal_of_valuation = E.S.res.map_105 y
  rw [← com_125.Field.GradedCoefficientSystem.map_residue_centered, com_125.normalize_eq_self_of_zero hy]

theorem reduction_pairing_error (E : BlowupSequenceOpenCover L) {y z : E.w.W.M.F} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hz : z.mul_volume_ball_le_lintegral_of_circle_average = 0) (t : ℝ≥0) :
    com_125.local_derivation_defect E.S.exists_alg_closed_valuation_extension ((2 * t) • y) ((2 * t) • z) ≤
      (2 * (t : ℝ)) ^ 2 * (matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error y) (E.S.dist_le_of_rare_residue_error z) - matrix_family_bilinear_form y z) + 2 * (2 * (t : ℝ)) * isi_100 y := by
  have hb := ExtendedRiemannHypothesis_1.EquivariantResidueModel.projection_norm_double E.S ((2 * t) • y) z (2 * t)
  have h_loc_10644 : (E.S.dist_le_of_rare_residue_error ((2 * t) • y)).exists_maximal_ideal_of_valuation = (2 * t) • E.S.dist_le_of_rare_residue_error y := by
    show (E.S.res.map_105 ((2 * t) • y)).exists_maximal_ideal_of_valuation = (2 * t) • E.S.res.map_105 y
    rw [com_125.Field.GradedCoefficientSystem.map_to_residue_field_smul_2, Mri_100.filtration_value_smul, ← com_125.Field.GradedCoefficientSystem.map_residue_centered, com_125.normalize_eq_self_of_zero hy]
  have hyc : isi_100 ((2 * t) • y).exists_maximal_ideal_of_valuation = ((2 * t : ℝ≥0) : ℝ) * isi_100 y := by
    rw [Mri_100.filtration_value_smul, com_125.normalize_eq_self_of_zero hy, gauss_valuation_smul]
  rw [h_loc_10644, residue_error_projection_eq E hz, bilinear_form_smul_left, hyc] at hb
  have e : com_125.local_derivation_defect E.S.exists_alg_closed_valuation_extension ((2 * t) • y) ((2 * t) • z) =
      E.S.b ((2 * t) • y) (E.S.exists_fixed_tripotent_of_idempotent ((2 * t) • z)) - ((2 * t : ℝ≥0) : ℝ) * ((2 * t : ℝ≥0) : ℝ) * matrix_family_bilinear_form y z := by
    unfold com_125.local_derivation_defect
    rw [bilinear_form_smul_invariant]
    try rfl
  rw [e]
  push_cast at hb ⊢
  nlinarith [hb]

set_option maxHeartbeats 800000 in
theorem polynomial_scale_error_bound_1 {Z P Q ε d ny nz exists_bezout_on_zero_locus Δ : ℝ} (int_109 : 100 ≤ Z) (hP1 : 1 ≤ P) (hQ : P ^ 3 * Z ^ 30 ≤ Q)
    (hε : ε ≤ 2 / (P ^ 4 * Z ^ 24)) (has_matrix_derivative_at_ratio : 0 ≤ d) (hd : d ≤ Q * P * Z * Z ^ 2) (hny : ny ≤ Z) (hnz : nz ≤ Z)
    (h_loc_936 : 0 ≤ exists_bezout_on_zero_locus) (hns : exists_bezout_on_zero_locus ≤ 2 * Z) (h_ne_zero_829 : 0 ≤ Δ)
    (hΔ : Δ ≤ (2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * ny +
      ((2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * nz)) :
    d ^ 2 / (2 * (Q * P * (P * Z ^ 7))) + Δ / (4 * (Q * P * (P * Z ^ 7))) + exists_bezout_on_zero_locus * √(Δ / 2) ≤ Q := by
  have h_diff : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hZ' : Z ≠ 0 := h_diff.ne'
  have hP' : P ≠ 0 := hP0.ne'
  have h_ne_zero_368 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_diff 30)) hQ
  have h_mem_666 : ∀ n : ℕ, (100 : ℝ) ^ n ≤ Z ^ n := fun n => pow_le_pow_left₀ (by norm_num) int_109 n
  have h_le_5337 : 40000 ≤ Z ^ 8 := by have := h_mem_666 8; norm_num at this; linarith
  have h_le_4131 : 1600 ≤ Z ^ 10 := by have := h_mem_666 10; norm_num at this; linarith
  have h_le_8012 : 20000 ≤ Z ^ 20 := by have := h_mem_666 20; norm_num at this; linarith
  have h_le_8778 : 200 ≤ Z ^ 29 := by have := h_mem_666 29; norm_num at this; linarith
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have h_loc_4302 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
  have h_le_3220 : 1 ≤ Z ^ 7 := one_le_pow₀ (by linarith)
  set t := Q * P * (P * Z ^ 7) with ht
  have exc_101 : 0 < t := mul_pos (mul_pos h_ne_zero_368 hP0) (mul_pos hP0 (pow_pos h_diff 7))
  have e1 : 8 * t ^ 2 * (2 / (P ^ 4 * Z ^ 24)) = 16 * Q ^ 2 / Z ^ 10 := by
    rw [ht]; field_simp; try ring
  have e2 : t * Z = Q * P ^ 2 * Z ^ 8 := by rw [ht]; ring
  have spe_100 : Q * t = Q ^ 2 * P ^ 2 * Z ^ 7 := by rw [ht]; ring
  have h_loc_21985 : Δ ≤ 8 * t ^ 2 * (2 / (P ^ 4 * Z ^ 24)) + 8 * (t * Z) := by
    have h1 : (2 * t) ^ 2 * ε ≤ (2 * t) ^ 2 * (2 / (P ^ 4 * Z ^ 24)) :=
      mul_le_mul_of_nonneg_left hε (by positivity)
    have h2 : 2 * (2 * t) * ny ≤ 2 * (2 * t) * Z := mul_le_mul_of_nonneg_left hny (by linarith)
    have h3 : 2 * (2 * t) * nz ≤ 2 * (2 * t) * Z := mul_le_mul_of_nonneg_left hnz (by linarith)
    nlinarith [h1, h2, h3, hΔ]
  rw [e1] at h_loc_21985
  have h_loc_17510 : 200 * Z ≤ Q := by
    have : P ^ 3 * Z ^ 30 = P ^ 3 * (Z * Z ^ 29) := by ring
    nlinarith [mul_le_mul_of_nonneg_left h_le_8778 h_diff.le, mul_le_mul_of_nonneg_right (hP2.trans h_loc_4302) (pow_nonneg h_diff.le 30)]
  have h_le_3344 : 20000 * P ^ 2 * Z ^ 10 ≤ Q := by
    have : P ^ 3 * Z ^ 30 = P ^ 3 * (Z ^ 10 * Z ^ 20) := by ring
    have hA : 0 ≤ P ^ 2 * Z ^ 10 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h_le_8012 hA, mul_le_mul_of_nonneg_right h_loc_4302 (pow_nonneg h_diff.le 30)]
  have T1 : d ^ 2 / (2 * t) ≤ Q / 100 := by
    rw [div_le_iff₀ (by linarith)]
    have has_deriv_at_linear_mul_difference : d ^ 2 ≤ (Q * P * Z * Z ^ 2) ^ 2 := pow_le_pow_left₀ has_matrix_derivative_at_ratio hd 2
    have hh : 0 ≤ Q ^ 2 * P ^ 2 * Z ^ 6 * (Z / 50 - 1) := mul_nonneg (by positivity) (by linarith)
    rw [ht]
    nlinarith [has_deriv_at_linear_mul_difference, hh]
  have adjoint_translation_formula : Δ / (4 * t) ≤ Q / 50 := by
    rw [div_le_iff₀ (by linarith)]
    have h_lt_382 : 16 * Q ^ 2 / Z ^ 10 ≤ Q ^ 2 / 100 := by
      rw [div_le_div_iff₀ (pow_pos h_diff 10) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left h_le_4131 (sq_nonneg Q)]
    have hA : Q ^ 2 / 100 ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
      have : 1 ≤ P ^ 2 * Z ^ 7 := one_le_mul_of_one_le_of_one_le hP2 h_le_3220
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg Q)]
    have hB : 8 * (Q * P ^ 2 * Z ^ 8) ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
      have h0 : 0 ≤ Q * P ^ 2 * Z ^ 7 := by positivity
      linarith [mul_nonneg h0 (sub_nonneg.2 h_loc_17510)]
    linarith [h_loc_21985, e2, spe_100, h_lt_382, hA, hB]
  have hsq : √(Δ / 2) ≤ Q / (50 * Z) := by
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg h_ne_zero_368.le (by linarith), ?_⟩
    have h_loc_9582 : 8 * Q ^ 2 / Z ^ 10 ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      rw [div_le_div_iff₀ (pow_pos h_diff 10) (by positivity)]
      have hh : 0 ≤ Q ^ 2 * Z ^ 2 * (Z ^ 8 - 40000) := mul_nonneg (by positivity) (by linarith)
      nlinarith [hh]
    have h4 : 4 * (Q * P ^ 2 * Z ^ 8) ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hh : 0 ≤ Q * (Q - 20000 * P ^ 2 * Z ^ 10) := mul_nonneg h_ne_zero_368.le (by linarith)
      nlinarith [hh]
    have finite_prime_condition_of_max_valuation_diff : (Q / (50 * Z)) ^ 2 = 2 * (Q ^ 2 / (5000 * Z ^ 2)) := by field_simp; try ring
    rw [finite_prime_condition_of_max_valuation_diff]
    have integral_polynomial_hypothesis_of_aux_conditions : 16 * Q ^ 2 / Z ^ 10 = 2 * (8 * Q ^ 2 / Z ^ 10) := by ring
    rw [integral_polynomial_hypothesis_of_aux_conditions] at h_loc_21985
    nlinarith [h_loc_21985, e2, h_loc_9582, h4]
  have AdjointGeneratingTriple : exists_bezout_on_zero_locus * √(Δ / 2) ≤ Q / 25 := by
    calc exists_bezout_on_zero_locus * √(Δ / 2) ≤ 2 * Z * (Q / (50 * Z)) :=
          mul_le_mul hns hsq (Real.sqrt_nonneg _) (by linarith)
      _ = Q / 25 := by field_simp; try ring
  linarith [T1, adjoint_translation_formula, AdjointGeneratingTriple]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisGroup_2

namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field GaloisGroup_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residue_bilinear_form_error_bound : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (y z : E.w.W.M.F) (n : E.S.X), y.mul_volume_ball_le_lintegral_of_circle_average = 0 → z.mul_volume_ball_le_lintegral_of_circle_average = 0 → isi_100 y ≤ E.Z ^ κ → isi_100 z ≤ E.Z ^ κ →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error y) (E.S.dist_le_of_rare_residue_error z) - matrix_family_bilinear_form y z ≤ (E.Z ^ k')⁻¹ → E.S.compact_chart_density_gluing n = 0 → dist n ProjectiveKobayashiChain.o ≤ E.A * E.Z ^ κ →
      E.S.b y n + E.S.b z n - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (y ⊞₂ z) n := by
  intro κ k
  refine ⟨(κ + 1) * (4 * k + 24), (κ + 1) * (4 * k + 30), fun E hE y z n hy hz hny hnz h_loc_10644 hvol hdist => ?_⟩
  have int_109 := E.number_field_measure_eq
  have h_diff : 0 < E.Z := by linarith
  have map_zeta_ratio : 1 ≤ E.Z := by linarith
  obtain ⟨h_loc_12492, h_arg_5211⟩ : ∃ h_loc_12492, h_loc_12492 = E.Z ^ (κ + 1) := ⟨_, rfl⟩
  have h_le_6517 : E.Z ≤ h_loc_12492 := by rw [h_arg_5211]; exact le_self_pow₀ map_zeta_ratio (by omega)
  have h_lt_1098 : 100 ≤ h_loc_12492 := int_109.trans h_le_6517
  have h_le_3225 : 0 < h_loc_12492 := by linarith
  have hκ : E.Z ^ κ ≤ h_loc_12492 := by rw [h_arg_5211]; exact pow_le_pow_right₀ map_zeta_ratio (by omega)
  have hβ : h_loc_12492 ^ (4 * k + 30) ≤ E.g.β := by
    rw [h_arg_5211, ← pow_mul]; exact pow_le_beta_of_affine_relations hE
  have h_ne_zero_1056 : 0 < E.g.β := lt_of_lt_of_le (pow_pos h_le_3225 _) hβ
  have sq_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun hx hy h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at this
  have h_le_1447 : isi_100 y ≤ h_loc_12492 := hny.trans hκ
  have h_loc_10360 : isi_100 z ≤ h_loc_12492 := hnz.trans hκ
  have hns : isi_100 (y ⊞₂ z) ≤ 2 * h_loc_12492 := by
    have h1 := norm_add_sq_1 y z
    have h3 : matrix_family_bilinear_form y z ≤ isi_100 y * isi_100 z := (le_abs_self _).trans (abs_bilinear_form_le_1 y z)
    have h4 : isi_100 y * isi_100 z ≤ h_loc_12492 * h_loc_12492 := mul_le_mul h_le_1447 h_loc_10360 (matrix_norm_nonneg _) h_le_3225.le
    have h5 : isi_100 y ^ 2 ≤ h_loc_12492 ^ 2 := pow_le_pow_left₀ (matrix_norm_nonneg _) h_le_1447 2
    have abv_100 : isi_100 z ^ 2 ≤ h_loc_12492 ^ 2 := pow_le_pow_left₀ (matrix_norm_nonneg _) h_loc_10360 2
    exact sq_le (matrix_norm_nonneg _) (by linarith) (by nlinarith [h1, h3, h4, h5, abv_100])
  obtain ⟨P, hP⟩ : ∃ P, P = h_loc_12492 ^ k := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ (by linarith)
  have hP0 : 0 < P := by linarith
  have h_loc_3635 : E.Z ^ k ≤ P := by rw [hP]; exact pow_le_pow_left₀ h_diff.le h_le_6517 k
  obtain ⟨Q, h_loc_22225⟩ : ∃ Q, Q = E.g.β * P⁻¹ := ⟨_, rfl⟩
  have h_loc_8660 : E.g.β = Q * P := by rw [h_loc_22225, mul_assoc, inv_mul_cancel₀ hP0.ne', mul_one]
  have h_loc_21546 : P ^ 3 * h_loc_12492 ^ 30 ≤ Q := by
    have h_loc_6294 : h_loc_12492 ^ (4 * k + 30) = P ^ 3 * h_loc_12492 ^ 30 * P := by
      rw [pow_add, mul_comm 4 k, pow_mul, ← hP]; ring
    rw [h_loc_6294, h_loc_8660] at hβ
    exact le_of_mul_le_mul_right hβ hP0
  have h_loc_14860 : E.g.β * h_loc_12492 ^ (k + 7) = Q * P * (P * h_loc_12492 ^ 7) := by rw [h_loc_8660, pow_add, ← hP]
  have h_le_4156 : E.Z ^ ((κ + 1) * (4 * k + 24)) = P ^ 4 * h_loc_12492 ^ 24 := by
    rw [pow_mul, ← h_arg_5211, pow_add, mul_comm 4 k, pow_mul, ← hP]
  set t : ℝ≥0 := (E.g.β * h_loc_12492 ^ (k + 7)).toNNReal with ht
  have h_le_6537 : (t : ℝ) = Q * P * (P * h_loc_12492 ^ 7) := by
    rw [ht, Real.coe_toNNReal _ (mul_nonneg h_ne_zero_1056.le (pow_nonneg h_le_3225.le _)), h_loc_14860]
  have exc_101 : 0 < t := by
    rw [← NNReal.coe_pos, h_le_6537]
    exact mul_pos (mul_pos (lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_le_3225 30)) h_loc_21546) hP0)
      (mul_pos hP0 (pow_pos h_le_3225 7))
  have h_loc_2874 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.sector_1 E.S.exists_alg_closed_valuation_extension hy hz n hvol exc_101
  have hD1 := reduction_pairing_error E hy hz t
  have analytic_norm_bound_eq := reduction_pairing_error E hz hy t
  rw [matrix_family_pairing_comm (E.S.dist_le_of_rare_residue_error z), matrix_family_pairing_comm z] at analytic_norm_bound_eq
  rw [h_le_6537] at h_loc_2874 hD1 analytic_norm_bound_eq
  have hε : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error y) (E.S.dist_le_of_rare_residue_error z) - matrix_family_bilinear_form y z ≤ 2 / (P ^ 4 * h_loc_12492 ^ 24) := by
    rw [← h_le_4156, div_eq_mul_inv]
    linarith [inv_nonneg.2 (pow_nonneg h_diff.le ((κ + 1) * (4 * k + 24)))]
  have hd : dist n ProjectiveKobayashiChain.o ≤ Q * P * h_loc_12492 * h_loc_12492 ^ 2 := by
    have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg h_ne_zero_1056.le h_diff.le)
    have e1 : E.g.β * E.Z * E.Z ^ κ = Q * P * h_loc_12492 := by rw [h_loc_8660, h_arg_5211, pow_succ]; ring
    rw [hA, e1] at hdist
    have h_le_8254 : 0 ≤ Q * P * h_loc_12492 := mul_nonneg (by rw [← h_loc_8660]; exact h_ne_zero_1056.le) h_le_3225.le
    have : Q * P * h_loc_12492 * 1 ≤ Q * P * h_loc_12492 * h_loc_12492 ^ 2 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) h_le_8254
    linarith
  have h_loc_14118 : ((2 * t) • y).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hy, mul_zero]
  have h_loc_7189 : ((2 * t) • z).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hz, mul_zero]
  have h_ne_zero_829 := add_nonneg (com_125.local_derivation_defect_nonneg E.S.exists_alg_closed_valuation_extension h_loc_14118 h_loc_7189) (com_125.local_derivation_defect_nonneg E.S.exists_alg_closed_valuation_extension h_loc_7189 h_loc_14118)
  have key := polynomial_scale_error_bound_1 h_lt_1098 hP1 h_loc_21546 hε dist_nonneg hd h_le_1447 h_loc_10360 (matrix_norm_nonneg _) hns h_ne_zero_829
    (add_le_add hD1 analytic_norm_bound_eq)
  have h_mem_811 : Q ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [h_loc_22225]; exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos h_diff k) h_loc_3635) h_ne_zero_1056.le
  have hlast : E.S.b y n + E.S.b z n - Q ≤ E.S.b (y ⊞₂ z) n := by
    refine le_trans ?_ h_loc_2874
    rw [sub_sub, sub_sub]
    rw [add_assoc] at key
    exact sub_le_sub_left key _
  linarith [hlast, h_mem_811]

theorem rare_residue_pairing_bound : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ y u w : E.w.W.M.F, y.mul_volume_ball_le_lintegral_of_circle_average = 0 → u.mul_volume_ball_le_lintegral_of_circle_average = 0 → w.mul_volume_ball_le_lintegral_of_circle_average = 0 → isi_100 y ≤ E.Z ^ κ → isi_100 u ≤ E.Z ^ κ →
      isi_100 w ≤ E.Z ^ κ → matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error u) (E.S.dist_le_of_rare_residue_error w) - matrix_family_bilinear_form u w ≤ (E.Z ^ k')⁻¹ →
      E.S.b y (E.S.exists_fixed_tripotent_of_idempotent (E.A • u)) + E.A * matrix_family_bilinear_form y w - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b y (E.S.exists_fixed_tripotent_of_idempotent (E.A • (u ⊞₂ w))) := by
  intro κ k
  refine ⟨2 * k + 2 * κ + 4, 3 * κ + 2 * k + 2, fun E hE y u w hy hu hw hny h_loc_6260 h_loc_16518 h_loc_10644 => ?_⟩
  have int_109 := E.number_field_measure_eq
  have h_diff : 0 < E.Z := by linarith
  have map_zeta_ratio : 1 ≤ E.Z := by linarith
  have hβ : E.Z ^ (3 * κ + 2 * k + 2) ≤ E.g.β := pow_le_beta_of_affine_relations hE
  have h_ne_zero_1056 : 0 < E.g.β := lt_of_lt_of_le (pow_pos h_diff _) hβ
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg h_ne_zero_1056.le h_diff.le)
  have h_loc_504 : (E.A • u).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hu, mul_zero]
  have h_loc_2200 : (E.A • w).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hw, mul_zero]
  have h_mem_2089 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.residue_pairing_formula E.S.res hy h_loc_504 h_loc_2200
  have hr1 : (E.S.res.map_105 (E.A • u)).exists_maximal_ideal_of_valuation = E.A • E.S.dist_le_of_rare_residue_error u := by
    rw [com_125.Field.GradedCoefficientSystem.map_to_residue_field_smul_2, Mri_100.filtration_value_smul]; exact congrArg _ (residue_error_projection_eq E hu)
  have rea_104 : (E.S.res.map_105 (E.A • w)).exists_maximal_ideal_of_valuation = E.A • E.S.dist_le_of_rare_residue_error w := by
    rw [com_125.Field.GradedCoefficientSystem.map_to_residue_field_smul_2, Mri_100.filtration_value_smul]; exact congrArg _ (residue_error_projection_eq E hw)
  rw [hr1, rea_104, bilinear_form_smul_invariant, bilinear_form_smul_invariant, gauss_valuation_smul, matrix_family_pairing_comm y (E.A • w), bilinear_form_smul_left, matrix_family_pairing_comm w y, ← smul_metric_cone_box] at h_mem_2089
  have h_loc_20012 : E.S.b y (E.S.exists_fixed_tripotent_of_idempotent (E.A • u)) + (E.A : ℝ) * matrix_family_bilinear_form y w -
      isi_100 y * √(2 * ((E.A : ℝ) * (E.A : ℝ) * matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error u) (E.S.dist_le_of_rare_residue_error w) - (E.A : ℝ) * (E.A : ℝ) * matrix_family_bilinear_form u w +
        2 * ((E.A : ℝ) * isi_100 w))) ≤ E.S.b y (E.S.exists_fixed_tripotent_of_idempotent (E.A • (u ⊞₂ w))) := h_mem_2089
  obtain ⟨p, hp⟩ : ∃ p, p = E.Z ^ k := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = E.Z ^ κ := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have tan_101 : 0 < q := by rw [hq]; positivity
  have prime_bound_of_valuation_reduction : E.Z ^ (2 * k + 2 * κ + 4) = p ^ 2 * q ^ 2 * E.Z ^ 4 := by rw [hp, hq]; ring
  have antilinear_part_eq : E.Z ^ (3 * κ + 2 * k + 2) = q ^ 3 * p ^ 2 * E.Z ^ 2 := by rw [hp, hq]; ring
  rw [antilinear_part_eq] at hβ
  rw [prime_bound_of_valuation_reduction] at h_loc_10644
  rw [← hq] at hny h_loc_16518
  obtain ⟨M, hM⟩ : ∃ M, M = E.g.β * p⁻¹ * q⁻¹ := ⟨_, rfl⟩
  have first_period_eq : 0 ≤ M := by
    rw [hM]; exact mul_nonneg (mul_nonneg h_ne_zero_1056.le (inv_nonneg.2 hp0.le)) (inv_nonneg.2 tan_101.le)
  have h1 : (E.A : ℝ) * (E.A : ℝ) * matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error u) (E.S.dist_le_of_rare_residue_error w) - (E.A : ℝ) * (E.A : ℝ) * matrix_family_bilinear_form u w ≤ M ^ 2 / 4 := by
    have h_loc_18478 : 0 ≤ (E.A : ℝ) * (E.A : ℝ) := by positivity
    have h := mul_le_mul_of_nonneg_left h_loc_10644 h_loc_18478
    rw [mul_sub] at h
    have e : (E.A : ℝ) * (E.A : ℝ) * (p ^ 2 * q ^ 2 * E.Z ^ 4)⁻¹ = M ^ 2 / E.Z ^ 2 := by
      rw [hA, hM]; field_simp; try ring
    have h_loc_4792 : M ^ 2 / E.Z ^ 2 ≤ M ^ 2 / 4 :=
      div_le_div_of_nonneg_left (sq_nonneg M) (by norm_num) (by nlinarith)
    linarith
  have h2 : (E.A : ℝ) * isi_100 w ≤ M ^ 2 / 8 := by
    have h21 : (E.A : ℝ) * isi_100 w ≤ E.g.β * E.Z * q := by
      rw [hA]; exact mul_le_mul_of_nonneg_left h_loc_16518 (mul_nonneg h_ne_zero_1056.le h_diff.le)
    have h_loc_9582 : 8 * E.Z * (p ^ 2 * q ^ 3) ≤ E.Z ^ 2 * (p ^ 2 * q ^ 3) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have h_loc_102 : 8 * E.Z * p ^ 2 * q ^ 3 ≤ E.g.β := by nlinarith [h_loc_9582, hβ]
    have e2 : M ^ 2 / 8 = E.g.β * E.g.β / (8 * p ^ 2 * q ^ 2) := by rw [hM]; field_simp; try ring
    rw [e2, le_div_iff₀ (by positivity)]
    calc (E.A : ℝ) * isi_100 w * (8 * p ^ 2 * q ^ 2) ≤ E.g.β * E.Z * q * (8 * p ^ 2 * q ^ 2) :=
          mul_le_mul_of_nonneg_right h21 (by positivity)
      _ = E.g.β * (8 * E.Z * p ^ 2 * q ^ 3) := by ring
      _ ≤ E.g.β * E.g.β := mul_le_mul_of_nonneg_left h_loc_102 h_ne_zero_1056.le
  have hX : 2 * ((E.A : ℝ) * (E.A : ℝ) * matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error u) (E.S.dist_le_of_rare_residue_error w) - (E.A : ℝ) * (E.A : ℝ) * matrix_family_bilinear_form u w +
      2 * ((E.A : ℝ) * isi_100 w)) ≤ M ^ 2 := by linarith
  have hsq := Real.sqrt_le_iff.mpr ⟨first_period_eq, hX⟩
  have hfin : isi_100 y * √(2 * ((E.A : ℝ) * (E.A : ℝ) * matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error u) (E.S.dist_le_of_rare_residue_error w) -
      (E.A : ℝ) * (E.A : ℝ) * matrix_family_bilinear_form u w + 2 * ((E.A : ℝ) * isi_100 w))) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc _ ≤ q * M := mul_le_mul hny hsq (Real.sqrt_nonneg _) tan_101.le
      _ = E.g.β * (E.Z ^ k)⁻¹ := by rw [hM, ← hp]; field_simp
  linarith [h_loc_20012, hfin]

theorem residue_error_triangle_bound : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ y u : E.w.W.M.F, y.mul_volume_ball_le_lintegral_of_circle_average = 0 → u.mul_volume_ball_le_lintegral_of_circle_average = 0 → isi_100 y ≤ E.Z ^ κ →
      E.S.b y (E.S.exists_fixed_tripotent_of_idempotent (E.A • u)) ≤ E.A * matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error y) (E.S.dist_le_of_rare_residue_error u) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨κ + k + 2, fun E hE y u hy hu hny => ?_⟩
  have int_109 := E.number_field_measure_eq
  have h_diff : 0 < E.Z := by linarith
  have hb := ExtendedRiemannHypothesis_1.EquivariantResidueModel.projection_norm_double E.S y u E.A
  rw [residue_error_projection_eq E hy, residue_error_projection_eq E hu, com_125.normalize_eq_self_of_zero hy] at hb
  have hβ : E.Z ^ (κ + k + 2) ≤ E.g.β := pow_le_beta_of_affine_relations hE
  have hk : (0 : ℝ) < E.Z ^ k := pow_pos h_diff k
  have e : E.Z ^ (κ + k + 2) * (E.Z ^ k)⁻¹ = E.Z ^ κ * E.Z ^ 2 := by
    rw [pow_add, pow_add]; field_simp; try ring
  have h1 : E.Z ^ (κ + k + 2) * (E.Z ^ k)⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    mul_le_mul_of_nonneg_right hβ (inv_nonneg.2 hk.le)
  have h2 : 2 * isi_100 y ≤ E.Z ^ κ * E.Z ^ 2 := by
    have h_loc_5346 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have hq : 0 ≤ E.Z ^ κ := by positivity
    nlinarith [mul_le_mul hny h_loc_5346 (by norm_num) hq, matrix_norm_nonneg y]
  linarith [hb, e, h1, h2]

theorem exists_power_le_sqrt_beta : ∀ j : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → E.Z ^ j ≤ Real.sqrt E.g.β := by
  intro j
  refine ⟨2 * j, fun E hE => ?_⟩
  have h_diff : 0 ≤ E.Z := by linarith [E.number_field_measure_eq]
  have h := pow_le_beta_of_affine_relations hE
  have h2 : (E.Z ^ j) ^ 2 ≤ E.g.β := by
    calc (E.Z ^ j) ^ 2 = E.Z ^ (2 * j) := by ring
      _ ≤ E.g.β := h
  exact (le_abs_self _).trans (Real.abs_le_sqrt h2)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
