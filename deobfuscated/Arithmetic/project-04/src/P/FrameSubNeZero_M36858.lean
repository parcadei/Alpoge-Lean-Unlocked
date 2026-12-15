import Mathlib
import P.WittCoordinateLift_M28223
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.IntegralMatrixWitness_M45796
import P.EvalEqZeroOfAevalEqZeroOfIndep_M81519
import P.BoundedCoefficientFamily_M44476
import P.ExistsIntegralAdjointSeparator_M11158
import P.ExplicitGrowthBound_M86995
import P.DedekindWeierstrassConditionHolds_M33585
import P.NumberFieldLocalConditionHolds_M68368
import P.ExtendFiveTupleEq_M85954

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace residue_matrix_condition_6.F.WeierstrassModel_1

open residue_matrix_condition_6 residue_matrix_condition_6.F Polynomial WeierstrassCurve.Affine

section Frames

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

theorem frame_sub_ne_zero (fr : Frame W) : fr.e 1 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem frame_endpoint_sub_ne_zero (fr : Frame W) : fr.e 2 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem frame_difference_ne_zero (fr : Frame W) : fr.e 2 - fr.e 1 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem frame_lambda_ne_zero (fr : Frame W) : fr.lam ≠ 0 := div_ne_zero (frame_endpoint_sub_ne_zero fr) (frame_sub_ne_zero fr)

theorem frame_lambda_ne_one (fr : Frame W) : fr.lam ≠ 1 := by
  intro h
  have h1 := frame_sub_ne_zero fr
  have h2 := frame_difference_ne_zero fr
  unfold Frame.lam at h
  rw [div_eq_one_iff_eq h1] at h
  exact h2 (by linear_combination h)

theorem frame_root_cubic_eq_zero (fr : Frame W) (i : Fin 3) :
    4 * fr.e i ^ 3 + (algebraMap K (AlgebraicClosure K)) W.b₂ * fr.e i ^ 2 + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ * fr.e i + (algebraMap K (AlgebraicClosure K)) W.b₆ = 0 := by
  have := fr.root i
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C, aeval_X,
    map_ofNat] at this
  exact this

theorem weierstrass_coefficients_of_frame (fr : Frame W) :
    (algebraMap K (AlgebraicClosure K)) W.b₂ = -4 * (fr.e 0 + fr.e 1 + fr.e 2) ∧
    2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 4 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) ∧
    (algebraMap K (AlgebraicClosure K)) W.b₆ = -4 * (fr.e 0 * fr.e 1 * fr.e 2) := by
  have tendsto_inv_pow_at_top_zero := frame_root_cubic_eq_zero fr 0
  have r1 := frame_root_cubic_eq_zero fr 1
  have r2 := frame_root_cubic_eq_zero fr 2
  have hlo_156 : fr.e 1 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h_le_6587 : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h21 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h_loc_15894 : 4 * (fr.e 1 ^ 2 + fr.e 1 * fr.e 0 + fr.e 0 ^ 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ * (fr.e 1 + fr.e 0) + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 0 :=
    mul_left_cancel₀ hlo_156 (by linear_combination r1 - tendsto_inv_pow_at_top_zero)
  have h_loc_4187 : 4 * (fr.e 2 ^ 2 + fr.e 2 * fr.e 0 + fr.e 0 ^ 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ * (fr.e 2 + fr.e 0) + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 0 :=
    mul_left_cancel₀ h_le_6587 (by linear_combination r2 - tendsto_inv_pow_at_top_zero)
  have q : 4 * (fr.e 0 + fr.e 1 + fr.e 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ = 0 :=
    mul_left_cancel₀ h21 (by linear_combination h_loc_4187 - h_loc_15894)
  have v2 : (algebraMap K (AlgebraicClosure K)) W.b₂ = -4 * (fr.e 0 + fr.e 1 + fr.e 2) := by linear_combination q
  have le_mul_pow_succ_of_div_le : 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 4 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) := by
    rw [v2] at h_loc_15894; linear_combination h_loc_15894
  refine ⟨v2, le_mul_pow_succ_of_div_le, ?_⟩
  rw [v2, le_mul_pow_succ_of_div_le] at tendsto_inv_pow_at_top_zero
  linear_combination tendsto_inv_pow_at_top_zero

theorem j_invariant_eq_lambda [W.IsElliptic] (fr : Frame W) :
    (algebraMap K (AlgebraicClosure K)) W.j = 256 * (fr.lam ^ 2 - fr.lam + 1) ^ 3 / (fr.lam ^ 2 * (fr.lam - 1) ^ 2) := by
  obtain ⟨v2, le_mul_pow_succ_of_div_le, v6⟩ := weierstrass_coefficients_of_frame fr
  have hlo_156 : fr.e 1 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h_le_6587 : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h21 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h_loc_22877 : (algebraMap K (AlgebraicClosure K)) W.b₄ = 2 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) := by linear_combination le_mul_pow_succ_of_div_le / 2
  have h_loc_2371 : 4 * (algebraMap K (AlgebraicClosure K)) W.b₈ = (algebraMap K (AlgebraicClosure K)) W.b₂ * (algebraMap K (AlgebraicClosure K)) W.b₆ - (algebraMap K (AlgebraicClosure K)) W.b₄ ^ 2 := by
    have := congrArg (algebraMap K (AlgebraicClosure K)) W.b_relation
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using this
  have integer_ring_criterion_of_saturation : (algebraMap K (AlgebraicClosure K)) W.c₄ = 16 * ((fr.e 0 + fr.e 1 + fr.e 2) ^ 2 - 3 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2)) := by
    simp only [WeierstrassCurve.c₄, map_sub, map_mul, map_pow, map_ofNat, v2, h_loc_22877]
    ring
  have hΔ : (algebraMap K (AlgebraicClosure K)) W.Δ = 16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2 := by
    have : 4 * (algebraMap K (AlgebraicClosure K)) W.Δ = 4 * (16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2) := by
      simp only [WeierstrassCurve.Δ, map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat]
      rw [v2, h_loc_22877, v6] at h_loc_2371
      rw [v2, h_loc_22877, v6]
      linear_combination (-(-4 * (fr.e 0 + fr.e 1 + fr.e 2)) ^ 2) * h_loc_2371
    exact mul_left_cancel₀ (by norm_num) this
  have hj : (algebraMap K (AlgebraicClosure K)) W.j = (algebraMap K (AlgebraicClosure K)) W.c₄ ^ 3 / (algebraMap K (AlgebraicClosure K)) W.Δ := by
    have hu : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
    have : W.j = W.c₄ ^ 3 / W.Δ := by
      rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
      field_simp
    rw [this, map_div₀, map_pow]
  rw [hj, integer_ring_criterion_of_saturation, hΔ]
  unfold Frame.lam
  have h_ne_zero_751 : fr.e 2 - fr.e 0 - (fr.e 1 - fr.e 0) ≠ 0 := by
    intro h; exact h21 (by linear_combination h)
  rw [div_sub_one hlo_156]
  field_simp
  ring

end Frames

theorem weierstrass_parameter_bound (a D k M ν exists_square_decomposition_of_quartic height_succ_le_pow_two R tendsto_inv_pow_at_top_zero ρ h : ℝ) (ha : 0 ≤ a) (hD : 1 ≤ D) (h_le_1732 : a * D ^ 4 ≤ k / 1024)
    (hk : 1024 ≤ k) (hM : 1 ≤ M) (hν : 0 ≤ ν) (h_loc_19435 : k * ν ≤ 1) (exc_100 : 0 ≤ exists_square_decomposition_of_quartic) (h_le_6721 : exists_square_decomposition_of_quartic ≤ height_succ_le_pow_two)
    (h_le_5368 : 1 ≤ height_succ_le_pow_two) (hh : 0 ≤ h) (hR : 0 ≤ R) (hr0 : tendsto_inv_pow_at_top_zero ≤ D * R)
    (dimension_eq : R ≤ exists_square_decomposition_of_quartic + 24 * ν * (2 * (h + 1) + 20 * exists_square_decomposition_of_quartic))
    (dimension_eq_1 : ρ ≤ D * (2 * M + height_succ_le_pow_two + D * R + D ^ 3 * ((10 * (h + 1) + 50 * height_succ_le_pow_two) / k + M)))
    (hU : h ≤ a * (1 + tendsto_inv_pow_at_top_zero + ρ)) :
    102 * (h + 1) ≤ k * M * height_succ_le_pow_two := by
  have matrix_comparison_of_local_data : 0 < k := by linarith
  set Z : ℝ := (10 * (h + 1) + 50 * height_succ_le_pow_two) / k with int_109
  have h_diff : 0 ≤ Z := by positivity
  have h_loc_19227 : k * Z = 10 * (h + 1) + 50 * height_succ_le_pow_two := by rw [int_109]; field_simp
  have D1 : D ≤ D ^ 4 := le_self_pow₀ hD (by norm_num)
  have D2 : D ^ 2 ≤ D ^ 4 := pow_le_pow_right₀ hD (by norm_num)
  have padic_field_derivation : 1 ≤ D ^ 4 := one_le_pow₀ hD
  have hE : 1 + tendsto_inv_pow_at_top_zero + ρ ≤ D ^ 4 * (1 + 2 * R + 3 * M + height_succ_le_pow_two + Z) := by
    have t1 : D * R ≤ D ^ 4 * R := mul_le_mul_of_nonneg_right D1 hR
    have t2 : D ^ 2 * R ≤ D ^ 4 * R := mul_le_mul_of_nonneg_right D2 hR
    have matrix_submodule_bound_combined : D * (2 * M + height_succ_le_pow_two) ≤ D ^ 4 * (2 * M + height_succ_le_pow_two) := mul_le_mul_of_nonneg_right D1 (by linarith)
    have integral_base_of_positive_level : D * (2 * M + height_succ_le_pow_two + D * R + D ^ 3 * (Z + M)) =
        D * (2 * M + height_succ_le_pow_two) + D ^ 2 * R + D ^ 4 * (Z + M) := by ring
    rw [integral_base_of_positive_level] at dimension_eq_1
    nlinarith
  have hne_106 : 0 ≤ 1 + 2 * R + 3 * M + height_succ_le_pow_two + Z := by linarith
  have h1 : h ≤ k / 1024 * (1 + 2 * R + 3 * M + height_succ_le_pow_two + Z) := by
    calc h ≤ a * (1 + tendsto_inv_pow_at_top_zero + ρ) := hU
      _ ≤ a * (D ^ 4 * (1 + 2 * R + 3 * M + height_succ_le_pow_two + Z)) := mul_le_mul_of_nonneg_left hE ha
      _ = (a * D ^ 4) * (1 + 2 * R + 3 * M + height_succ_le_pow_two + Z) := by ring
      _ ≤ k / 1024 * (1 + 2 * R + 3 * M + height_succ_le_pow_two + Z) := mul_le_mul_of_nonneg_right h_le_1732 hne_106
  have h_loc_23798 : k * R ≤ k * height_succ_le_pow_two + 24 * (2 * (h + 1) + 20 * height_succ_le_pow_two) := by
    have s1 : k * R ≤ k * (exists_square_decomposition_of_quartic + 24 * ν * (2 * (h + 1) + 20 * exists_square_decomposition_of_quartic)) := mul_le_mul_of_nonneg_left dimension_eq matrix_comparison_of_local_data.le
    have s2 : k * (exists_square_decomposition_of_quartic + 24 * ν * (2 * (h + 1) + 20 * exists_square_decomposition_of_quartic)) = k * exists_square_decomposition_of_quartic + (k * ν) * (24 * (2 * (h + 1) + 20 * exists_square_decomposition_of_quartic)) := by ring
    have mul_vec_eq_zero_of_det_ne_zero : (k * ν) * (24 * (2 * (h + 1) + 20 * exists_square_decomposition_of_quartic)) ≤ 1 * (24 * (2 * (h + 1) + 20 * exists_square_decomposition_of_quartic)) :=
      mul_le_mul_of_nonneg_right h_loc_19435 (by positivity)
    have determinant_product_equations_of_pos : k * exists_square_decomposition_of_quartic ≤ k * height_succ_le_pow_two := mul_le_mul_of_nonneg_left h_le_6721 matrix_comparison_of_local_data.le
    linarith
  have h2 : 1024 * h ≤ k * (1 + 3 * M + 3 * height_succ_le_pow_two) + 106 * (h + 1) + 1010 * height_succ_le_pow_two := by
    have : 1024 * h ≤ k * 1 + 2 * (k * R) + k * (3 * M) + k * height_succ_le_pow_two + k * Z := by linarith
    rw [h_loc_19227] at this
    linarith
  have hML : 1 ≤ M * height_succ_le_pow_two := by nlinarith
  have m1 : M ≤ M * height_succ_le_pow_two := le_mul_of_one_le_right (by linarith) h_le_5368
  have dot_product_singleton_words : height_succ_le_pow_two ≤ M * height_succ_le_pow_two := le_mul_of_one_le_left (by linarith) hM
  have h3 : k * (1 + 3 * M + 3 * height_succ_le_pow_two) ≤ k * (7 * (M * height_succ_le_pow_two)) := mul_le_mul_of_nonneg_left (by linarith) matrix_comparison_of_local_data.le
  have h4 : 1024 * (M * height_succ_le_pow_two) ≤ k * (M * height_succ_le_pow_two) := mul_le_mul_of_nonneg_right hk (by linarith)
  nlinarith

theorem error_pow_nine_le (k : ℕ) (hk : 1024 ≤ k) : 16 * (Core.valuation_intertwining_error_le k) ^ 9 ≤ k ^ shifted_commutator_sandwich_eq_zero := by
  unfold Core.valuation_intertwining_error_le shifted_commutator_sandwich_eq_zero
  rw [← pow_mul]
  calc 16 * k ^ (50000 ^ 11 * 9) ≤ k * k ^ (50000 ^ 11 * 9) := Nat.mul_le_mul_right _ (by omega)
    _ = k ^ (50000 ^ 11 * 9 + 1) := by rw [pow_succ]; ring
    _ ≤ k ^ 10 ^ 53 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem height_le_pow_mul (k : ℕ) (hk : 1024 ≤ k) (hj h height_succ_le_pow_two : ℝ) (h_le_5368 : 1 ≤ height_succ_le_pow_two)
    (h1 : hj ≤ 6 * h + Real.log 6912) (h2 : h + 1 ≤ k * (Core.valuation_intertwining_error_le k : ℝ) * height_succ_le_pow_two) :
    hj ≤ (k : ℝ) ^ shifted_commutator_sandwich_eq_zero * height_succ_le_pow_two := by
  have exh_100 : Real.log 6912 ≤ 9 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have e1 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have field_condition_of_matrix_valuation : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [field_condition_of_matrix_valuation]
    calc (6912 : ℝ) ≤ 2.7 ^ 9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) e1 9
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hM : (1 : ℝ) ≤ (Core.valuation_intertwining_error_le k : ℝ) := by
    have : 1 ≤ Core.valuation_intertwining_error_le k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  set M : ℝ := (Core.valuation_intertwining_error_le k : ℝ) with h_arg_5284
  have p0 : 1 ≤ k * M * height_succ_le_pow_two := by
    have : (1 : ℝ) ≤ k * M := by nlinarith
    nlinarith
  have p1 : hj ≤ 15 * (k * M * height_succ_le_pow_two) := by linarith
  have p2 : 15 * (k * M * height_succ_le_pow_two) ≤ k * (k * M * height_succ_le_pow_two) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have projection_eq_of_bracket_eq_zero : (k : ℝ) * (k * M) ≤ (k : ℝ) ^ shifted_commutator_sandwich_eq_zero := by
    have : k * (k * Core.valuation_intertwining_error_le k) ≤ k ^ shifted_commutator_sandwich_eq_zero := by
      unfold Core.valuation_intertwining_error_le shifted_commutator_sandwich_eq_zero
      calc k * (k * k ^ 50000 ^ 11) = k ^ (50000 ^ 11 + 2) := by ring
        _ ≤ k ^ 10 ^ 53 := Nat.pow_le_pow_right (by omega) (by norm_num)
    rw [h_arg_5284]
    exact_mod_cast this
  calc hj ≤ k * (k * M * height_succ_le_pow_two) := p1.trans p2
    _ = (k * (k * M)) * height_succ_le_pow_two := by ring
    _ ≤ (k : ℝ) ^ shifted_commutator_sandwich_eq_zero * height_succ_le_pow_two := mul_le_mul_of_nonneg_right projection_eq_of_bracket_eq_zero (by linarith)

theorem one_le_log_six_mul {N : ℕ} (hN : 0 < N) : 1 ≤ Real.log (6 * N) := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

end residue_matrix_condition_6.F.WeierstrassModel_1

namespace residue_matrix_condition_6.F

open residue_matrix_condition_6 residue_matrix_condition_6.F residue_matrix_condition_6.G NumberField IsDedekindDomain

theorem number_field_finset_condition : arithmetic_polynomial_condition_25 := by
  intro h_le_4490 h_ne_zero_861 A B hA hU K _ _ W _ N hS
  by_cases hN : N ≤ is_admissible_complex_vector A B (Module.finrank ℚ K) ^ shifted_commutator_sandwich_eq_zero
  · exact Or.inl hN
  · right
    rw [not_le] at hN
    obtain ⟨T, hT, hσ⟩ := hS
    have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    have hk := admissible_bound_ge_thousand_twenty_four hA B hd
    have h_le_1119 : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
    have h_loc_24702 : SmoothHomogeneousPresentation W N T := ⟨h_le_1119, hT, hσ⟩
    obtain ⟨fr⟩ := dedekind_weierstrass_condition_holds_5 K W
    have h1 := h_ne_zero_861 A B hA hU K W N T h_loc_24702 hN fr
    have hj := WeierstrassModel_1.j_invariant_eq_lambda fr
    have h2 := number_field_local_condition_holds_1 K (AlgebraicClosure K) (algebraMap K _) W.j
    have h3 := h_le_4490 (AlgebraicClosure K) fr.lam (WeierstrassModel_1.frame_lambda_ne_zero fr) (WeierstrassModel_1.frame_lambda_ne_one fr)
    rw [← hj, h2] at h3
    exact WeierstrassModel_1.height_le_pow_mul _ hk _ _ _ (WeierstrassModel_1.one_le_log_six_mul h_le_1119) h3 h1

theorem dedekind_weierstrass_condition_16 : weierstrass_reduction_hypothesis_1 := by
  intro h_le_5286 h_arg_12593 h_loc_12389 dimension_eq dimension_eq_1 A B hA hU K _ _ W _ N T h_loc_24702 hN fr
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hk := admissible_bound_ge_thousand_twenty_four hA B hd
  have h_le_1119 : 0 < N := h_loc_24702.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h_le_1119
  generalize h_arg_1200 : is_admissible_complex_vector A B (Module.finrank ℚ K) = k at *
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_5368 := WeierstrassModel_1.one_le_log_six_mul h_le_1119
  have hM : (1 : ℝ) ≤ (Core.valuation_intertwining_error_le k : ℝ) := by
    have : 1 ≤ Core.valuation_intertwining_error_le k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hH : fr.H = affineHeight_1 fr.lam + 1 := rfl
  have hh := NumberFieldExtension_2.affine_height_nonneg_2 fr.lam
  have hK0 : fr.frame_polynomial_map ≠ 0 := fun h => WeierstrassModel_1.frame_lambda_ne_zero fr (congrArg Subtype.val h)
  have hK1 : fr.frame_polynomial_map ≠ 1 := fun h => WeierstrassModel_1.frame_lambda_ne_one fr (congrArg Subtype.val h)
  let analytic_at_of_local_condition : rat_adjoin_element fr.frame_polynomial_map := ⟨fr.frame_polynomial_map, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have h_loc_19828 : analytic_at_of_local_condition ≠ 0 := fun h => hK0 (congrArg Subtype.val h)
  have hei_103 : analytic_at_of_local_condition ≠ 1 := fun h => hK1 (congrArg Subtype.val h)
  have hle_119 := hU (rat_adjoin_element fr.frame_polynomial_map) analytic_at_of_local_condition h_loc_19828 hei_103
  have log_height_linear_family : affineHeight_1 analytic_at_of_local_condition = affineHeight_1 fr.lam := by
    have a := number_field_local_condition_holds_1 (rat_adjoin_element fr.frame_polynomial_map) (preserves_product_and_polynomial W) (algebraMap (rat_adjoin_element fr.frame_polynomial_map) (preserves_product_and_polynomial W)) analytic_at_of_local_condition
    have b := number_field_local_condition_holds_1 (preserves_product_and_polynomial W) (AlgebraicClosure K) (algebraMap (preserves_product_and_polynomial W) (AlgebraicClosure K)) fr.frame_polynomial_map
    have a' : affineHeight_1 fr.frame_polynomial_map = affineHeight_1 analytic_at_of_local_condition := a
    have b' : affineHeight_1 fr.lam = affineHeight_1 fr.frame_polynomial_map := b
    exact (b'.trans a').symm
  rw [log_height_linear_family] at hle_119
  have form_nonneg_of_mem : 1 ≤ Module.finrank ℚ (rat_adjoin_element fr.frame_polynomial_map) := Module.finrank_pos
  have h_le_5497 : Module.finrank ℚ (rat_adjoin_element fr.frame_polynomial_map) ≤ Module.finrank ℚ (preserves_product_and_polynomial W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (rat_adjoin_element fr.frame_polynomial_map).val.toLinearMap) Subtype.val_injective
  have hd' := h_le_5286 K W
  have hfr := h_arg_12593 (rat_adjoin_element fr.frame_polynomial_map) (preserves_product_and_polynomial W) (algebraMap (rat_adjoin_element fr.frame_polynomial_map) (preserves_product_and_polynomial W)) analytic_at_of_local_condition h_loc_19828 hei_103
  have hr0 := (h_loc_12389 (rat_adjoin_element fr.frame_polynomial_map) analytic_at_of_local_condition h_loc_19828 hei_103).1
  have hR := (h_loc_12389 (preserves_product_and_polynomial W) fr.frame_polynomial_map hK0 hK1).1
  have h_loc_7286 := dimension_eq K W N T h_loc_24702 fr
  have h_loc_21666 := dimension_eq_1 K W N T h_loc_24702 fr k hk
  rw [hH] at h_loc_7286 h_loc_21666 ⊢
  have h_loc_12983 : (Module.finrank ℚ (rat_adjoin_element fr.frame_polynomial_map) : ℝ) * number_field_height_1 (rat_adjoin_element fr.frame_polynomial_map) analytic_at_of_local_condition ≤
      (Module.finrank ℚ (preserves_product_and_polynomial W) : ℝ) * number_field_height_1 (preserves_product_and_polynomial W) fr.frame_polynomial_map := hfr
  generalize Module.finrank ℚ (rat_adjoin_element fr.frame_polynomial_map) = n0 at *
  generalize Module.finrank ℚ (preserves_product_and_polynomial W) = d' at *
  generalize Module.finrank ℚ K = d at *
  have h_loc_4055 : (1 : ℝ) ≤ n0 := by exact_mod_cast form_nonneg_of_mem
  have h_loc_1497 : (n0 : ℝ) ≤ d' := by exact_mod_cast h_le_5497
  have h_loc_21113 : (d' : ℝ) ≤ 6 * d := by exact_mod_cast hd'
  rcases h_loc_21666 with h | h | h
  ·
    have : (1 : ℝ) ≤ (Core.valuation_intertwining_error_le k : ℝ) * Real.log (6 * N) := by nlinarith
    have h2 : (Core.valuation_intertwining_error_le k : ℝ) ≤ (Core.valuation_intertwining_error_le k : ℝ) * Real.log (6 * N) := le_mul_of_one_le_right (by linarith) h_le_5368
    nlinarith
  · exfalso
    have h1 := WeierstrassModel_1.error_pow_nine_le k hk
    have h2 : (16 * Core.valuation_intertwining_error_le k ^ 9 : ℕ) < N := lt_of_le_of_lt h1 hN
    have h3 : ((16 * Core.valuation_intertwining_error_le k ^ 9 : ℕ) : ℝ) < N := by exact_mod_cast h2
    push_cast at h3
    linarith
  · have h_le_1732 : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ (k : ℝ) / 1024 := by
      have c1 : (n0 : ℝ) ^ B ≤ (d' : ℝ) ^ B := pow_le_pow_left₀ (by linarith) h_loc_1497 B
      have c2 : (d' : ℝ) ^ (B + 4) ≤ (6 * (d : ℝ)) ^ (B + 4) := pow_le_pow_left₀ (by linarith) h_loc_21113 _
      have curve_point_vanishing_of_fiber_hypotheses : 1024 * A * (6 * (d : ℝ)) ^ (B + 4) ≤ k := by
        rw [← h_arg_1200]; exact Nat.le_ceil _
      have integer_ring_criterion_of_saturation : (0 : ℝ) ≤ (d' : ℝ) ^ 4 := by positivity
      have curve_point_bound_of_auxiliary_bounds : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ A * (d' : ℝ) ^ (B + 4) := by
        rw [pow_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c1 integer_ring_criterion_of_saturation) (by linarith)
      have valuation_extension_of_approximation : A * (d' : ℝ) ^ (B + 4) ≤ A * (6 * (d : ℝ)) ^ (B + 4) :=
        mul_le_mul_of_nonneg_left c2 (by linarith)
      linarith
    have h_loc_19435 : (k : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      have h_loc_13566 : (k : ℝ) ^ 6 ≤ N := by
        have : k ^ 6 ≤ N := le_of_lt (lt_of_le_of_lt
          (Nat.pow_le_pow_right (by omega) (by unfold shifted_commutator_sandwich_eq_zero; norm_num)) hN)
        exact_mod_cast this
      have h_loc_21313 : (k : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by
        calc (k : ℝ) = ((k : ℝ) ^ 6) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) h_loc_13566 (by norm_num)
      have hpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 6) := by positivity
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
      exact (div_le_one hpos).2 h_loc_21313
    have exc_100 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    have h_le_6721 : Real.log (2 * N) ≤ Real.log (6 * N) := Real.log_le_log (by linarith) (by linarith)
    have h_loc_8684 : number_field_height_1 (rat_adjoin_element fr.frame_polynomial_map) analytic_at_of_local_condition ≤ (d' : ℝ) * number_field_height_1 (preserves_product_and_polynomial W) fr.frame_polynomial_map := by nlinarith
    have key := WeierstrassModel_1.weierstrass_parameter_bound (A * (n0 : ℝ) ^ B) d' k (Core.valuation_intertwining_error_le k) ((N : ℝ) ^ (-(1 / 6 : ℝ)))
      (Real.log (2 * N)) (Real.log (6 * N)) (number_field_height_1 (preserves_product_and_polynomial W) fr.frame_polynomial_map) (number_field_height_1 (rat_adjoin_element fr.frame_polynomial_map) analytic_at_of_local_condition)
      (weierstrass_field_constant (rat_adjoin_element fr.frame_polynomial_map)) (affineHeight_1 fr.lam) (by positivity) (by linarith) h_le_1732 hk' hM (by positivity) h_loc_19435 exc_100 h_le_6721
      h_le_5368 hh hR h_loc_8684 h_loc_7286 h hle_119
    have : 0 ≤ affineHeight_1 fr.lam + 1 := by linarith
    linarith

theorem binary_cubic_value_of_forms : weierstrass_integrality_condition → G.dedekind_domain_hypothesis → G.dedekind_field_condition_51 → G.automorphic_forms_1 → binary_cubic_value_1 :=
  fun hd hf hr hj _ dimension_eq dimension_eq_1 => number_field_finset_condition hj (dedekind_weierstrass_condition_16 hd hf hr dimension_eq dimension_eq_1)

end residue_matrix_condition_6.F
