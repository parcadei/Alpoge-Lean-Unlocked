module
public import P.CharacteristicLocusCongruence_M91534
public import P.EvalAppendRenameRight_M50171
public import P.CharacteristicLocusCongruence_M61890
public import P.PrimePowerModulusComparison_M13212

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMeasure_3
variable [w_arith.Pri_100.Ari_100]
open MetricCone
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : w_arith.Pri_100.FiniteScaleParameters s n C₀ p)
  {T : Tow_100 W n s.lam (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)} {j : ℕ} (hj : j < n)
include h
omit [W.IsDense] in
theorem _root_.w_arith.Pri_100.prime_measure_comparison {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) : isi_100 (s.height_one_prime_weight • witt_lift_matrix_condition W E) ≤ s.lam * (w_arith.Pri_100.hom_200 s) := by
  rw [gauss_valuation_smul, h.finite_place_weight_eq_scale]
  refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' ?_ (by linarith [h.two_le_order])).2 h.eventually_lambda_pos.le
  rw [local_value_sq_eq hE.1, hE.H, ZMod.card]
  exact h.log_prime_pow_le_sq
include hj
omit [W.IsDense] in
theorem _root_.w_arith.Pri_100.prime_measure_scale_bound {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) : isi_100 (nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • T.G j E) ≤ 2 * s.lam * (w_arith.Pri_100.hom_200 s) := by
  rw [gauss_valuation_smul]
  refine mul_le_mul h.weight_pairing_le_twice_lambda.2 (abs_le_of_sq_le_sq' ?_ (by linarith [h.two_le_order])).2 (matrix_norm_nonneg _)
    (by linarith [h.eventually_lambda_pos])
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  rw [(T.norm_sq_and_integrability j hj.le E hE).1]
  nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) h.abs_entry_list_prod_le, h.scale_error_le_fourth_pow, h.two_le_order]
omit [W.IsDense] in
theorem _root_.w_arith.Pri_100.uniformization_norm_le {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) : isi_100 (T.q j E) ≤ 2 * s.lam * (w_arith.Pri_100.hom_200 s) := by
  refine (T.prime_measure_identity j hj E hE).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [h.eventually_lambda_pos]))
  exact Real.sqrt_le_iff.2 ⟨by linarith [h.two_le_order], by nlinarith [h.scale_error_le_fourth_pow, h.two_le_order]⟩
theorem _root_.w_arith.Pri_100.prime_modulus_measure_bound {q q' : ℕ} [NeZero q] [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J)
    (h_loc_3991 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hq' : 2 * (p : ℝ) ^ (n + 1) ≤ q') {δ ε : ℝ} {ρ : ℝ≥0} (hρ : 1 ≤ ρ)
    (hδ : 1 ≤ δ) (e₁ : 10 * (ρ * δ) ≤ ε) (e₂ : √(2 * (3 * ρ * s.lam * (w_arith.Pri_100.hom_200 s)) * (5 * (ρ * δ))) ≤ ε)
    (e₃ : √(s.lam ^ 2 / ρ) ≤ ε) {yo : (characteristic_locus → ZMod q) → W.M.F} {X : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'}
    (hS : HomogeneousMonomialCircuit T j δ yo) (hP : DirectionalOscillationBound T j δ (2 * q') yo) (hu : siegel_uniformization_1 (exi_114 X X')) {E₀ : characteristic_locus → ZMod (p ^ n)}
    (h_arg_7045 : siegel_uniformization_1 E₀) (h_arg_4110 : thi_100 (fun ω => E₀ ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X') ω) ≤ 2 * s.J⁻¹ ^ 5)
    (wed_100 : isi_100 (exi_148 (filtration_level_condition_bounded_filtration_map X' (ρ • yo X ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition W (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound X'))))) ≤ δ) :
    ∃ yh, AdjointInvariantProjector T j (5 * ε) yh ∧
      ∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound X') → dist (filtration_level_condition_bounded_filtration_map X' (ρ • yo X ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition W (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound X')))) (yh E) ≤ 5 * ε := by
  obtain ⟨h_loc_6993, -, iX⟩ := uniform_pair_iff.1 hu
  obtain ⟨det_102, determinant_product_equations_of_pos⟩ := h.equivariant_prime_family_bound 4
  obtain ⟨h_arg_1923, mul_vec_eq_zero_of_det_ne_zero⟩ := h.equivariant_prime_family_bound 3
  have h_loc_17569 : (1 : ℝ) ≤ ρ := hρ
  have h_loc_320 : δ ≤ ρ * δ := le_mul_of_one_le_left (by linarith) h_loc_17569
  have h_le_5827 : (ρ : ℝ) ≤ ρ * δ := le_mul_of_one_le_right ρ.coe_nonneg hδ
  have tan_101 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
  have hlt : 0 ≤ s.lam * (w_arith.Pri_100.hom_200 s) := mul_nonneg h.eventually_lambda_pos.le (by linarith [h.two_le_order])
  have hlt' : s.lam * (w_arith.Pri_100.hom_200 s) ≤ ρ * (s.lam * (w_arith.Pri_100.hom_200 s)) := le_mul_of_one_le_left hlt h_loc_17569
  have eqv : Eqv (padic_family_element s.height_one_prime_weight ρ yo : (characteristic_locus → ZMod (p ^ n)) → W.M.F) := padic_family_equiv s.height_one_prime_weight ρ hS.eqv
  have up := padic_family_equiv_smul hj hS.eqv hP (by linarith) s.height_one_prime_weight ρ
  obtain ⟨E₁, h_arg_13848, h_loc_1765, h_arg_5204⟩ := exists_independent_uniform_coupling (V := derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound X')) iX.symm (by analytic_polynomial_condition_holds_2) h_arg_7045
  replace h_arg_5204 := h_arg_5204.trans h_arg_4110
  have d₁ := w_arith.Pri_100.characteristic_locus_congruence hj h hS (ρ := ρ) hq hP (by linarith [h.prime_pow_le_succ]) (by linarith) h_loc_6993 h_arg_13848 h_loc_1765.symm
    (h_arg_5204.trans (by linarith))
  have hν : ∀ E : characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 E → isi_100 (exi_148 (padic_family_element s.height_one_prime_weight ρ yo E)) ≤ 5 * (ρ * δ) := fun E hE => by
    rw [kernel_projector_eq_of_uniformization eqv hE h_arg_13848]
    refine (projector_value_le_add_dist _ _).trans ((add_le_add wed_100 ((dist_comm _ _).trans_le d₁)).trans ?_)
    linarith
  have low := w_arith.Pri_100.uniformization_measure_estimate hj h hS h_loc_3991 hρ (D := 3 * ρ * s.lam * (w_arith.Pri_100.hom_200 s)) (fun E E' hE hle_121 => by
    refine (uniformization_weighted_bound _ _).trans ?_
    rw [gauss_valuation_smul]
    linarith [w_arith.Pri_100.prime_measure_comparison (W := W) h hle_121, mul_le_mul_of_nonneg_left (w_arith.Pri_100.uniformization_norm_le (T := T) h hj hE) ρ.coe_nonneg]) hν
  have high := high hj (T := T) eqv (c := ρ * nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam)
    (h.weight_pairing_le_twice_lambda.1.trans (by push_cast; exact le_mul_of_one_le_left (NNReal.coe_nonneg _) h_loc_17569)) up
    (fun E E' hE => by simpa only [mul_smul] using padic_family_distance_le hj hS.eqv hP (by linarith) s.height_one_prime_weight ρ hE)
    (D := 3 * ρ * s.lam * (w_arith.Pri_100.hom_200 s)) (fun E E' hE hle_121 => by
      refine (uniformization_weighted_bound _ _).trans ?_
      rw [mul_smul, gauss_valuation_smul ρ]
      linarith [show isi_100 (s.lam.toNNReal • witt_lift_matrix_condition W E) ≤ _ from w_arith.Pri_100.prime_measure_comparison h hE,
        mul_le_mul_of_nonneg_left (w_arith.Pri_100.prime_measure_scale_bound (T := T) h hj hle_121) ρ.coe_nonneg]) hν
  refine ⟨padic_family_element s.height_one_prime_weight ρ yo, ⟨eqv, fun E E' hE => (up E E' hE).trans (by linarith),
    fun E E' hE => (low E E' hE).trans (by linarith), fun E E' hE => (high E E' hE).trans (by linarith)⟩,
    fun E hE => ?_⟩
  have d₂ := mab_100 h.two_le_index h.log_card_prime_power_le eqv up h_arg_13848 hE.1
    ((measure_le_add_of_cover h_arg_5204 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  have := h.four_mul_radius_mul_lift_le_one (ϱ := s.height_one_prime_weight) (by rw [h.finite_place_weight_eq_scale]; linarith [h.eventually_lambda_pos])
  exact (dist_triangle _ _ _).trans ((add_le_add d₁ d₂).trans (by linarith))
end Ari_102.PrimeLocalAnalysis.ModularMeasure_3
