module

public import P.CharacteristicLocusCongruence_M91534

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMeasure_3
open MetricCone

theorem kernel_projector_eq_of_uniformization {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ : Type} [Fintype Γ]
    {x : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) {E E' : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) (hle_121 : siegel_uniformization_1 E') :
    exi_148 (x E) = exi_148 (x E') := by
  obtain ⟨g, hg⟩ := conj' hE.1 hle_121.1 (uniformizations_equivalent hE hle_121)
  subst hg
  rw [← hx g E hE]
  exact ((kernel_projector_smul g (x E)).1).symm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : FiniteScaleParameters s n C₀ p) {T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy} {j : ℕ} (hj : j < n)
include h

omit [W.IsDense] in
theorem prime_measure_comparison {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) : isi_100 (s.height_one_prime_weight • witt_lift_matrix_condition W E) ≤ s.lam * s.t := by
  have sq := local_value_sq_eq (W := W) hE.1
  rw [hE.H, ZMod.card] at sq
  rw [gauss_valuation_smul, h.finite_place_weight_eq_scale]
  nlinarith [matrix_norm_nonneg (witt_lift_matrix_condition W E), h.two_le_order, h.log_prime_pow_le_sq, h.eventually_lambda_pos]

include hj
omit [W.IsDense] in
theorem prime_measure_scale_bound {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    isi_100 (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • T.G j E) ≤ 2 * s.lam * s.t := by
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  have : isi_100 (T.G j E) ≤ s.t := by
    nlinarith [(T.norm_sq_and_integrability j hj.le E hE).1, matrix_norm_nonneg (T.G j E), h.scale_error_le_fourth_pow, h.two_le_order,
      mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) h.abs_entry_list_prod_le]
  rw [gauss_valuation_smul]
  exact mul_le_mul h.weight_pairing_le_twice_lambda.2 this (matrix_norm_nonneg _) (by linarith [h.eventually_lambda_pos])

omit [W.IsDense] in
theorem uniformization_norm_le {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) : isi_100 (T.q j E) ≤ 2 * s.lam * s.t := by
  refine (T.prime_measure_identity j hj E hE).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [h.eventually_lambda_pos]))
  exact Real.sqrt_le_iff.2 ⟨by linarith [h.two_le_order], by nlinarith [h.scale_error_le_fourth_pow, h.two_le_order]⟩

theorem prime_power_modulus_comparison {q q' : ℕ} [NeZero q] [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J)
    (h_loc_3991 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hq' : 2 * (p : ℝ) ^ (n + 1) ≤ q') {δ ε : ℝ} {ρ : ℝ≥0}
    (hρ : 1 ≤ ρ) (hδ : 1 ≤ δ) (e₁ : 10 * (ρ * δ) ≤ ε)
    (e₂ : √(2 * (3 * ρ * s.lam * s.t) * (5 * (ρ * δ))) ≤ ε) (e₃ : √(s.lam ^ 2 / ρ) ≤ ε)
    {yo : (characteristic_locus → ZMod q) → W.M.F} {X : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (hS : HomogeneousMonomialCircuit T j δ yo)
    (hP : DirectionalOscillationBound T j δ (2 * q') yo) (hu : siegel_uniformization_1 (exi_114 X X')) {E₀ : characteristic_locus → ZMod (p ^ n)}
    (h_arg_7045 : siegel_uniformization_1 E₀) (h_arg_4110 : thi_100 (fun ω => E₀ ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X') ω) ≤ 2 * s.J⁻¹ ^ 5)
    (wed_100 : isi_100 (exi_148 (filtration_level_condition_bounded_filtration_map X' (ρ • yo X ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition W (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound X'))))) ≤ δ) :
    ∃ yh, AdjointInvariantProjector T j (5 * ε) yh ∧
      ∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound X') →
        dist (filtration_level_condition_bounded_filtration_map X' (ρ • yo X ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition W (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound X')))) (yh E) ≤ 5 * ε := by
  obtain ⟨h_loc_6993, -, iX⟩ := uniform_pair_iff.1 hu
  have r1 : (1 : ℝ) ≤ ρ := hρ
  have h_loc_9892 : δ ≤ ρ * δ := by nlinarith
  have rr : (ρ : ℝ) ≤ ρ * δ := by nlinarith
  have lt : 0 ≤ s.lam * s.t := mul_nonneg h.eventually_lambda_pos.le (by linarith [h.two_le_order])
  have h_le_8579 : s.lam * s.t ≤ ρ * (s.lam * s.t) := by nlinarith
  have orthogonal_projection_differential_condition := h.equivariant_prime_family_bound 4
  have continuous_derivative_bound_3 := h.equivariant_prime_family_bound 3
  set y := filtration_level_condition_bounded_filtration_map X' (ρ • yo X ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition W (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound X')))
  set yh := (padic_family_element s.height_one_prime_weight ρ yo : (characteristic_locus → ZMod (p ^ n)) → W.M.F)
  have eqv : Eqv yh := padic_family_equiv s.height_one_prime_weight ρ hS.eqv
  have up := padic_family_equiv_smul hj hS.eqv hP (by linarith) s.height_one_prime_weight ρ
  obtain ⟨A, eval_det_mul_det_mem, iA, n746359⟩ := exists_independent_uniform_coupling (V := derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound X')) iX.symm (by analytic_polynomial_condition_holds_2) h_arg_7045
  have h_loc_550 := n746359.trans h_arg_4110
  have singleton_le_lift_box : dist y (yh A) ≤ ρ * (3 * δ + 1) :=
    characteristic_locus_congruence hj h hS hq hP (by linarith [h.prime_pow_le_succ]) (by linarith) h_loc_6993 eval_det_mul_det_mem iA.symm
      (h_loc_550.trans (by linarith))
  have hν : ∀ E, siegel_uniformization_1 E → isi_100 (exi_148 (yh E)) ≤ 5 * (ρ * δ) := fun E hE => by
    rw [kernel_projector_eq_of_uniformization eqv hE eval_det_mul_det_mem]
    have := (projector_value_le_add_dist _ _).trans (add_le_add wed_100 ((dist_comm _ _).trans_le singleton_le_lift_box))
    linarith
  have lo := low hj h hS h_loc_3991 hρ (D := 3 * ρ * s.lam * s.t) (fun E E' hE hle_121 => by
    have := mul_le_mul_of_nonneg_left (uniformization_norm_le (T := T) h hj hE) ρ.coe_nonneg
    have := prime_measure_comparison (W := W) h hle_121
    refine (uniformization_weighted_bound _ _).trans ?_
    rw [gauss_valuation_smul]; linarith) hν
  have hc : s.lam ≤ ((ρ * nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam : ℝ≥0) : ℝ) := by
    push_cast; nlinarith [h.weight_pairing_le_twice_lambda.1, h.eventually_lambda_pos]
  have hi := high hj (T := T) eqv hc up
    (fun E E' hE => by simpa only [mul_smul] using padic_family_distance_le hj hS.eqv hP (by linarith) s.height_one_prime_weight ρ hE)
    (D := 3 * ρ * s.lam * s.t) (fun E E' hE hle_121 => by
      have := mul_le_mul_of_nonneg_left (prime_measure_scale_bound (T := T) h hj hle_121) ρ.coe_nonneg
      have : isi_100 (s.lam.toNNReal • witt_lift_matrix_condition W E) ≤ s.lam * s.t := prime_measure_comparison h hE
      refine (uniformization_weighted_bound _ _).trans ?_
      rw [mul_smul, gauss_valuation_smul ρ]; linarith) hν
  refine ⟨yh, ⟨eqv, fun E E' hE => (up E E' hE).trans (by linarith),
    fun E E' hE => (lo E E' hE).trans (by linarith),
    fun E E' hE => (hi E E' hE).trans (by linarith)⟩, fun E hE => ?_⟩
  have sta_101 : thi_100 (fun ω => A ω ≠ E ω) ≤ _ := measure_le_add_of_cover h_loc_550 hE.2 fun ω h₁ h₂ =>
    not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)
  have lift_le_scaled_window := mab_100 h.two_le_index h.log_card_prime_power_le eqv up eval_det_mul_det_mem hE.1 (sta_101.trans (by linarith))
  have := h.four_mul_radius_mul_lift_le_one (ϱ := s.height_one_prime_weight) (by rw [h.finite_place_weight_eq_scale]; linarith [h.eventually_lambda_pos])
  linarith [dist_triangle y (yh A) (yh E)]

end Ari_102.PrimeLocalAnalysis.ModularMeasure_3
