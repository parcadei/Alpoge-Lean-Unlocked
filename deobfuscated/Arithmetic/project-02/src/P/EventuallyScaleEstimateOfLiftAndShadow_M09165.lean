module
public import P.TendstoOfFlatValuationTransfer_M15198
public import P.BoxApproximationBound_M48670
public import P.AffineRelationSystem_M06503
public import P.EventuallyHomogeneousVanishingBound_M95445
public import P.EventuallyCountingScaleBounds_M94695
public import P.TendstoOfFlatValuationTransfer_M69479
public import P.CoprimeSumHypotheses_M25981
public import P.EventuallyArithmeticFamilyEstimate_M27083
public import P.EventuallyScaleEstimateOfLiftAndShadow_M65488

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
variable [w_arith.ResidueBasisLifts.Ari_100]
open MetricCone
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ} (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.w_arith.ResidueBasisLifts.eve_101
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) (j : ℕ), j < n → ∀ (B : modular_scale_family s n C₀ j) (G y : A.M.F)
    (R D D' ε ε' ς e : ℝ), SupportedRationalLift d 𝒮 B G ε' D' → RationalShadowApproximation d 𝒮 B y R D ε → TranslatedFrame B y G ς e →
    hol_101 (ε + ε' + ς) fun p => ∃ yo, HomogeneousMonomialCircuit (𝒮 p).T j (ε * s.lam) yo ∧
      EquivariantAnalyticProjection (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.hom_100 n C₀ (ex n j)) yo ∧
      dist (A.map_105 p.1 y) ((𝒮 p).exi_102 (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_counting_scale_bounds,
    w_arith.ResidueBasisLifts.adjoint_residual_estimate_1 n h₀] with s hs hat 𝒮 j hj B G y R D D' ε ε' ς e hG hy move
  refine ((hy.shadow.eve_100 hG.lift).eve_100 move).mono le_rfl ?_
  rintro p ⟨⟨⟨yo, sh, -, mab_100⟩, lift⟩, move⟩
  obtain ⟨E, hE⟩ := hat _ B.prime_exponent (one_le_exponent_1 n j) p
  have weight := mul_le_mul_of_nonneg_right hs.twisted_pairing_le (dist_nonneg.trans (lift E hE))
  exact ⟨yo, sh, (equivariant_residue_property (𝒮 p) (s.two_le_homogeneous_vanishing_bound n C₀ _) (s.two_le_homogeneous_vanishing_bound n C₀ _) B hj.le sh.eqv mab_100 lift move).mono
    (by linarith), mab_100⟩
include hA
theorem _root_.w_arith.ResidueBasisLifts.iterate (b : ℕ) (hb : 0 < b)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (n : ℝ)] [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C₀ : ℝ)] [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C : ℝ)] (h_ne_zero_218 : 9 * b + 18 ≤ w_arith.ResidueBasisLifts.Ari_100.al) : ∃ a : ℕ, a = 12 * b + 21 ∧ (∀ c : ℕ, 2 * c + 900 ≤ w_arith.ResidueBasisLifts.Ari_100.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) (j : ℕ),
    j < n → ∀ (B : modular_scale_family s n C₀ j) (G : A.M.F), SupportedRationalLift d 𝒮 B G (s.eval_append_rename_right a) (s.lam ^ c) →
    ∃ y, RationalShadowApproximation d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.eval_append_rename_right b) ∧ TranslatedFrame B y G (s.eval_append_rename_right b) (3 * (s.eval_append_rename_right b * s.lam) + 1))) := by
  obtain ⟨a₁, h_arg_5657, bounded_field_representation_one⟩ := w_arith.ResidueBasisLifts.tendsto_of_flat_valuation_transfer (n := n) hA h₀ (b + (2 * b + 3)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  obtain ⟨a₂, h_arg_1518, exists_square_parameter_configuration⟩ := w_arith.ResidueBasisLifts.exists_successor_arithmetic_bound (n := n) hA h₀ (b + (2 * b + 3)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨a₁ + a₂, by omega, fun c h_loc_7519 => ?_⟩
  obtain ⟨C₁, h_arg_767, bounded_field_representation_one⟩ := bounded_field_representation_one c (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  obtain ⟨C₂, h_arg_14646, exists_square_parameter_configuration⟩ := exists_square_parameter_configuration c (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [w_arith.ResidueBasisLifts.eventually_counting_scale_bounds,
    bounded_field_representation_one,
    exists_square_parameter_configuration,
    w_arith.ResidueBasisLifts.aeval_bind_of_aeval_eq 1 (2 * b + 3) (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_mul_pow_le_scale 1 (C₁ + C₂ + 2) (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))]
    with s hs bounded_field_representation_one exists_square_parameter_configuration homogeneous_pred blo_104 𝒮 j hj B G hG
  clear h_ne_zero_218 h_loc_7519 h_arg_5657 h_arg_1518 h_arg_767 h_arg_14646
  set ε := s.eval_append_rename_right (b + (2 * b + 3)) with hε
  have hl := hs.eventually_lambda_pos
  have ht := hs.t
  have hε0 : 0 < ε := hs.scale_function_pos _
  set M := ⌊2 * s.t ^ (2 * b + 2)⌋₊ + 1 with hM
  have ten_101 : 1 ≤ s.t ^ (2 * b + 2) := one_le_pow₀ (by linarith)
  have h_lt_571 : 2 * s.t ^ (2 * b + 2) < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one _
  have step_bound : (M : ℝ) ≤ s.t ^ (2 * b + 3) := by
    have := Nat.floor_le (a := 2 * s.t ^ (2 * b + 2)) (by linarith)
    rw [hM, pow_succ s.t (2 * b + 2)]
    push_cast
    nlinarith
  have absolute_value_extension_estimate : ∀ i < M, s.lam ^ 2 + i * (4 * s.lam * s.t) ≤ s.lam ^ 3 ∧
      s.lam ^ C₁ + i * s.lam ^ C₂ ≤ s.lam ^ (C₁ + C₂ + 2) ∧ (i + 1) * ε ≤ s.eval_append_rename_right b := by
    intro i hi
    have hi₁ : (i : ℝ) + 1 ≤ s.t ^ (2 * b + 3) := le_trans (by exact_mod_cast hi) step_bound
    have hi₂ : (i : ℝ) ≤ s.lam := by linarith
    refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right hi₁ hε0.le).trans_eq (hs.pow_mul_shift _ _)⟩
    · have h₁ : (i : ℝ) * (4 * s.lam * s.t) ≤ s.lam * (4 * s.lam * s.t) := by gcongr
      have h₂ : s.lam ^ 2 * (100 * s.t) ≤ s.lam ^ 2 * s.lam := by gcongr; nlinarith [hs.lam]
      linarith [hs.norm_pow_sub_pow_lt_one (show 2 < 3 by omega), hs.one_le_relation_prime_pow 3]
    · have h₁ : (i : ℝ) * s.lam ^ C₂ ≤ s.lam ^ (C₂ + 1) := by rw [pow_succ']; gcongr
      linarith [hs.abs_add_pow_le (show C₁ < C₁ + C₂ + 2 by omega)    (show C₂ + 1 < C₁ + C₂ + 2 by omega)]
  have sq : s.eval_append_rename_right b ^ 2 = s.eval_append_rename_right (2 * b) := by rw [Sc.eval_append_rename_right, Sc.eval_append_rename_right, ← pow_mul, mul_comm]
  refine (prime_power_window_iteration (M := M) (N := fun y => isi_100 y ^ 2) (N₀ := (s.t * s.lam) ^ 2)
    (κ := s.eval_append_rename_right (2 * b) * s.lam ^ 2 / 2)
    (St := fun i y => RationalShadowApproximation d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * s.t)) (s.lam ^ C₁ + i * s.lam ^ C₂) ((i + 1) * ε))
    (Num_100 := fun y => TranslatedFrame B y G (s.eval_append_rename_right b) (3 * (s.eval_append_rename_right b * s.lam) + 1))
    (by have := hs.scale_function_pos (2 * b); positivity) (fun _ => sq_nonneg _) ?_ ?_ ?_).elim
    fun i ⟨hi, y, hy, move⟩ => ⟨y, shadow_approximation_mono_1 hs hy (absolute_value_extension_estimate i hi).1 (absolute_value_extension_estimate i hi).2.1 (absolute_value_extension_estimate i hi).2.2, move⟩
  · have h₁ : s.t ^ (2 * b + 2) * s.eval_append_rename_right (2 * b) = s.t ^ 2 := by
      have := hs.pow_mul_shift (2 * b) 0
      rw [zero_add, Sc.eval_append_rename_right, Sc.eval_append_rename_right, pow_zero] at this
      rw [pow_add, mul_right_comm, Sc.eval_append_rename_right, this, one_mul]
    have h₂ := mul_lt_mul_of_pos_right h_lt_571 (half_pos (mul_pos (hs.scale_function_pos (2 * b)) (pow_pos hl 2)))
    refine lt_of_eq_of_lt ?_ h₂
    rw [mul_pow, ← h₁]
    ring
  · obtain ⟨y, hy, h_loc_6445⟩ := bounded_field_representation_one 𝒮 j hj B G (supported_rational_lift_mono hG (hs.weighted_valuation_bound (by omega)))
    exact ⟨y, by simpa using hy, pow_le_pow_left₀ (matrix_norm_nonneg _) h_loc_6445 2⟩
  · intro i hi y hy h_loc_6445
    obtain ⟨hR, hD, he⟩ := absolute_value_extension_estimate i hi
    have h_le_8256 : isi_100 y ≤ s.t * s.lam := (abs_le_of_sq_le_sq' h_loc_6445 (by positivity)).2
    obtain ⟨y', Ψ, hΨ, hy', h_loc_13151, move⟩ := exists_square_parameter_configuration 𝒮 j hj B G y _ _ _ (supported_rational_lift_mono hG (hs.weighted_valuation_bound (by omega))) hy hR
      (by linarith) (by linarith [hs.scaled_evaluation_le_one hb]) (by nlinarith)
    rcases le_or_gt Ψ ((s.eval_append_rename_right b * s.lam) ^ 2) with small | fil_101
    · have : √Ψ ≤ s.eval_append_rename_right b * s.lam := Real.sqrt_le_iff.2 ⟨(mul_pos (hs.scale_function_pos b) hl).le, small⟩
      exact .inl (hol_101.mono move (hs.weighted_valuation_bound (by omega)) fun _ hp => hp.trans (by linarith))
    · refine .inr ⟨y', shadow_approximation_mono_1 hs hy' ?_ ?_ ?_, ?_⟩
      iterate 3 exact le_of_eq (by push_cast; ring)
      rw [mul_pow, sq] at fil_101
      linarith [mul_le_mul_of_nonneg_right (hs.hundred_mul_le_of_lt (show 2 * b < b + (2 * b + 3) by omega)) (sq_nonneg s.lam),
        mul_pos hε0 (pow_pos hl 2)]
theorem _root_.w_arith.ResidueBasisLifts.exists_rescaled_parameter_bounds {j : ℕ} (hj : j < n) (a' : ℕ)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (n : ℝ)] [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C₀ : ℝ)] [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C : ℝ)] (h_ne_zero_218 : 9 * a' + 27 ≤ w_arith.ResidueBasisLifts.Ari_100.al) :
    ∃ a : ℕ, a = 13 * a' + 34 ∧ (∀ c : ℕ, 2 * c + 900 ≤ w_arith.ResidueBasisLifts.Ari_100.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (w_arith.ResidueBasisLifts.residue_measure_condition_2 d n C₀ j a c → w_arith.ResidueBasisLifts.LieFactorIsomorphism d n C₀ j a' C')) := by
  obtain ⟨a, h_arg_5657, exists_strip_exp_power⟩ := w_arith.ResidueBasisLifts.iterate (n := n) hA h₀ (a' + 1) a'.succ_pos (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨a + (a' + 1), by omega, fun c h_loc_7519 => ?_⟩
  obtain ⟨C', h_arg_1518, exists_strip_exp_power⟩ := exists_strip_exp_power c (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [w_arith.ResidueBasisLifts.eventually_counting_scale_bounds,
    w_arith.ResidueBasisLifts.eventually_exists_prime_measure_data (n := n) h₀ h,
    exists_strip_exp_power,
    w_arith.ResidueBasisLifts.eve_101 (d := d) (n := n) h₀,
    w_arith.ResidueBasisLifts.eventually_one_le_scaled_weight (a' + 1) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))]
    with s hs h_arg_8607 exists_strip_exp_power hper one 𝒮
  clear h_ne_zero_218 h_loc_7519 h_arg_5657 h_arg_1518
  obtain ⟨B, G, hG⟩ := h_arg_8607 𝒮
  obtain ⟨y, hy, move⟩ := exists_strip_exp_power 𝒮 j hj B G (supported_rational_lift_mono hG (hs.weighted_valuation_bound (by omega)))
  have small := mul_le_mul_of_nonneg_right (hs.hundred_mul_succ_le a') hs.eventually_lambda_pos.le
  refine ⟨B.prime_level, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ (supported_rational_lift_mono hG (hs.weighted_valuation_bound (show a' + 1 ≤ _ by omega)))
    hy move).mono (by linarith [hs.hundred_mul_succ_le a', hs.scale_function_pos (a' + 1)]) fun p ⟨yo, sh, hp, mab_100⟩ =>
      ⟨yo, sh.mono (by linarith), hp.mono (by linarith), mab_100.trans (by linarith)⟩⟩
end Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
