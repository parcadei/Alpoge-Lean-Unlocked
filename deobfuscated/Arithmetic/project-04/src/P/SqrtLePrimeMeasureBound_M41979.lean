module
public import P.ExistsRationalIntertwinerOfWeightVanis_M45816
public import P.MatrixBoundsOfEntrywiseApprox_M75951
import P.ResidueDistanceBound_M87672
public import P.EvalAppendRenameRight_M50171
public import P.ResidueDistanceBound_M56008
public import P.SqrtLePrimeMeasureBound_M37473

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
variable [w_arith.Pri_100.Ari_100]
open MetricCone ModularMeasures
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {Γ : Type} [W.IsDense]
private theorem _root_.w_arith.Pri_100.sqrt_le_prime_measure_bound (c : ℝ) (b : ℕ)
    (hT : c ≤ w_arith.Pri_100.Ari_100.T) : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ x : ℝ,
    x ≤ c * (w_arith.Pri_100.hom_200 s) * (w_arith.Pri_100.eval_append_rename_right s) (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ (w_arith.Pri_100.eval_append_rename_right s) b * s.lam := by
  filter_upwards [w_arith.Pri_100.eventually_weighted_shift_le c 1 (2 * b) hT,
    w_arith.Pri_100.eventually_pos_and_antitone,
    w_arith.Pri_100.eventually_le_scale_parameter 0 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s h ⟨pos, _⟩ hl x hx
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (pos b).le hl, hx.trans ?_⟩
  rw [mul_pow, show (w_arith.Pri_100.eval_append_rename_right s) b ^ 2 = (w_arith.Pri_100.eval_append_rename_right s) (2 * b) from (pow_mul' _ 2 b).symm]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using h) (sq_nonneg _)
theorem _root_.w_arith.Pri_100.exists_uniform_box_bound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] (h_ne_zero_218 : 2 * a' + 5 ≤ w_arith.Pri_100.Ari_100.al) : ∃ a : ℕ, a = 2 * a' + 4 ∧ (∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J)
    (W : prime_measure_space_2 p.1) [W.IsDense] (T : Tow_100 W n s.lam (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) (j : ℕ), j < n →
    ∀ B : Box (s.hom_100 n C₀ (ex n j + 1)) (s.hom_100 n C₀ (ex n j)), ∃ z : W.M.F, bou_100 (exi_114 B.X B.Y) z ∧
      (∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.Y) → dist z (s.height_one_prime_weight • witt_lift_matrix_condition W B.X ⊞₂ s.height_one_prime_weight • T.G j E) ≤ 1) ∧
      (isi_100 (exi_148 (differential_coefficient_eval (nonnegative_scale_1 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam) B z)) ≤ (w_arith.Pri_100.eval_append_rename_right s) a * s.lam →
        HomogeneousMonomialCircuit T j ((w_arith.Pri_100.eval_append_rename_right s) a' * s.lam) (transport_along_observable B.box_residue (filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval (nonnegative_scale_1 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam) B z))))) := by
  refine ⟨2 * (a' + 1) + 1 + 1, by omega, ?_⟩
  filter_upwards [w_arith.Pri_100.eventually_seven_le_prime h₀,
    w_arith.Pri_100.weight_pairing_measure_bound n C₀,
    w_arith.Pri_100.prime_power_vanishing_estimate n h₀,
    w_arith.Pri_100.eventually_scale_bounds,
    w_arith.Pri_100.sqrt_le_prime_measure_bound 40 (a' + 1) (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_weighted_shift_le 3 0 a' (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_one_le_scaled_weight (a' + 1) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_one_le_scaled_weight (2 * (a' + 1) + 1 + 1) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))] with s hp ok sz ⟨ht, core_of_structural_hypotheses, _⟩ root last one one' p W _ T j hj B
  clear h_ne_zero_218
  have hl : 0 < s.lam := by linarith
  have submodule_dimension_bound_of_span : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, finite_of_separating_valuations, mab_100, main⟩ := w_arith.Pri_100.valuation_coefficient_estimate (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (lt_add_one _))
  rw [submodule_dimension_bound_of_span] at mab_100 main
  refine ⟨z, finite_of_separating_valuations, fun E hE => (mab_100 E hE).trans (by norm_num), fun hπ => (main _ hπ).mono ?_⟩
  have := root (20 * s.lam * (w_arith.Pri_100.hom_200 s) * ((w_arith.Pri_100.eval_append_rename_right s) (2 * (a' + 1) + 1 + 1) * s.lam + 6 * (1 / 20)))
    (by nlinarith [mul_pos hl (by linarith : 0 < (w_arith.Pri_100.hom_200 s))])
  have := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at this
  linarith
theorem _root_.w_arith.Pri_100.exists_box_vanishing_bound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] (h_ne_zero_218 : 4 * a' + 11 ≤ w_arith.Pri_100.Ari_100.al) : ∃ a : ℕ, a = 4 * a' + 10 ∧ (∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J)
    (W : prime_measure_space_2 p.1) [W.IsDense] (T : Tow_100 W n s.lam (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) (j : ℕ), j < n →
    ∀ (B : Box (s.hom_100 n C₀ (ex n (j + 1) + 1)) (s.hom_100 n C₀ 1)) (δ : ℝ) (yh), AdjointInvariantProjector T j δ yh →
    ∃ z : W.M.F, bou_100 (exi_114 B.X B.Y) z ∧
      (∀ E₁ E₂, prime_power_residue_family_condition s E₁ (exists_uniform_adjoint_residual_bound B.X) → prime_power_residue_family_condition s E₂ (exists_uniform_adjoint_residual_bound B.Y) → dist z (yh E₁ ⊞₂ s.height_one_prime_weight • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ (w_arith.Pri_100.eval_append_rename_right s) a * s.lam → isi_100 (exi_148 (differential_coefficient_eval (nonnegative_scale_1 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam) B z)) ≤ (w_arith.Pri_100.eval_append_rename_right s) a * s.lam →
        isi_100 (exi_148 (filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval (nonnegative_scale_1 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam) B z))) ≤ (w_arith.Pri_100.eval_append_rename_right s) a * s.lam →
        ∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.box_residue) → dist (filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval (nonnegative_scale_1 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam) B z)) (T.q j E) ≤ (w_arith.Pri_100.eval_append_rename_right s) a' * s.lam)) := by
  set c := a' + 1
  set b := 2 * c + 1 + 1
  refine ⟨2 * b + 1 + 1, by omega, ?_⟩
  filter_upwards [w_arith.Pri_100.eventually_seven_le_prime h₀,
    w_arith.Pri_100.weight_pairing_measure_bound n C₀,
    w_arith.Pri_100.prime_power_vanishing_estimate n h₀,
    w_arith.Pri_100.eventually_scale_bounds,
    w_arith.Pri_100.sqrt_le_prime_measure_bound 320 b (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.sqrt_le_prime_measure_bound 572 c (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_weighted_shift_le 17 0 a' (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_one_le_scaled_weight (2 * b + 1 + 1) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_pos_and_antitone,
    w_arith.Pri_100.eval_threshold_atom (2 * √(n + 1)) (w_arith.Pri_100.two_mul_sqrt_le_threshold n)] with
    s hp ok sz ⟨ht, core_of_structural_hypotheses, _⟩ root frame_root_cubic_eq_zero last one ⟨_, anti, _⟩ hn p W _ T j hj B δ yh mid
  clear h_ne_zero_218
  have hl : 0 < s.lam := by linarith
  have submodule_dimension_bound_of_span : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, finite_of_separating_valuations, mab_100, main⟩ := w_arith.Pri_100.uniform_approximation_error_bound (ok p) (hp p) hj B (sz p _ _ le_rfl (by unfold ex; omega)) mid
  simp only [mul_assoc 2 s.lam, submodule_dimension_bound_of_span] at mab_100 main
  refine ⟨z, finite_of_separating_valuations, fun E₁ E₂ h₁ h₂ => (mab_100 E₁ E₂ h₁ h₂).trans (by norm_num), fun hδ hπ hπ' E hE => ?_⟩
  set x := (w_arith.Pri_100.eval_append_rename_right s) (2 * b + 1 + 1) * s.lam with hx
  have binary_component : x ≤ (w_arith.Pri_100.eval_append_rename_right s) b * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have derivation_expansion_with_integral_remainder : (w_arith.Pri_100.eval_append_rename_right s) b * s.lam ≤ (w_arith.Pri_100.eval_append_rename_right s) c * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have matrix_condition_of_principal_part : (w_arith.Pri_100.eval_append_rename_right s) b * s.lam ≤ s.lam * (w_arith.Pri_100.hom_200 s) := by
    have : (w_arith.Pri_100.eval_append_rename_right s) b ≤ 1 := anti (Nat.zero_le b) |>.trans_eq (pow_zero _)
    nlinarith
  have r₁ := root (20 * s.lam * (w_arith.Pri_100.hom_200 s) * (x + 3 * (5 * x))) (le_of_eq (by rw [hx]; ring))
  have r₂ := frame_root_cubic_eq_zero (22 * ((w_arith.Pri_100.eval_append_rename_right s) b * s.lam) * (4 * (s.lam * (w_arith.Pri_100.hom_200 s)) + 22 * ((w_arith.Pri_100.eval_append_rename_right s) b * s.lam))) (by nlinarith)
  have := main x (5 * x) (22 * ((w_arith.Pri_100.eval_append_rename_right s) b * s.lam)) (s.lam * (w_arith.Pri_100.hom_200 s)) (by linarith) hπ hπ' (by linarith) (by nlinarith) E hE
  have h_loc_16613 := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at h_loc_16613
  linarith
end Ari_102.PrimeLocalAnalysis
