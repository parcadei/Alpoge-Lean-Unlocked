module

public import P.ExistsRationalIntertwinerOfWeightVanis_M45816
public import P.MatrixBoundsOfEntrywiseApprox_M75951
import P.ResidueDistanceBound_M87672

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone ModularMeasures

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {Γ : Type} [W.IsDense]
theorem siegel_uniformization_comparison_2 [Fintype Γ] [AddCommGroup Γ] {δ τ : ℝ} {x : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : observable_family_close δ x fun E => ϱ • witt_lift_matrix_condition W E) {E E' : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) (hle_121 : siegel_uniformization_1 E')
    (hτ : thi_100 (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
  estimate_of_small_disagreement hx h hE hle_121 hτ h2

private theorem sqrt_le_prime_measure_bound (c : ℝ) (b : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ x : ℝ,
    x ≤ c * s.t * s.eval_append_rename_right (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ s.eval_append_rename_right b * s.lam := by
  filter_upwards [eventually_weighted_shift_le c 1 (2 * b), eventually_pos_and_antitone, eventually_le_scale_parameter 0] with s h ⟨pos, _⟩ hl x hx
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (pos b).le hl, hx.trans ?_⟩
  rw [mul_pow, show s.eval_append_rename_right b ^ 2 = s.eval_append_rename_right (2 * b) from (pow_mul' _ 2 b).symm]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using h) (sq_nonneg _)

theorem exists_uniform_box_bound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J)
    (W : prime_measure_space_2 p.1) [W.IsDense] (T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy) (j : ℕ), j < n →
    ∀ B : Box (s.hom_100 n C₀ (ex n j + 1)) (s.hom_100 n C₀ (ex n j)), ∃ z : W.M.F, bou_100 (exi_114 B.X B.Y) z ∧
      (∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.Y) → dist z (s.height_one_prime_weight • witt_lift_matrix_condition W B.X ⊞₂ s.height_one_prime_weight • T.G j E) ≤ 1) ∧
      (isi_100 (exi_148 (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z)) ≤ s.eval_append_rename_right a * s.lam →
        HomogeneousMonomialCircuit T j (s.eval_append_rename_right a' * s.lam) (transport_along_observable B.box_residue (filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z)))) := by
  refine ⟨2 * (a' + 1) + 1 + 1, ?_⟩
  filter_upwards [eventually_seven_le_prime h₀, weight_pairing_measure_bound n C₀, eventually_scale_cutoff_bounds n h₀, eventually_scale_bounds, sqrt_le_prime_measure_bound 40 (a' + 1), eventually_weighted_shift_le 3 0 a',
    eventually_one_le_scaled_weight (a' + 1), eventually_one_le_scaled_weight (2 * (a' + 1) + 1 + 1)] with s hp ok sz ⟨ht, core_of_structural_hypotheses, _⟩ root last one one' p W _ T j hj B
  have hl : 0 < s.lam := by linarith
  have submodule_dimension_bound_of_span : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, finite_of_separating_valuations, mab_100, main⟩ := valuation_coefficient_estimate (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (lt_add_one _))
  rw [submodule_dimension_bound_of_span] at mab_100 main
  refine ⟨z, finite_of_separating_valuations, fun E hE => (mab_100 E hE).trans (by norm_num), fun hπ => (main _ hπ).mono ?_⟩
  have := root (20 * s.lam * s.t * (s.eval_append_rename_right (2 * (a' + 1) + 1 + 1) * s.lam + 6 * (1 / 20)))
    (by nlinarith [mul_pos hl (by linarith : 0 < s.t)])
  have := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at this
  linarith
theorem exists_box_vanishing_bound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J)
    (W : prime_measure_space_2 p.1) [W.IsDense] (T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy) (j : ℕ), j < n →
    ∀ (B : Box (s.hom_100 n C₀ (ex n (j + 1) + 1)) (s.hom_100 n C₀ 1)) (δ : ℝ) (yh), AdjointInvariantProjector T j δ yh →
    ∃ z : W.M.F, bou_100 (exi_114 B.X B.Y) z ∧
      (∀ E₁ E₂, prime_power_residue_family_condition s E₁ (exists_uniform_adjoint_residual_bound B.X) → prime_power_residue_family_condition s E₂ (exists_uniform_adjoint_residual_bound B.Y) → dist z (yh E₁ ⊞₂ s.height_one_prime_weight • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.eval_append_rename_right a * s.lam → isi_100 (exi_148 (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z)) ≤ s.eval_append_rename_right a * s.lam →
        isi_100 (exi_148 (filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z))) ≤ s.eval_append_rename_right a * s.lam →
        ∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.box_residue) → dist (filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z)) (T.q j E) ≤ s.eval_append_rename_right a' * s.lam) := by
  set c := a' + 1
  set b := 2 * c + 1 + 1
  refine ⟨2 * b + 1 + 1, ?_⟩
  filter_upwards [eventually_seven_le_prime h₀, weight_pairing_measure_bound n C₀, eventually_scale_cutoff_bounds n h₀, eventually_scale_bounds, sqrt_le_prime_measure_bound 320 b, sqrt_le_prime_measure_bound 572 c, eventually_weighted_shift_le 17 0 a',
    eventually_one_le_scaled_weight (2 * b + 1 + 1), eventually_pos_and_antitone, eval_threshold_atom (2 * √(n + 1))] with
    s hp ok sz ⟨ht, core_of_structural_hypotheses, _⟩ root frame_root_cubic_eq_zero last one ⟨_, anti, _⟩ hn p W _ T j hj B δ yh mid
  have hl : 0 < s.lam := by linarith
  have submodule_dimension_bound_of_span : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, finite_of_separating_valuations, mab_100, main⟩ := uniform_approximation_error_bound (ok p) (hp p) hj B (sz p _ _ le_rfl (by unfold ex; omega)) mid
  simp only [mul_assoc 2 s.lam, submodule_dimension_bound_of_span] at mab_100 main
  refine ⟨z, finite_of_separating_valuations, fun E₁ E₂ h₁ h₂ => (mab_100 E₁ E₂ h₁ h₂).trans (by norm_num), fun hδ hπ hπ' E hE => ?_⟩
  set x := s.eval_append_rename_right (2 * b + 1 + 1) * s.lam with hx
  have binary_component : x ≤ s.eval_append_rename_right b * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have derivation_expansion_with_integral_remainder : s.eval_append_rename_right b * s.lam ≤ s.eval_append_rename_right c * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have matrix_condition_of_principal_part : s.eval_append_rename_right b * s.lam ≤ s.lam * s.t := by
    have : s.eval_append_rename_right b ≤ 1 := anti (Nat.zero_le b) |>.trans_eq (pow_zero _)
    nlinarith
  have r₁ := root (20 * s.lam * s.t * (x + 3 * (5 * x))) (le_of_eq (by rw [hx]; ring))
  have r₂ := frame_root_cubic_eq_zero (22 * (s.eval_append_rename_right b * s.lam) * (4 * (s.lam * s.t) + 22 * (s.eval_append_rename_right b * s.lam))) (by nlinarith)
  have := main x (5 * x) (22 * (s.eval_append_rename_right b * s.lam)) (s.lam * s.t) (by linarith) hπ hπ' (by linarith) (by nlinarith) E hE
  have h_loc_16613 := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at h_loc_16613
  linarith

end Ari_102.PrimeLocalAnalysis
