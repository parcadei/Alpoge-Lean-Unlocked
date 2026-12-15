module

public import P.ExistsRationalIntertwinerOfWeightVanis_M91245
public import P.MatrixBoundsOfEntrywiseApprox_M31952
import P.ResidueDistanceBound_M18818

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Sc
export _root_.Ari_102.PrimeLocalAnalysis.Sc (eval_append_rename_right)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Sc
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (eventually_weighted_shift_le eventually_pos_and_antitone eventually_one_le_scaled_weight eventually_scale_bounds)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone ModularMeasures

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {Γ : Type} [W.IsDense]
theorem siegel_uniformization_comparison_2 [Fintype Γ] [AddCommGroup Γ] {δ τ : ℝ} {x : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x)
    {ϱ : ℝ≥0} (h : observable_family_close δ x fun E => ϱ • witt_lift_matrix_condition W E) {E E' : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) (hle_121 : siegel_uniformization_1 E')
    (hτ : thi_100 (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
  estimate_of_small_disagreement hx h hE hle_121 hτ h2

private theorem sqrt_le_prime_measure_bound (c : ℝ) (b : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ x : ℝ,
    x ≤ c * s.t * s.eval_append_rename_right (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ s.eval_append_rename_right b * s.lam := by
  filter_upwards [eventually_weighted_shift_le c 1 (2 * b), eventually_scale_bounds] with s h ⟨ht, hl, _⟩ x hx
  rw [pow_one] at h
  have sq : s.eval_append_rename_right b ^ 2 = s.eval_append_rename_right (2 * b) := by rw [Sc.eval_append_rename_right, Sc.eval_append_rename_right, ← pow_mul, mul_comm]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by unfold Sc.eval_append_rename_right; positivity) (by linarith), ?_⟩
  rw [mul_pow, sq]; exact hx.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))

theorem exists_uniform_box_bound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data,
    ∀ (p : TupleClosureAxioms C₀ s.J) (W : prime_measure_space_2 p.1) [W.IsDense] (T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy) (j : ℕ), j < n →
    ∀ B : Box (s.hom_100 n C₀ (ex n j + 1)) (s.hom_100 n C₀ (ex n j)), ∃ z : W.M.F, bou_100 (exi_114 B.X B.Y) z ∧
      (∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.Y) → dist z (s.height_one_prime_weight • witt_lift_matrix_condition W B.X ⊞₂ s.height_one_prime_weight • T.G j E) ≤ 1) ∧
      (isi_100 (exi_148 (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z)) ≤ s.eval_append_rename_right a * s.lam →
        HomogeneousMonomialCircuit T j (s.eval_append_rename_right a' * s.lam) (transport_along_observable B.box_residue (filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z)))) := by
  refine ⟨2 * a' + 1 + 1, ?_⟩
  filter_upwards [weight_pairing_measure_bound n C₀, eventually_scale_cutoff_bounds n h₀, eventually_seven_le_prime h₀, eventually_scale_bounds, sqrt_le_prime_measure_bound 6656 a', eventually_one_le_scaled_weight a',
    eventually_one_le_scaled_weight (2 * a' + 1 + 1)] with s ok sz hp ⟨ht, hl, _⟩ hs h1 h2 p W _ T j hj B
  have analytic_at_of_local_condition : 0 < s.lam := by linarith
  have t0 : 0 ≤ s.t := by linarith
  have shifted_commutator_sandwich_eq_zero : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, finite_of_separating_valuations, mab_100, sh⟩ :=
    valuation_coefficient_estimate (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (by omega))
  simp only [shifted_commutator_sandwich_eq_zero] at mab_100 sh
  refine ⟨z, finite_of_separating_valuations, fun E hE => (mab_100 E hE).trans (by norm_num), fun hπ => (sh _ hπ).mono ?_⟩
  have r := hs (256 * (20 * s.lam * s.t * (s.eval_append_rename_right (2 * a' + 1 + 1) * s.lam + 6 * (1 / 20))))
    (by nlinarith [mul_nonneg (mul_nonneg analytic_at_of_local_condition.le t0) (sub_nonneg.2 h2)])
  rw [Real.sqrt_mul (by norm_num), show (256 : ℝ) = 16 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)] at r
  linarith

theorem exists_box_vanishing_bound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data,
    ∀ (p : TupleClosureAxioms C₀ s.J) (W : prime_measure_space_2 p.1) [W.IsDense] (T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy) (j : ℕ), j < n →
    ∀ (B : Box (s.hom_100 n C₀ (ex n (j + 1) + 1)) (s.hom_100 n C₀ 1)) (δ : ℝ) (yh), AdjointInvariantProjector T j δ yh →
    ∃ z : W.M.F, bou_100 (exi_114 B.X B.Y) z ∧
      (∀ E₁ E₂, prime_power_residue_family_condition s E₁ (exists_uniform_adjoint_residual_bound B.X) → prime_power_residue_family_condition s E₂ (exists_uniform_adjoint_residual_bound B.Y) →
        dist z (yh E₁ ⊞₂ s.height_one_prime_weight • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.eval_append_rename_right a * s.lam → isi_100 (exi_148 (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z)) ≤ s.eval_append_rename_right a * s.lam →
        isi_100 (exi_148 (filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z))) ≤ s.eval_append_rename_right a * s.lam →
        ∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.box_residue) →
          dist (filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z)) (T.q j E) ≤ s.eval_append_rename_right a' * s.lam) := by
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * (a' + 1) + 1 + 1 := ⟨_, rfl⟩
  refine ⟨2 * b + 1 + 1, ?_⟩
  filter_upwards [weight_pairing_measure_bound n C₀, eventually_scale_cutoff_bounds n h₀, eventually_seven_le_prime h₀, eventually_scale_bounds, eventually_pos_and_antitone, eventually_weighted_shift_le 32 0 a',
    eventually_one_le_scaled_weight (a' + 1), eventually_one_le_scaled_weight (2 * b + 1 + 1), sqrt_le_prime_measure_bound 320 b,
    sqrt_le_prime_measure_bound (22 * (8 * √(n + 1) + 22)) (a' + 1)]
    with s ok sz hp ⟨ht, hl, _⟩ ⟨pos, anti, _⟩ h32 h1 hA hr hq p W _ T j hj B δ yh mid
  have analytic_at_of_local_condition : 0 < s.lam := by linarith
  have t0 : 0 ≤ s.t := by linarith
  have k : s.lam * (20 * s.lam)⁻¹ = 1 / 20 ∧ 2 * s.lam * (20 * s.lam)⁻¹ = 1 / 10 :=
    ⟨by field_simp, by field_simp; norm_num⟩
  obtain ⟨z, finite_of_separating_valuations, mab_100, last⟩ :=
    uniform_approximation_error_bound (ok p) (hp p) hj B (sz p 1 _ le_rfl (by unfold ex; omega)) mid
  simp only [k, pow_zero, mul_one, add_zero] at mab_100 last h32
  refine ⟨z, finite_of_separating_valuations, fun E₁ E₂ h₁ h₂ => (mab_100 E₁ E₂ h₁ h₂).trans (by linarith),
    fun hδ hπ hπ' E hE => ?_⟩
  have eA := mul_le_mul_of_nonneg_right (anti (by omega : b ≤ 2 * b + 1 + 1)) analytic_at_of_local_condition.le
  have eB := mul_le_mul_of_nonneg_right (anti (by omega : a' + 1 ≤ b)) analytic_at_of_local_condition.le
  have h_loc_21880 := mul_le_mul_of_nonneg_right h32 analytic_at_of_local_condition.le
  have period_function_space := mul_nonneg (pos b).le analytic_at_of_local_condition.le
  have extended_automorphy_subgroup : s.eval_append_rename_right b * s.lam ≤ s.t * s.lam :=
    mul_le_mul_of_nonneg_right ((anti b.zero_le).trans (by simp [Sc.eval_append_rename_right]; linarith)) analytic_at_of_local_condition.le
  rw [← hb] at hq
  set h_loc_9546 := s.eval_append_rename_right (2 * b + 1 + 1)
  set e := 4 * (h_loc_9546 * s.lam) + 4 * (1 / 20 : ℝ) with he
  have w := mul_le_mul_of_nonneg_left (show h_loc_9546 * s.lam + 3 * e ≤ 16 * (h_loc_9546 * s.lam) by linarith)
    (mul_nonneg analytic_at_of_local_condition.le t0)
  have r := hr (20 * s.lam * s.t * (h_loc_9546 * s.lam + 3 * e)) (by nlinarith)
  have key := last _ e (22 * (s.eval_append_rename_right b * s.lam)) (2 * s.lam * √(n + 1)) (by linarith) hπ hπ'
    (by linarith) le_rfl E hE
  have S0 : 0 ≤ s.lam * √(n + 1) := mul_nonneg analytic_at_of_local_condition.le (Real.sqrt_nonneg _)
  have q := hq (22 * (s.eval_append_rename_right b * s.lam) * (4 * (2 * s.lam * √(n + 1)) + 22 * (s.eval_append_rename_right b * s.lam)))
    (by nlinarith [mul_nonneg (mul_nonneg period_function_space S0) (show 0 ≤ s.t - 1 by linarith),
      mul_nonneg period_function_space (sub_nonneg.2 extended_automorphy_subgroup)])
  linarith

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
