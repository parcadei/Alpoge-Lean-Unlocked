import P.AffineRelationSystem_M08893
import P.EvalAppendRenameRight_M50171
import P.EventuallyExistsRatCombination_M90324
import P.CommonModulusApproximation_M11284

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMeasures
variable [w_arith.Pri_100.Ari_100]
open MetricCone ModularMeasure_3
theorem _root_.w_arith.Pri_100.prime_power_vanishing_estimate (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (k k' : ℕ), 1 ≤ k →
        k < k' →
    CommonModulusApproximation_1 s ((p.1 : ℕ) ^ n) (s.hom_100 n C₀ k') (s.hom_100 n C₀ k) := by
  filter_upwards [w_arith.Pri_100.eventually_encoding_size_bounds_1 n (C₀ := C₀) (by omega),
    w_arith.Pri_100.eventually_pairing_and_power_bounds n (C₀ := C₀) (by omega),
    w_arith.Pri_100.eventually_le_scale 18 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with
    s lie_representation_subquotient ⟨_, _, base⟩ blo_104 p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.exists_valuation_adapted_coordinates n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.exists_valuation_adapted_coordinates n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have abs_entry_le_vanishing_bound : ∀ i, 1 ≤ i → s.exists_valuation_adapted_coordinates n C₀ ≤ s.hom_100 n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.two_le_homogeneous_vanishing_bound _ _ _, s.two_le_homogeneous_vanishing_bound _ _ _, fun X hX => (lie_representation_subquotient _ X (abs_entry_le_vanishing_bound k' (by omega)) hX).2 p,
    fun Y hY => (lie_representation_subquotient _ Y (abs_entry_le_vanishing_bound k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.hom_100 n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.hom_100, Sc.hom_100]
    push_cast
    have pow : (1 : ℝ) ≤ s.exists_valuation_adapted_coordinates n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ k * s.exists_valuation_adapted_coordinates n C₀ := by gcongr
      _ ≤ (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity)
        (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
end Ari_102.PrimeLocalAnalysis.ModularMeasures
