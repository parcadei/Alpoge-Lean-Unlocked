module
public import P.AffineRelationSystem_M08893
public import P.AffineRelationSystem_M06503
public import P.TwoLeTwiceFloorExpAddOne_M36779
public import P.CommonModulusApproximation_M11284

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMeasures
variable [w_arith.ResidueBasisLifts.Ari_100]
open MetricCone ModularMeasure_3
section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
variable (h : CommonModulusApproximation_1 s m q q')
include h
end Box
theorem _root_.w_arith.ResidueBasisLifts.eventually_seven_le_prime {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ p : TupleClosureAxioms C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_le_scale 7 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with s blo_104 p
  exact_mod_cast (blo_104.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem _root_.w_arith.ResidueBasisLifts.weight_pairing_measure_bound (n C₀ : ℕ)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (n : ℝ)] [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C₀ : ℝ)] : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ p : TupleClosureAxioms C₀ s.J,
    AffineRelationSystem ((p.1 : ℕ) ^ n) s.lam s.weight_pairing_of_twisted_conjugacy (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ s.t := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_scale_bounds,
    w_arith.ResidueBasisLifts.eventually_bin_entropy_bound 1 (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eval_threshold_atom (n * (C₀ + 1)) (w_arith.ResidueBasisLifts.linear_bound_le_threshold n C₀),
    w_arith.ResidueBasisLifts.aeval_bind_of_aeval_eq 1 2 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_le_scale_parameter 80 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.eventually_le_scale 2 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with
    s ⟨ht, core_of_structural_hypotheses, h_le_2706⟩ exists_uniform_approximation_exponent hn hl h80 blo_104 p
  have h_loc_16021 : 0 < s.J := by linarith
  have hlo_200 : 0 < s.lam := by linarith
  have hp0 : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
  have lie_representation_mem_chart : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) :=
          Real.log_le_log hp0 (p.2.2.trans (by rw [pow_succ']; gcongr))
      _ = (C₀ + 1) * s.t := by rw [Real.log_pow, Sc.t]; push_cast; ring
  have exists_uniform_residue_bound : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.t ^ 2 := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    calc n * Real.log (p.1 : ℕ) ≤ n * ((C₀ + 1) * s.t) := by gcongr
      _ ≤ s.t ^ 2 := by nlinarith
  have inv : s.J⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have share : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨hlo_200.le, by unfold Sc.weight_pairing_of_twisted_conjugacy; positivity, ?_, ⟨?_, ?_⟩, Real.sqrt_le_iff.2 ⟨by linarith, exists_uniform_residue_bound⟩⟩
  · exact pow_le_one₀ (inv_nonneg.2 (by linarith [show Real.log s.J = s.t from rfl]))
      (inv_le_one_of_one_le₀ (by linarith [show Real.log s.J = s.t from rfl]))
  · exact share.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans inv)
  · have := exists_uniform_approximation_exponent _ _ (by positivity) share (exists_uniform_residue_bound.trans (by linarith))
    rw [Sc.inu_100, pow_one, pow_one, ← le_div_iff₀' hlo_200] at this
    calc _ ≤ 4 * (s.lam⁻¹ / s.lam) := by gcongr
      _ ≤ (20 * s.lam)⁻¹ := by field_simp; linarith
theorem _root_.w_arith.ResidueBasisLifts.prime_power_vanishing_estimate (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
    CommonModulusApproximation_1 s ((p.1 : ℕ) ^ n) (s.hom_100 n C₀ k') (s.hom_100 n C₀ k) := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_encoding_size_bounds_1 n (C₀ := C₀) (by omega),
    w_arith.ResidueBasisLifts.eventually_pairing_and_power_bounds n (C₀ := C₀) (by omega),
    w_arith.ResidueBasisLifts.eventually_le_scale 18 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with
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
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
end Ari_102.PrimeLocalAnalysis.ModularMeasures
