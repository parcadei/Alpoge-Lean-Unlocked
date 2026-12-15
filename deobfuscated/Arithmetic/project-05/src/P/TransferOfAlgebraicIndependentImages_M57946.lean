module

public import P.CoprimeSumHypotheses_M25581
public import P.ExLeExpMul_M88908
import P.NegMulErrorBound_M34694

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone

def Sc.transfer_of_algebraic_independent_images (s : Sc) (κ : ℕ) : ℕ := ⌈s.t ^ κ⌉₊

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ} (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem exists_arithmetic_family_constant (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ) : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.FinitePlacePairing n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.EquivariantPeriodMap j α) (z / 2 + s.FinitePlacePairing n C₀) ε₁ D₁ →
    siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (nat_floor_exp_half z)) ε₂ D₂ →
    s.transfer_of_algebraic_independent_images κ * (ε₁ + ε₂) ≤ √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.EquivariantPeriodMap j (α - 1 / s.transfer_of_algebraic_independent_images κ)) z
      (ε₁ + ε₂ + 2 * s.weight_pairing_of_twisted_conjugacy * √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) / s.transfer_of_algebraic_independent_images κ + s.eval_append_rename_right (κ + 5))
      (D₁ + D₂ + s.finsum_over_fiber_eq_base_add_ite * Real.log (nat_floor_exp_half z) + s.lam ^ C') := by
  obtain ⟨C', h⟩ := polynomial_point_condition.exists_auxiliary_constant (n := n) hA h₀ C₁ κ
  refine ⟨C', ?_⟩
  filter_upwards [h, polynomial_point_condition.ceil_pow_le_twice (κ := κ) (by omega)] with s h ⟨h₁, _, h₂⟩ 𝒮 j hj using h 𝒮 j (s.transfer_of_algebraic_independent_images κ) hj h₁ h₂
omit hA in
theorem eventually_residue_measure_estimate {j a c : ℕ} (hj : j ≤ n) (h : residue_measure_condition_2 d n C₀ j (a + 1) c) (hA : UniformBoxBounds d C) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data,
    ∀ (𝒮 : Inv_100 A n C₀ s) (z : ℝ), s.FinitePlacePairing n C₀ ≤ z → z ≤ 30 * s.FinitePlacePairing n C₀ →
    siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.G j) z (s.eval_append_rename_right a) (s.lam ^ c) := by
  filter_upwards [h, polynomial_point_condition.eventually_siegel_family_estimate (n := n) hA h₀, locus_weight_bound.lie_representation_subquotient n (C₀ := C₀) (by omega),
    eventually_pairing_and_power_bounds n (C₀ := C₀) (by omega), eventually_weighted_shift_le 2 0 a, eventually_scale_multiple_le 1 (a + 1), eventually_pos_and_antitone, eval_threshold_atom 1, eventually_le_scale 1]
    with s h trace_bound_of_entry_bounds lie_representation_subquotient ⟨hΔ, _, hbase⟩ torsion_points_modular_matrix_property hti ⟨pos, _⟩ ht blo_104 𝒮 z hz hz'
  have hL := exp_satisfies_measure_bound (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.exists_valuation_adapted_coordinates n C₀ := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := C₀) blo_104])) (one_le_pow₀ blo_104)) hbase
  have size : Real.exp z ≤ s.hom_100 n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.FinitePlacePairing n C₀) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.FinitePlacePairing, Real.exp_log (by linarith)]
      _ ≤ (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := h 𝒮 _ (lie_representation_subquotient z _ hz hL) fun ω => (sized_mono_1 (by linarith) 0 ω).trans size
  rw [pow_zero, mul_one] at torsion_points_modular_matrix_property
  exact trace_bound_of_entry_bounds 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.equivariant_filtration_of_le j hj).eqv, (𝒮 p).T.g_mono_of_inseparable_residue_comparison j hj⟩) hz hL hy hl
    (by linarith [pos (a + 1)]) (by linarith)
theorem modular_measure_estimate_step (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ,
    residue_measure_condition_2 d n C₀ (j + 1) a c → modular_measure_estimate d n C₀ C₁ j a c → modular_measure_estimate d n C₀ C₁ (j + 1) a' C' := by
  refine ⟨a' + 3 + 6, fun c => ?_⟩
  obtain ⟨c', h_loc_1644⟩ := exists_arithmetic_family_constant (n := n) hA h₀ C₁ (κ := a' + 3) (by omega)
  obtain ⟨M, hM⟩ := polynomial_point_condition.exists_residue_lift_scale n h₀ C₁ c c'
  refine ⟨M + 1, fun adj_101 hT => ?_⟩
  filter_upwards [h_loc_1644, hM, hT, eventually_residue_measure_estimate h₀ hj adj_101 hA, polynomial_point_condition.scale_le_geometric_power C₁, polynomial_point_condition.ceil_pow_le_twice (κ := a' + 3) (by omega),
    polynomial_point_condition.coefficient_error_le_sqrt (Nat.zero_lt_of_lt hj) (a' + 3), polynomial_point_condition.prime_measure_error_bounds a', polynomial_point_condition.eventually_scaled_lower_bound, polynomial_point_condition.eventually_number_field_approximation, eventually_pos_and_antitone,
    eventually_pairing_and_power_bounds n (C₀ := C₀) (by omega), eventually_scale_bounds]
    with s h_loc_1644 ⟨hB, hM⟩ hT hbase h_loc_13610 ⟨_, hk, hk'⟩ exists_square_parameter_configuration product_index_transfer ⟨σ, _⟩ hw ⟨pos, _⟩ ⟨hΔ, _⟩ ⟨ht, core_of_structural_hypotheses, _⟩ 𝒮 z hz hzJ
  change 0 ≤ s.finsum_over_fiber_eq_base_add_ite at σ
  change s.t ^ (a' + 3) ≤ s.transfer_of_algebraic_independent_images (a' + 3) at hk
  change (s.transfer_of_algebraic_independent_images (a' + 3) : ℝ) ≤ _ at hk'
  set k : ℝ := (s.transfer_of_algebraic_independent_images (a' + 3) : ℝ)
  have hk₀ : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hN : ∀ r ≤ ⌊5 * s.t⌋₊, (r : ℝ) ≤ 5 * s.t := fun r hr =>
    (Nat.cast_le.2 hr).trans (Nat.floor_le (by linarith))
  have ten_101 : ∀ m, 0 ≤ s.lam ^ m := fun m => pow_nonneg (by linarith) m
  have hn : 0 ≤ s.finsum_over_fiber_eq_base_add_ite * (n * (s.FinitePlacePairing n C₀ + 1)) := mul_nonneg σ (mul_nonneg n.cast_nonneg (by linarith))
  have unit : 0 ≤ s.eval_append_rename_right (a' + 3 + 6) + 2 * s.weight_pairing_of_twisted_conjugacy * √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) / k + s.eval_append_rename_right (a' + 3 + 5) := by
    have := hw.pos
    have := pos (a' + 3 + 6)
    have := pos (a' + 3 + 5)
    positivity
  let P : ℕ → ℝ → ℝ → Prop := fun r α z => siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.EquivariantPeriodMap j α) z (polynomial_point_condition.neg_mul_error_bound s (a' + 3) k r)
    (s.finsum_over_fiber_eq_base_add_ite * (j + 1) * z + (r + 1) * s.lam ^ M)
  have base : ∀ r z, 10 * s.FinitePlacePairing n C₀ ≤ z → z ≤ 30 * s.FinitePlacePairing n C₀ → P r 1 z := fun r z h₁ h₂ => by
    simp only [P, polynomial_point_condition.period_map_at_one]
    refine polynomial_point_condition.siegel_estimate_mono (hbase 𝒮 z (by linarith) h₂) (le_add_of_nonneg_right (by positivity)) ?_
    have : 0 ≤ s.finsum_over_fiber_eq_base_add_ite * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
    linarith [ten_101 c', mul_nonneg r.cast_nonneg (ten_101 M)]
  have step : ∀ r < ⌊5 * s.t⌋₊, ∀ α z, 30 * s.FinitePlacePairing n C₀ ≤ z → z ≤ C₁ * s.J → 1 - r * (1 / k) ≤ α → α ≤ 1 →
      P r α (z / 2 + s.FinitePlacePairing n C₀) → P (r + 1) (α - 1 / k) z := fun r hr α z h₁ h₂ a₁ a₂ H => by
    have hr' := hN r hr.le
    obtain ⟨-, q₁, q₂⟩ := polynomial_point_condition.scale_index_log_bounds (show 0 ≤ z by linarith)
    have q₀ : 0 ≤ Real.log (nat_floor_exp_half z) := Real.log_natCast_nonneg _
    have mat_110 := (product_index_transfer k r hk r.cast_nonneg hr').1
    have h_loc_679 := (hM j (z - Real.log (nat_floor_exp_half z)) 0 (by linarith) (by linarith) (by linarith) (by linarith)).2
    refine polynomial_point_condition.siegel_estimate_mono (h_loc_1644 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) a₂ H
      (hT 𝒮 _ (by linarith) (by linarith)) (exists_square_parameter_configuration k r hk₀ hk' hr')
      (hM _ _ r hj' (by linarith) (by linarith) hr').2 (by linarith [ten_101 c'])) (le_of_eq ?_) ?_
    · simp only [polynomial_point_condition.neg_mul_error_bound, Nat.cast_succ]
      ring
    · have := mul_le_mul_of_nonneg_left (polynomial_point_condition.halving_error_bound (Δ := s.FinitePlacePairing n C₀) j.cast_nonneg hj'
        (by linarith) q₁ q₂) σ
      push_cast
      linarith
  obtain ⟨α, hα, hα', H⟩ := polynomial_point_condition.halving_induction (by linarith) (by positivity) base step _ le_rfl z hz hzJ
    (hzJ.trans (h_loc_13610.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  intro L hL
  obtain ⟨y, hy, hl⟩ := H L hL
  obtain ⟨mat_110, fin⟩ := product_index_transfer k _ hk (Nat.cast_nonneg _) (hN _ le_rfl)
  have hw₀ : 0 ≤ ⌊5 * s.t⌋₊ * (1 / k) * √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) := by positivity
  refine ⟨y, hy.mono le_rfl ?_, hol_101.mono hl (by linarith) fun p hp E hE => ?_⟩
  · push_cast
    linarith [(hM 0 z _ n.cast_nonneg (by linarith) hzJ (hN _ le_rfl)).1]
  · have e := polynomial_point_condition.distance_to_next_period (𝒮 p).T hj ⟨by linarith, hα'⟩ hE.1
    rw [← (𝒮 p).dist_embedding_eq] at e
    refine (dist_triangle _ _ _).trans ((add_le_add (hp E hE) e.le).trans (le_trans ?_ fin))
    gcongr
    linarith
set_option linter.unusedSectionVars false in
theorem modular_measure_estimate_zero (C₁ : ℝ) (a : ℕ) : modular_measure_estimate d n C₀ C₁ 0 a 0 := by
  filter_upwards [eventually_pos_and_antitone, eval_threshold_atom 0] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.exists_bounded_local_ideal_expansion hA).mono (by linarith) (by simp), hol_101.pri_100 (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.residue_sum_zero_index E hE.1, EquivariantResidueModel.relation_at_zero]
  exact ((residue_map_preserves_invariants p.1 0).2.trans prime_local_map_zero).trans_le (pos a).le

end Ari_102.PrimeLocalAnalysis
