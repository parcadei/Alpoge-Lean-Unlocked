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
theorem exists_arithmetic_family_constant (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ) : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data,
    ∀ (𝒮 : Inv_100 A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.FinitePlacePairing n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.EquivariantPeriodMap j α) (z / 2 + s.FinitePlacePairing n C₀) ε₁ D₁ →
    siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (nat_floor_exp_half z)) ε₂ D₂ →
    s.transfer_of_algebraic_independent_images κ * (ε₁ + ε₂) ≤ √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 →
    D₂ ≤ s.J ^ 2 / 2 →
    siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.EquivariantPeriodMap j (α - 1 / s.transfer_of_algebraic_independent_images κ)) z
      (ε₁ + ε₂ + 2 * s.weight_pairing_of_twisted_conjugacy * √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) / s.transfer_of_algebraic_independent_images κ + s.eval_append_rename_right (κ + 5))
      (D₁ + D₂ + s.finsum_over_fiber_eq_base_add_ite * Real.log (nat_floor_exp_half z) + s.lam ^ C') := by
  obtain ⟨C', hd⟩ := polynomial_point_condition.exists_auxiliary_constant (n := n) hA h₀ C₁ κ
  refine ⟨C', ?_⟩
  filter_upwards [hd, polynomial_point_condition.ceil_pow_le_twice (κ := κ) (by omega)] with s hd ⟨h5, _, h2⟩ 𝒮 j hj
  exact hd 𝒮 j (s.transfer_of_algebraic_independent_images κ) hj h5 h2

omit hA in
theorem eventually_residue_measure_estimate {j a c : ℕ} (hj : j ≤ n) (h : residue_measure_condition_2 d n C₀ j (a + 1) c)
    (hA : UniformBoxBounds d C) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data,
    ∀ (𝒮 : Inv_100 A n C₀ s) (z : ℝ), s.FinitePlacePairing n C₀ ≤ z → z ≤ 30 * s.FinitePlacePairing n C₀ →
    siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.G j) z (s.eval_append_rename_right a) (s.lam ^ c) := by
  filter_upwards [h, polynomial_point_condition.eventually_siegel_family_estimate (n := n) hA h₀, locus_weight_bound.lie_representation_subquotient n (C₀ := C₀) (by omega),
    eventually_pairing_and_power_bounds n (C₀ := C₀) (by omega), eventually_weighted_shift_le 2 0 a, eventually_scale_multiple_le 1 (a + 1), eventually_pos_and_antitone, eventually_le_scale 1, eval_threshold_atom 0]
    with s h tr lie_representation_subquotient ⟨hΔ, _, _⟩ h2 hti ⟨_, anti, _⟩ blo_104 ht 𝒮 z hz hz'
  have hz₀ : 0 ≤ z := by linarith
  have hb : (1 : ℝ) ≤ s.exists_valuation_adapted_coordinates n C₀ := (one_le_pow₀ blo_104).trans (Nat.le_ceil _)
  have log_height_le_of_size_bound : Real.exp z ≤ s.hom_100 n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp (30 * s.FinitePlacePairing n C₀) := Real.exp_le_exp.2 hz'
      _ = Real.exp (s.FinitePlacePairing n C₀) ^ 30 := by rw [← Real.exp_nat_mul]; norm_num
      _ = (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ 30 := by rw [Sc.FinitePlacePairing, Real.exp_log (by linarith)]
      _ ≤ (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ hb (by unfold ex; omega)
      _ ≤ s.hom_100 n C₀ (ex n j) := by simp only [Sc.hom_100]; push_cast; linarith
  have hL := exp_satisfies_measure_bound (J := s.J) (by linarith) hz₀ 0
  obtain ⟨y, hy, hl⟩ := h 𝒮 _ (lie_representation_subquotient z _ hz hL) fun ω => (sized_mono_1 hz₀ 0 ω).trans log_height_le_of_size_bound
  exact tr 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.equivariant_filtration_of_le j hj).eqv, (𝒮 p).T.g_mono_of_inseparable_residue_comparison j hj⟩) hz hL hy hl
    (anti (by omega)) (by norm_num at h2 hti; linarith)

theorem modular_measure_estimate_step (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ,
    residue_measure_condition_2 d n C₀ (j + 1) a c → modular_measure_estimate d n C₀ C₁ j a c →
    modular_measure_estimate d n C₀ C₁ (j + 1) a' C' := by
  refine ⟨a' + 3 + 6, fun c => ?_⟩
  obtain ⟨C₂, hdb⟩ := exists_arithmetic_family_constant (n := n) hA h₀ C₁ (κ := a' + 3) (by omega)
  obtain ⟨M, hM⟩ := polynomial_point_condition.exists_residue_lift_scale n h₀ C₁ c C₂
  refine ⟨M + 1, fun eval2_smul_of_is_homogeneous log_height_le_of_size_bound => ?_⟩
  have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  filter_upwards [hdb, hM, eventually_residue_measure_estimate h₀ (a := a' + 3 + 5) hj eval2_smul_of_is_homogeneous hA, log_height_le_of_size_bound, polynomial_point_condition.scale_le_geometric_power C₁,
    polynomial_point_condition.ceil_pow_le_twice (κ := a' + 3) (by omega), polynomial_point_condition.coefficient_error_le_sqrt (n := n) (by omega) (a' + 3),
    polynomial_point_condition.prime_measure_error_bounds a', eventually_pairing_and_power_bounds n (C₀ := C₀) (by omega), eventually_pos_and_antitone, polynomial_point_condition.eventually_scaled_lower_bound, eventually_scale_bounds]
    with s hdb ⟨hM₁, hM₂⟩ base log_height_le_of_size_bound h_linIndep_45 ⟨h_le_7234, prime_condition_of_integral_matrix, valuation_condition_of_analytic_hypotheses⟩ hlo_101 product_index_transfer ⟨hΔ, _, _⟩ ⟨pos, _⟩ ⟨σ, _⟩
      ⟨ht, hl, _⟩ 𝒮 z hz hzJ
  have h_loc_8094 : (5 : ℝ) ≤ (s.transfer_of_algebraic_independent_images (a' + 3) : ℝ) := by unfold Sc.transfer_of_algebraic_independent_images; exact_mod_cast h_le_7234
  set k : ℝ := ((s.transfer_of_algebraic_independent_images (a' + 3) : ℕ) : ℝ)
  have h_le_912 : 0 ≤ s.lam ^ M := pow_nonneg (by linarith) _
  replace σ : 0 ≤ s.finsum_over_fiber_eq_base_add_ite := σ
  have h_loc_20836 : 0 ≤ s.FinitePlacePairing n C₀ := by linarith
  have hcM : s.lam ^ c ≤ s.lam ^ M := by
    have := mul_nonneg σ (mul_nonneg n.cast_nonneg (show 0 ≤ s.FinitePlacePairing n C₀ + 1 by linarith))
    linarith [pow_nonneg (show 0 ≤ s.lam by linarith) C₂]
  have h_loc_14692 : ∀ r < ⌊5 * s.t⌋₊, (r : ℝ) ≤ 5 * s.t := fun r hr =>
    (Nat.cast_le.2 hr.le).trans (Nat.floor_le (by linarith))
  have key := polynomial_point_condition.halving_induction (Δ := s.FinitePlacePairing n C₀) (Z := C₁ * s.J) (h := 1 / k)
    (N := ⌊5 * s.t⌋₊) (P := fun r α z => siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.EquivariantPeriodMap j α) z
      (polynomial_point_condition.neg_mul_error_bound s (a' + 3) k r) (s.finsum_over_fiber_eq_base_add_ite * (j + 1) * z + (r + 1) * s.lam ^ M))
    (by linarith) (by positivity) (fun r z h₁ h₂ => by
      have e := base 𝒮 z (by linarith) h₂
      simp only [polynomial_point_condition.period_map_at_one]
      refine polynomial_point_condition.siegel_estimate_mono e ?_ ?_
      · have := pos (a' + 3 + 6); have := pos (a' + 3 + 5); have : 0 ≤ s.weight_pairing_of_twisted_conjugacy := sq_nonneg _
        exact le_add_of_nonneg_right (by positivity)
      · have : 0 ≤ s.finsum_over_fiber_eq_base_add_ite * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
        nlinarith [r.cast_nonneg (α := ℝ)]) (fun r hr α z h₁ h₂ hα₁ hα₂ hP => by
      obtain ⟨-, hq₁, hq₂⟩ := polynomial_point_condition.scale_index_log_bounds (z := z) (by linarith)
      have mat_110 := (product_index_transfer k r prime_condition_of_integral_matrix r.cast_nonneg (h_loc_14692 r hr)).1
      have e₂ := log_height_le_of_size_bound 𝒮 (z - Real.log (nat_floor_exp_half z)) (by linarith) (by linarith)
      have D₁ := (hM₂ (j + 1) (z / 2 + s.FinitePlacePairing n C₀) r hjn (by linarith) (by linarith) (h_loc_14692 r hr)).2
      have D₂ := (hM₂ j (z - Real.log (nat_floor_exp_half z)) 0 (by linarith) (by linarith) (by linarith)
        (by linarith)).2
      have e := hdb 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) hα₂ hP e₂
        (hlo_101 k r (by linarith) valuation_condition_of_analytic_hypotheses (h_loc_14692 r hr)) D₁ (by linarith)
      refine polynomial_point_condition.siegel_estimate_mono e (le_of_eq (by unfold polynomial_point_condition.neg_mul_error_bound; push_cast; ring)) ?_
      have sc := mul_le_mul_of_nonneg_left (polynomial_point_condition.halving_error_bound (j := j) (n := n)
        (Δ := s.FinitePlacePairing n C₀) (by positivity) hjn h_loc_20836 hq₁ hq₂) σ
      push_cast
      linear_combination sc + hM₁)
  obtain ⟨α, hα₁, hα₂, hfin⟩ := key _ le_rfl z hz hzJ
    (hzJ.trans (h_linIndep_45.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  have ⟨mat_110, fin⟩ := product_index_transfer k _ prime_condition_of_integral_matrix (Nat.cast_nonneg _) (Nat.floor_le (by linarith))
  intro L hL
  obtain ⟨y, hy, hlift⟩ := hfin L hL
  refine ⟨y, hy.mono le_rfl ?_, hol_101.mono hlift ?_ fun p H E hE => ?_⟩
  · have := (hM₂ j z _ (by linarith) (by linarith) hzJ (Nat.floor_le (by linarith))).1
    push_cast; linarith
  · linarith [show 0 ≤ (⌊5 * s.t⌋₊ : ℝ) * (1 / k) * √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) by positivity]
  refine (dist_triangle _ ((𝒮 p).exi_102 ((𝒮 p).T.EquivariantPeriodMap j α E)) _).trans ?_
  rw [EquivariantResidueModel.dist_embedding_eq, polynomial_point_condition.distance_to_next_period (𝒮 p).T hj ⟨by linarith, hα₂⟩ hE.1]
  nlinarith [H E hE, Real.sqrt_nonneg (det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy)]

theorem modular_measure_estimate_zero (C₁ : ℝ) (a : ℕ) : modular_measure_estimate d n C₀ C₁ 0 a 0 := by
  filter_upwards [eventually_pos_and_antitone, eval_threshold_atom 0] with s ⟨hp, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.exists_bounded_local_ideal_expansion hA).mono (by linarith) (by simp), hol_101.pri_100 (hp a).le fun p E h => ?_⟩
  simpa [gauge_eq_zero_iff.1 ((residue_map_preserves_invariants p.1 0).2.trans prime_local_map_zero), (𝒮 p).T.residue_sum_zero_index E h.1, EquivariantResidueModel.relation_at_zero]
    using (hp a).le

end Ari_102.PrimeLocalAnalysis
