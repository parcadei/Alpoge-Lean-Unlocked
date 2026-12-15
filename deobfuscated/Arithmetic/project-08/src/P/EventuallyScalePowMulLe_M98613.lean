module
public import P.MatrixBoundsOfEntrywiseApprox_M59184
public import P.AffineRelationSystem_M06503
public import P.TwoLeTwiceFloorExpAddOne_M36779
public import P.FiniteScaleParameters_M19417

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMeasure_3
variable [w_arith.ResidueBasisLifts.Ari_100]
open MetricCone
theorem _root_.w_arith.ResidueBasisLifts.eventually_scale_pow_mul_le (c : ℕ)
    (h_loc_7519 : 4 * c + 1 ≤ w_arith.ResidueBasisLifts.Ari_100.be) : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, s.lam ^ c * exists_integral_lift_of_integer s ≤ s.inu_100 c := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_bin_entropy_bound c (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_le_scale 0 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with s h h0
  clear h_loc_7519
  exact h _ _ (by positivity) le_rfl le_rfl
theorem _root_.w_arith.ResidueBasisLifts.exists_finite_scale_parameters_1 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (n : ℝ)] [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C₀ : ℝ)] : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ p : TupleClosureAxioms C₀ s.J, FiniteScaleParameters s n C₀ p.1 := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_le_scale 10 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.eventually_scale_bounds,
    w_arith.ResidueBasisLifts.eval_threshold_atom (n + 1) (w_arith.ResidueBasisLifts.succ_le_family_parameter n),
    w_arith.ResidueBasisLifts.aeval_bind_of_aeval_eq 1 2 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_scale_pow_mul_le 3 (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_le_scale_parameter 16 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.eventually_pairing_and_power_bounds n (by omega : 1 ≤ C₀),
    w_arith.ResidueBasisLifts.aeval_bind_of_aeval_eq ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1 (w_arith.ResidueBasisLifts.product_bound_le_threshold n C₀) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eval_threshold_atom ((n + 4) * C₀ + 21) (w_arith.ResidueBasisLifts.linear_bound_le_threshold_1 n C₀)]
    with s blo_104 ⟨ht, core_of_structural_hypotheses, h_le_2706⟩ hn hsq hκ h_lt_382 ⟨_, h_le_8653, hbase⟩ exh_100 hc p
  set b : ℝ := (s.exists_valuation_adapted_coordinates n C₀ : ℝ) with hb
  set A := 2 * s.J ^ C₀ with hA
  have hp : ((p.1 : ℕ) : ℝ) ≤ A := p.2.2
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.2.one_le
  have hA2 : 2 ≤ A := by linarith [one_le_pow₀ (n := C₀) (by linarith : 1 ≤ s.J)]
  have h_le_6234 : 10 * s.J ^ 5 ≤ s.J ^ 20 :=
    calc 10 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = s.J ^ 6 := by ring
      _ ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ1 : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith)
  have hb1 : 10 * s.J ^ 5 ≤ b :=
    h_le_6234.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hbase)
  have hb2 : 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ b :=
    calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ (A * A) * A ^ (n + 1) * s.J ^ 20 := by
          gcongr <;> nlinarith
      _ = A ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ b := hbase
  have log_height_le_of_size_bound : ∀ k, (s.hom_100 n C₀ k : ℝ) = b ^ k + 2 := fun k => by simp [Sc.hom_100, hb]
  have h_loc_1268 : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ (by linarith)
  refine ⟨blo_104, ht, hn, core_of_structural_hypotheses, by linarith, ?_, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, hp1⟩
  · have hti : s.inu_100 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc 16 * s.lam ^ 2 * exists_integral_lift_of_integer s ≤ s.lam * s.lam ^ 2 * exists_integral_lift_of_integer s := by gcongr; exact integral_lift_nonneg s
      _ = s.lam ^ 3 * exists_integral_lift_of_integer s := by ring
      _ ≤ 1 := hκ.trans hti
  · have hk' : (k : ℝ) + 1 ≤ 2 * n + 52 := by exact_mod_cast (by omega : k + 1 ≤ 2 * n + 52)
    calc Real.log (s.hom_100 n C₀ k) ≤ Real.log (b ^ (k + 1)) :=
          Real.log_le_log (by rw [log_height_le_of_size_bound]; positivity) (by rw [log_height_le_of_size_bound, pow_succ]; nlinarith [h_loc_1268 k])
      _ = (k + 1) * s.FinitePlacePairing n C₀ := by rw [Real.log_pow, Sc.FinitePlacePairing]; push_cast; rfl
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * s.t) := by
          gcongr
          exact Real.log_natCast_nonneg _
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.FinitePlacePairing n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ s.t ^ 2 := by nlinarith
  · rw [log_height_le_of_size_bound, log_height_le_of_size_bound, pow_succ b]
    nlinarith [h_loc_1268 k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (h_loc_1268 k))]
  · rw [log_height_le_of_size_bound, pow_succ b]
    nlinarith [h_loc_1268 k]
namespace FiniteScaleParameters
variable {s : Sc} {n C₀ p : ℕ} (h : FiniteScaleParameters s n C₀ p)
include h
end FiniteScaleParameters
end Ari_102.PrimeLocalAnalysis.ModularMeasure_3
