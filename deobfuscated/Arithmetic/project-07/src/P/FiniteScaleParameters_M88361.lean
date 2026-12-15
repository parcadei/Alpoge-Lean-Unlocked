module
public import P.MatrixBoundsOfEntrywiseApprox_M59184
public import P.EvalAppendRenameRight_M50171
public import P.SqrtLePrimeMeasureBound_M41979
public import P.FiniteScaleParameters_M19417

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMeasure_3
variable [w_arith.Pri_100.Ari_100]
open MetricCone
structure _root_.w_arith.Pri_100.FiniteScaleParameters (s : Sc) (n C₀ p : ℕ) : Prop where
  scale_power_mul_succ_le : 10 ≤ s.J
  two_le_order : 2 ≤ (w_arith.Pri_100.hom_200 s)
  scale_error_le_fourth_pow : (n : ℝ) + 1 ≤ (w_arith.Pri_100.hom_200 s)
  scale_product_le_lambda : (w_arith.Pri_100.hom_200 s) ≤ s.lam
  sq_le : (w_arith.Pri_100.hom_200 s) ^ 2 ≤ s.J
  lift_le_mul_sq : 16 * s.lam ^ 2 * exists_integral_lift_of_integer s ≤ 1
  log_vanishing_bound_le_1 : ∀ k ≤ 2 * n + 51, Real.log (s.hom_100 n C₀ k) ≤ s.J
  log_prime_pow_le_sq : Real.log (p ^ n : ℕ) ≤ (w_arith.Pri_100.hom_200 s) ^ 2
  ratio : ∀ k, 2 * (s.hom_100 n C₀ k : ℝ) * s.J ^ 5 ≤ s.hom_100 n C₀ (k + 1)
  sum_filtration_increments_mono : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.hom_100 n C₀ (k + 1)
  one_le_p : 1 ≤ p
theorem _root_.w_arith.Pri_100.eventually_scale_pow_mul_le (c : ℕ)
    (h_loc_7519 : 4 * c + 1 ≤ w_arith.Pri_100.Ari_100.be) : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, s.lam ^ c * exists_integral_lift_of_integer s ≤ s.inu_100 c := by
  filter_upwards [w_arith.Pri_100.eventually_bin_entropy_bound c (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_le_scale 0 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s h h0
  clear h_loc_7519
  exact h _ _ (by positivity) le_rfl le_rfl
theorem _root_.w_arith.Pri_100.exists_finite_scale_parameters_1 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ p : TupleClosureAxioms C₀ s.J, w_arith.Pri_100.FiniteScaleParameters s n C₀ p.1 := by
  filter_upwards [w_arith.Pri_100.eventually_le_scale 10 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_scale_bounds,
    w_arith.Pri_100.eval_threshold_atom (n + 1) (w_arith.Pri_100.succ_le_family_parameter n),
    w_arith.Pri_100.aeval_bind_of_aeval_eq 1 2 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_scale_pow_mul_le 3 (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_le_scale_parameter 16 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_pairing_and_power_bounds n (by omega : 1 ≤ C₀),
    w_arith.Pri_100.aeval_bind_of_aeval_eq ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1 (w_arith.Pri_100.product_bound_le_threshold n C₀) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eval_threshold_atom ((n + 4) * C₀ + 21) (w_arith.Pri_100.linear_bound_le_threshold_1 n C₀)]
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
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * (w_arith.Pri_100.hom_200 s)) := by
          gcongr
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.FinitePlacePairing n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ (w_arith.Pri_100.hom_200 s) ^ 2 := by nlinarith
  · rw [log_height_le_of_size_bound, log_height_le_of_size_bound, pow_succ b]
    nlinarith [h_loc_1268 k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (h_loc_1268 k))]
  · rw [log_height_le_of_size_bound, pow_succ b]
    nlinarith [h_loc_1268 k]
namespace FiniteScaleParameters
variable {s : Sc} {n C₀ p : ℕ} (h : w_arith.Pri_100.FiniteScaleParameters s n C₀ p)
include h
theorem _root_.w_arith.Pri_100.FiniteScaleParameters.two_le_index : 2 ≤ s.J := by linarith [h.scale_power_mul_succ_le]
theorem _root_.w_arith.Pri_100.FiniteScaleParameters.eventually_lambda_pos : 0 < s.lam := by linarith [h.two_le_order, h.scale_product_le_lambda]
theorem _root_.w_arith.Pri_100.FiniteScaleParameters.finite_place_weight_eq_scale : (s.height_one_prime_weight : ℝ) = s.lam := Real.coe_toNNReal _ h.eventually_lambda_pos.le
theorem _root_.w_arith.Pri_100.FiniteScaleParameters.weight_pairing_bounds : 0 ≤ (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) ∧ (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) ≤ 1 := by
  have ht : 2 ≤ (w_arith.Pri_100.hom_200 s) := h.two_le_order
  exact ⟨by unfold w_arith.Pri_100.weight_pairing_of_twisted_conjugacy; positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))⟩
theorem _root_.w_arith.Pri_100.FiniteScaleParameters.weight_pairing_le_twice_lambda : s.lam ≤ nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam ∧ (nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam : ℝ) ≤ 2 * s.lam := by
  obtain ⟨h0, h1⟩ := h.weight_pairing_bounds
  have := h.eventually_lambda_pos
  rw [nonnegative_scale_3, Real.coe_toNNReal _ (by unfold specialize_at_vanishing_parameter; positivity), specialize_at_vanishing_parameter]
  constructor <;> nlinarith
theorem _root_.w_arith.Pri_100.FiniteScaleParameters.abs_entry_list_prod_le : det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) ≤ 1 := by
  obtain ⟨h0, h1⟩ := h.weight_pairing_bounds
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  linarith
theorem _root_.w_arith.Pri_100.FiniteScaleParameters.one_le_power_representation (r : ℕ) : 1 ≤ (w_arith.Pri_100.lie_representation_of_adjoint_generation s) r ∧ ((w_arith.Pri_100.lie_representation_of_adjoint_generation s) r : ℝ) = (w_arith.Pri_100.hom_200 s) ^ r := by
  have : 1 ≤ (w_arith.Pri_100.hom_200 s) ^ r := one_le_pow₀ (by linarith [h.two_le_order])
  exact ⟨Real.one_le_toNNReal.2 this, Real.coe_toNNReal _ (by linarith)⟩
theorem _root_.w_arith.Pri_100.FiniteScaleParameters.four_mul_radius_mul_lift_le_one {ϱ : ℝ} (h_loc_1054 : ϱ ≤ 2 * s.lam) : 4 * ϱ * exists_integral_lift_of_integer s ≤ 1 := by
  have := integral_lift_nonneg s
  have h1 : 1 ≤ s.lam := by linarith [h.two_le_order, h.scale_product_le_lambda]
  have : ϱ * exists_integral_lift_of_integer s ≤ 2 * s.lam ^ 2 * exists_integral_lift_of_integer s := by gcongr; nlinarith
  nlinarith [h.lift_le_mul_sq, mul_nonneg (sq_nonneg s.lam) (integral_lift_nonneg s)]
theorem _root_.w_arith.Pri_100.FiniteScaleParameters.log_card_prime_power_le [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤ s.J := by
  rw [ZMod.card]
  exact h.log_prime_pow_le_sq.trans h.sq_le
theorem _root_.w_arith.Pri_100.FiniteScaleParameters.log_card_residue_ring_le {k : ℕ} (hk : k ≤ 2 * n + 51) : Real.log (Fintype.card (ZMod (s.hom_100 n C₀ k))) ≤ s.J := by
  rw [ZMod.card]
  exact h.log_vanishing_bound_le_1 k hk
theorem _root_.w_arith.Pri_100.FiniteScaleParameters.height_lower_bound_matrix_log {m q : ℝ} (hq : 0 < q) (hm : m * s.J ^ 5 ≤ q) : m / q ≤ s.J⁻¹ ^ 5 := by
  have : 0 < s.J := by linarith [h.scale_power_mul_succ_le]
  rwa [inv_pow, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
theorem _root_.w_arith.Pri_100.FiniteScaleParameters.equivariant_prime_family_bound (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤ s.J⁻¹ ^ a := by
  have blo_104 : 0 < s.J := by linarith [h.scale_power_mul_succ_le]
  refine ⟨by positivity, ?_⟩
  rw [pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one blo_104]; exact h.scale_power_mul_succ_le)
theorem _root_.w_arith.Pri_100.FiniteScaleParameters.prime_pow_le_succ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast h.one_le_p) (by omega)
theorem _root_.w_arith.Pri_100.FiniteScaleParameters.prime_power_le_successor_bound (k : ℕ) : 2 * (p : ℝ) ^ (n + 1) ≤ s.hom_100 n C₀ (k + 1) :=
  (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [h.scale_power_mul_succ_le]))).trans (h.sum_filtration_increments_mono k)
theorem _root_.w_arith.Pri_100.FiniteScaleParameters.prime_pow_div_vanishing_bound_le (k : ℕ) : (p : ℝ) ^ n / s.hom_100 n C₀ (k + 1) ≤ s.J⁻¹ ^ 5 := by
  refine h.height_lower_bound_matrix_log (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.sum_filtration_increments_mono k))
  have := h.prime_pow_le_succ
  have : 0 < s.J := by linarith [h.scale_power_mul_succ_le]
  gcongr
  nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) p) n]
end FiniteScaleParameters
end Ari_102.PrimeLocalAnalysis.ModularMeasure_3
