module
public import P.ExistsRationalIntertwinerOfWeightVanis_M45816
public import P.EvalAppendRenameRight_M50171
public import P.EventuallyExistsRatCombination_M90324
public import P.CoeWeightEq_M84941

@[expose] public section
open Filter
open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep
variable [w_arith.Pri_100.Ari_100]
theorem _root_.w_arith.Pri_100.twisted_pairing_le {s : Sc} (h : 0 ≤ s.lam) (ht : 1 ≤ (w_arith.Pri_100.hom_200 s)) : (nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam : ℝ) ≤ 2 * s.lam := by
  have η₁ : (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) ≤ 1 := pow_le_one₀ (inv_nonneg.2 (zero_le_one.trans ht)) (inv_le_one_of_one_le₀ ht)
  rw [nonnegative_scale_3, Real.coe_toNNReal', max_le_iff, specialize_at_vanishing_parameter]
  exact ⟨by nlinarith, by positivity⟩
theorem _root_.w_arith.Pri_100.scale_cutoff_log_bounds {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ r : ℕ, (r : ℝ) * s.exists_rational_intertwiner_of_weight_vanishing 16 ≤ s.lam ^ 4 →
    (r : ℝ) ≤ s.lam ^ 20 ∧ Real.log (2 * (s.scale_cutoff_1 C₀ + 1) * (2 * r)) ≤ s.lam ∧ 80 * (r : ℝ) ^ 3 ≤ s.scale_cutoff_1 C₀ + 1 ∧
      ∀ p : TupleClosureAxioms C₀ s.J, 16 * s.lam ^ 52 ≤ (p.1 : ℕ) ∧ 4 * (p.1 : ℕ) ≤ s.scale_cutoff_1 C₀ + 1 := by
  filter_upwards [w_arith.Pri_100.log_index_upper_bound,
    w_arith.Pri_100.eventually_le_scale_parameter 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_mul_pow_le_scale 80 60 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_mul_pow_le_scale 16 52 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_mul_pow_le_scale 8 20 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_le_scale 8 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.aeval_bind_of_aeval_eq (3 * C₀ + 1) 1 (w_arith.Pri_100.three_mul_add_one_le_threshold (C₀ : ℝ)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))]
    with s h_le_8402 hl h₁ h₂ h₃ blo_104 exh_100 r hr
  have pos : 0 < s.lam := one_pos.trans_le hl
  have J₁ : 1 ≤ s.J := by linarith
  have count : (r : ℝ) ≤ s.lam ^ 20 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg pos.le 16)
    rwa [coe_weight_eq pos.le, mul_assoc, inverse_scale_add_mul_pow pos 0 16, Sc.inu_100, pow_zero, mul_one, ← pow_add] at this
  have low : s.J ^ (3 * C₀) ≤ s.scale_cutoff_1 C₀ + 1 := (Nat.lt_floor_add_one _).le
  have high : (s.scale_cutoff_1 C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
  have one : 1 ≤ s.J ^ (3 * C₀) := one_le_pow₀ J₁
  have self : ∀ k, k ≠ 0 → s.J ≤ s.J ^ k := fun k hk => le_self_pow₀ J₁ hk
  refine ⟨count, ?_, ?_, fun p => ⟨h₂.trans ((self C₀ (by omega)).trans p.2.1), ?_⟩⟩
  · have le : 2 * ((s.scale_cutoff_1 C₀ : ℝ) + 1) * (2 * r) ≤ s.J ^ (3 * C₀ + 1) :=
      calc 2 * ((s.scale_cutoff_1 C₀ : ℝ) + 1) * (2 * r) ≤ 2 * (2 * s.J ^ (3 * C₀)) * (2 * s.lam ^ 20) := by gcongr; linarith
        _ = s.J ^ (3 * C₀) * (8 * s.lam ^ 20) := by ring
        _ ≤ s.J ^ (3 * C₀) * s.J := by gcongr
        _ = s.J ^ (3 * C₀ + 1) := (pow_succ _ _).symm
    rcases r.eq_zero_or_pos with rfl | hr₀
    · simpa using pos.le
    refine (Real.log_le_log (by positivity) le).trans ?_
    rw [Real.log_pow]
    exact (mul_le_mul_of_nonneg_left h_le_8402 (by positivity)).trans (by simpa using exh_100)
  · calc 80 * (r : ℝ) ^ 3 ≤ 80 * (s.lam ^ 20) ^ 3 := by gcongr
      _ = 80 * s.lam ^ 60 := by ring
      _ ≤ s.scale_cutoff_1 C₀ + 1 := h₁.trans ((self _ (by omega)).trans low)
  · have : 4 * ((p.1 : ℕ) : ℝ) ≤ s.scale_cutoff_1 C₀ + 1 :=
      calc 4 * ((p.1 : ℕ) : ℝ) ≤ 8 * s.J ^ C₀ := by linarith [p.2.2]
        _ ≤ s.J ^ (2 * C₀) * s.J ^ C₀ := by gcongr; exact blo_104.trans (self _ (by omega))
        _ = s.J ^ (3 * C₀) := by ring
        _ ≤ s.scale_cutoff_1 C₀ + 1 := low
    exact_mod_cast this
end Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep
