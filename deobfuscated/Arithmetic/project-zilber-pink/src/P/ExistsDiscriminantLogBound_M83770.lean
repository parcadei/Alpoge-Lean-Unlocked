module

public import P.MatchingIndicatorEqIte_M21364

@[expose] public section

open Finset Filter Topology

namespace Ari_102

open finite_index_family_2

namespace IndexedSum

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j ϱ ρ : ℕ} {ε e b : ℝ}
  {L : Fin 3 → (MarkedLabel → Q) → ℚ} {Y₁ Y₂ : FiniteSetWithZeroAndFinset m → Type} [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)]
  {T₁ : (∀ v, Y₁ v) → ℚ} {T₂ : (∀ v, Y₂ v) → ℚ}

noncomputable def comparison_value (ε : ℝ) (m q ϱ : ℕ) : ℝ := 8 * m * (ϱ - 1) + 10 * ε * m * ϱ + 8 * √2 * ϱ * q

theorem comparison_value_nonneg (hε : 0 ≤ ε) (h_loc_1054 : 1 ≤ ϱ) : 0 ≤ comparison_value ε m q ϱ := by
  have h1 : (0 : ℝ) ≤ ϱ - 1 := by rw [sub_nonneg]; exact_mod_cast h_loc_1054
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) h1) (by positivity)) (by positivity)

def rooted_direction_relation (ε : ℝ) (q : ℕ) (L : Fin 3 → (MarkedLabel → Q) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ)
    (T₂ : (∀ v, Y₂ v) → ℚ) : Prop :=
  ∀ h k : ℕ, 0 < h → ∀ (p : valuation_operator_compatibility (2 * m * h) k) (F : MonotoneTensorFunctional (FiniteSetWithZeroAndFinset m)),
    F.val (is_term_eval_section (finite_ball_functional q (bal_100 L p.1.1)) id) ≤
      valuation_chart_of_transcendental p / (2 * m * h : ℕ) * F.val (is_term_eval_section T₁ id) + valuation_error_term ε q p * F.val (is_term_eval_section T₂ id)

theorem sum_normalized_chart_values (hm : 0 < m) (hh : 0 < h) {ω : Fin j → valuation_operator_compatibility (2 * m * h) (k * ϱ)}
    (hω : ∑ i, valuation_chart_of_transcendental (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, (valuation_chart_of_transcendental (ω i) : ℝ) / (2 * m * h : ℕ) = 2 * m * (h * k * j : ℕ) := by
  rw [← Finset.sum_div, ← Nat.cast_sum, hω]
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem sum_comparison_weights (hh : 0 < h) {ω : Fin j → valuation_operator_compatibility (2 * m * h) (k * ϱ)}
    (hω : ∑ i, valuation_chart_of_transcendental (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, valuation_error_term ε q (ω i) = comparison_value ε m q ϱ * (h * k * j : ℕ) := by
  simp only [valuation_error_term, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Nat.cast_sum, hω, comparison_value]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
    ring
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem exists_discriminant_log_bound (hL : MatrixSplittingConditions L e b) (hlo_101 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) {M N : ℕ}
    (hN : N = (ρ + 2) * M) :
    1 / 2 ^ M + 3 ^ N * e ^ (ρ * M) * b ^ (N - ρ * M) ≤ 2 / 2 ^ M := by
  subst hN
  have h2 : (ρ + 2) * M - ρ * M = 2 * M := by rw [add_mul, Nat.add_sub_cancel_left]
  have he : 0 ≤ e := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hL.small
  have hp : (3 ^ (ρ + 2) * e ^ ρ * b ^ 2) ^ M ≤ (1 / 2 : ℝ) ^ M :=
    pow_le_pow_left₀ (by positivity) hlo_101 M
  rw [h2, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  rw [one_div_pow] at hp
  linarith [show (2 : ℝ) / 2 ^ M = 1 / 2 ^ M + 1 / 2 ^ M by ring]

theorem exists_eventual_integral_comparison (hL : MatrixSplittingConditions L e b) (hlo_101 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : rooted_direction_relation ε q L T₁ T₂) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε)
    (hm : 0 < m) (hh : 0 < h) (k : ℕ) :
    ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ α β : ℕ, (2 * m * (h * k * j : ℕ) + j : ℝ) ≤ α →
      comparison_value ε m q (ρ + 2) * (h * k * j : ℕ) + j ≤ β → ∀ θ : ℝ,
        weighted_law_comparison θ (2 / 2 ^ (j * k * (2 * m * h) ^ 2))
          (Real.exp ((3 * (2 * m * h : ℕ) ^ 2 * Real.log (k * (ρ + 2 : ℕ) + 1) + 1) * j))
          (Real.exp (r * (j + α + β))) (exists_uniform_valuation_bound_of_is_algebraic j (finite_ball_functional q (exists_finite_coordinates_of_rel_prime (2 * m * h) (Fin (k * (ρ + 2)) → Q))))
          (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic α T₁) (exists_uniform_valuation_bound_of_is_algebraic β T₂)) := by
  obtain ⟨r, hr⟩ := finite_tensor_integral_comparison
    (fun p : valuation_operator_compatibility (2 * m * h) (k * (ρ + 2)) => finite_ball_functional q (bal_100 L p.1.1)) T₁ T₂ h₁ h₂ _ _
    (fun _ => by positivity) (valuation_error_nonneg hε) (hB h _ hh)
  refine ⟨r, ?_⟩
  filter_upwards [hr] with j hj α β hα hβ θ
  set M := j * k * (2 * m * h) ^ 2
  have hN : j * (k * (ρ + 2)) * (2 * m * h) ^ 2 = (ρ + 2) * M := by ring
  obtain ⟨θ₁, Z, int_109⟩ :=
    exists_integer_weight_approximation (m := m) (h := h) (k := k * (ρ + 2)) (j := j) (q := q) hL M (ρ * M) θ
  refine (weighted_law_of_sum_approximation (J := Real.exp j) _ _ (fun τ hτ => ?_) θ₁ Z
    fun z => (int_109 z).trans (exists_discriminant_log_bound hL hlo_101 hN)).mono le_rfl
    ((mul_le_mul_of_nonneg_right (card_local_derivation_defect_le ..) (Real.exp_pos _).le).trans_eq ?_) le_rfl
  · obtain ⟨ω, h_loc_17721, h_loc_7827⟩ := exists_compatible_chart_sum hτ (by linarith)
    simpa only [h_loc_17721] using hj ω α β (by simpa only [sum_normalized_chart_values hm hh h_loc_7827])
      (by simpa only [sum_comparison_weights hh h_loc_7827])
  · rw [← Real.exp_add]
    congr 1
    push_cast
    ring

theorem dyadic_tail_le_exp_neg {x : ℝ} {M : ℕ} (hx : 1 ≤ x) (hM : 8 * x ≤ M) :
    (2 : ℝ) / 2 ^ M ≤ Real.exp (-x) := by
  rw [div_le_iff₀ (by positivity), ← Real.exp_log (two_pos (α := ℝ)), ← Real.exp_nat_mul,
    ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_gt_d9])

theorem division_block_bounds {w : ℕ} (hw : 2 ≤ w) (n : ℕ) :
    n ≤ w * (n / w + 1) ∧ w * (n / w + 1) ≤ n + w ∧ 2 * (n / w + 1) ≤ n + 2 := by
  have h1 := Nat.div_add_mod n w
  have h2 := Nat.mod_lt n (by omega : w > 0)
  have h3 : 2 * (n / w) ≤ w * (n / w) := Nat.mul_le_mul_right _ hw
  rw [Nat.mul_add, mul_one]
  generalize n / w = d at *
  generalize n % w = r at *
  generalize w * d = p at *
  omega

theorem comparison_value_of_integral_tensors [Nonempty Q] (hL : MatrixSplittingConditions L e b) (hlo_101 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : rooted_direction_relation ε q L T₁ T₂) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε)
    (hm : 0 < m)    {β : ℕ} (hβ : comparison_value ε m q (ρ + 2) + 1 ≤ β) :
    tensor_growth_comparison GrowthScale.finite_bound_of_height_and_encoding (exists_common_source_indices m (Fin (ρ + 2) → Q) (Fin ((ρ + 2) * q) → Q))
      (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic (2 * m + 1) T₁) (exists_uniform_valuation_bound_of_is_algebraic β T₂)) := by
  refine tensor_growth_of_power_comparison (V := FiniteSetWithZeroAndFinset m) ((h₁.1.exists_uniform_valuation_bound_of_is_algebraic _).exists_bounded_integer_kernel_generators (h₂.1.exists_uniform_valuation_bound_of_is_algebraic _)) fun η hη C hC => ?_
  set h := ⌈2 * C⌉₊
  have h_le_3895 : 2 * C ≤ h := Nat.le_ceil _
  have hh : 0 < h := Nat.ceil_pos.2 (by linarith)
  obtain ⟨k, valuation_condition_of_analytic_hypotheses, hk⟩ := exists_divisible_log_cutoff (3 * ((2 * m * h : ℕ) : ℝ) ^ 2) (ρ + 2) (half_pos hη)
  obtain ⟨r, hr⟩ := exists_eventual_integral_comparison hL hlo_101 hB h₁ h₂ hε hm hh k
  have hw : 2 ≤ h * k := le_mul_of_one_le_of_le hh valuation_condition_of_analytic_hypotheses
  have hR := comparison_value_nonneg (m := m) (q := q) hε (by omega : 1 ≤ ρ + 2)
  have hj : Tendsto (fun n => n / (h * k) + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (by omega))
  filter_upwards [hj.eventually hr, eventually_ge_atTop (h * k + 2),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (2 * ((2 * m + comparison_value ε m q (ρ + 2)) * (h * k) + 1)),
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos (pow_pos hη 2))).eventually_ge_atTop
      (|r| * (2 * m + 2 + β))] with n hn1 hn2 hn3 h_le_4618 θ
  obtain ⟨evr_100, blm_100, def_100⟩ := division_block_bounds hw n
  set j := n / (h * k) + 1
  obtain ⟨s, hs⟩ := exists_weight_reindexing (Q := Q) (m := m) (q := q) (ϱ := ρ + 2) evr_100
  have form_nonneg_of_mem := le_of_add_le_right hn2
  have analytic_bound_of_normalizer_reduction := le_of_add_le_left hn2
  have hm1 : 1 ≤ m := hm
  have curve_point_bound_of_auxiliary_bounds : 1 ≤ h := hh
  rify at evr_100 blm_100 def_100 form_nonneg_of_mem analytic_bound_of_normalizer_reduction hm1 curve_point_bound_of_auxiliary_bounds
  have hhk : (0 : ℝ) ≤ h * k := by positivity
  have hkj : (k * j : ℝ) ≤ 2 * n := by
    linarith [mul_le_mul_of_nonneg_right curve_point_bound_of_auxiliary_bounds (mul_nonneg k.cast_nonneg j.cast_nonneg)]
  refine ((weighted_law_of_pullback (hn1 (n * (2 * m + 1)) (n * β) (by
      push_cast
      linarith [mul_le_mul_of_nonneg_left blm_100 m.cast_nonneg, mul_nonneg hR hhk]) (by
      push_cast
      linarith [mul_le_mul_of_nonneg_left blm_100 hR, mul_le_mul_of_nonneg_left hβ n.cast_nonneg,
        mul_nonneg m.cast_nonneg hhk]) θ) (fun _ => s) hs).right
    ((((mul_le_pow_add T₁ n _).1.exists_bounded_integer_kernel_generators (mul_le_pow_add T₂ n β).1).trans (configuration_weight_shift _ _ n).2).rational_comparison_of_tensor le_rfl)).mono ?_
    (Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right hk j.cast_nonneg,
      mul_le_mul_of_nonneg_left hkj hη.le])) ?_
  · rw [neg_mul]
    refine dyadic_tail_le_exp_neg (by nlinarith) ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_left evr_100 h.cast_nonneg,
      le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ h * (h * k * j))
        (one_le_pow₀ hm1 : (1 : ℝ) ≤ m ^ 2),
      mul_le_mul_of_nonneg_right h_le_3895 n.cast_nonneg]
  · rw [mul_one, Real.exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_right (le_abs_self r)
        (by positivity : (0 : ℝ) ≤ j + n * (2 * m + 1) + n * β),
      mul_le_mul_of_nonneg_left (by linarith : (j : ℝ) ≤ n) (abs_nonneg r),
      mul_le_mul_of_nonneg_right h_le_4618 n.cast_nonneg, mul_nonneg hη.le n.cast_nonneg,
      Real.quadratic_le_exp_of_nonneg (mul_nonneg hη.le n.cast_nonneg)]

end IndexedSum

end Ari_102
