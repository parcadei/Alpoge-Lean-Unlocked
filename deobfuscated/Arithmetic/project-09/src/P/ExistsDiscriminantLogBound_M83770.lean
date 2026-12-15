module

public import P.MatchingIndicatorEqIte_M21364

@[expose] public section

open Finset Filter Topology

namespace Ari_102

open finite_index_family_2

namespace IndexedSum

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j ϱ ρ : ℕ} {ε e b : ℝ} {L : Fin 3 → (MarkedLabel → Q) → ℚ}
  {Y₁ Y₂ : FiniteSetWithZeroAndFinset m → Type} [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] {T₁ : (∀ v, Y₁ v) → ℚ} {T₂ : (∀ v, Y₂ v) → ℚ}

noncomputable def comparison_value (ε : ℝ) (m q ϱ : ℕ) : ℝ := 8 * m * (ϱ - 1) + 10 * ε * m * ϱ + 8 * √2 * ϱ * q

theorem comparison_value_nonneg (hε : 0 ≤ ε) (h_loc_1054 : 1 ≤ ϱ) : 0 ≤ comparison_value ε m q ϱ := by
  have : (0 : ℝ) ≤ ϱ - 1 := sub_nonneg.2 (by exact_mod_cast h_loc_1054)
  unfold comparison_value
  positivity

def rooted_direction_relation (ε : ℝ) (q : ℕ) (L : Fin 3 → (MarkedLabel → Q) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ) (T₂ : (∀ v, Y₂ v) → ℚ) : Prop :=
  ∀ h k : ℕ, 0 < h → ∀ (p : valuation_operator_compatibility (2 * m * h) k) (F : MonotoneTensorFunctional (FiniteSetWithZeroAndFinset m)),
    F.val (is_term_eval_section (finite_ball_functional q (bal_100 L p.1.1)) id) ≤
      valuation_chart_of_transcendental p / (2 * m * h : ℕ) * F.val (is_term_eval_section T₁ id) + valuation_error_term ε q p * F.val (is_term_eval_section T₂ id)

theorem sum_normalized_chart_values (hm : 0 < m) (hh : 0 < h) {ω : Fin j → valuation_operator_compatibility (2 * m * h) (k * ϱ)}
    (hω : ∑ i, valuation_chart_of_transcendental (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, (valuation_chart_of_transcendental (ω i) : ℝ) / (2 * m * h : ℕ) = 2 * m * (h * k * j : ℕ) := by
  rw [← sum_div, ← Nat.cast_sum, hω]
  push_cast
  field_simp

theorem sum_comparison_weights (hh : 0 < h) {ω : Fin j → valuation_operator_compatibility (2 * m * h) (k * ϱ)}
    (hω : ∑ i, valuation_chart_of_transcendental (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, valuation_error_term ε q (ω i) = comparison_value ε m q ϱ * (h * k * j : ℕ) := by
  simp only [valuation_error_term, comparison_value, sum_add_distrib, ← sum_div, ← sum_mul, sum_sub_distrib, ← Nat.cast_sum, hω, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem exists_discriminant_log_bound (hL : MatrixSplittingConditions L e b) (hlo_101 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) {M N : ℕ} (hN : N = (ρ + 2) * M) :
    1 / 2 ^ M + 3 ^ N * e ^ (ρ * M) * b ^ (N - ρ * M) ≤ 2 / 2 ^ M := by
  have he : 0 ≤ e := (sum_nonneg fun _ _ => abs_nonneg _).trans hL.small
  have h2 : N - ρ * M = 2 * M := by rw [hN, add_mul, Nat.add_sub_cancel_left]
  rw [h2, hN, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  have := pow_le_pow_left₀ (by positivity) hlo_101 M
  rw [div_pow, one_pow] at this
  have h3 : (2 : ℝ) / 2 ^ M = 1 / 2 ^ M + 1 / 2 ^ M := by ring
  linarith

theorem exists_eventual_integral_comparison (hL : MatrixSplittingConditions L e b) (hlo_101 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) (hB : rooted_direction_relation ε q L T₁ T₂)
    (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε) (hm : 0 < m) (hh : 0 < h) (k : ℕ) :
    ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ α β : ℕ, (2 * m * (h * k * j : ℕ) + j : ℝ) ≤ α →
      comparison_value ε m q (ρ + 2) * (h * k * j : ℕ) + j ≤ β → ∀ θ : ℝ,
        weighted_law_comparison θ (2 / 2 ^ (j * k * (2 * m * h) ^ 2))
          (Real.exp ((3 * (2 * m * h : ℕ) ^ 2 * Real.log (k * (ρ + 2 : ℕ) + 1) + 1) * j))
          (Real.exp (r * (j + α + β))) (exists_uniform_valuation_bound_of_is_algebraic j (finite_ball_functional q (exists_finite_coordinates_of_rel_prime (2 * m * h) (Fin (k * (ρ + 2)) → Q))))
          (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic α T₁) (exists_uniform_valuation_bound_of_is_algebraic β T₂)) := by
  obtain ⟨r, hr⟩ := finite_tensor_integral_comparison (fun p : valuation_operator_compatibility (2 * m * h) (k * (ρ + 2)) => finite_ball_functional q (bal_100 L p.1.1)) T₁ T₂ h₁ h₂
    (fun p => valuation_chart_of_transcendental p / (2 * m * h : ℕ)) (valuation_error_term ε q) (fun _ => by positivity) (valuation_error_nonneg hε) (hB h _ hh)
  refine ⟨r, hr.mono fun j hj α β hα hβ θ => ?_⟩
  set M := j * k * (2 * m * h) ^ 2 with hM
  obtain ⟨θ₁, Z, int_109⟩ := exists_integer_weight_approximation (m := m) (h := h) (k := k * (ρ + 2)) (q := q) (j := j) hL M (ρ * M) θ
  have hN : j * (k * (ρ + 2)) * (2 * m * h) ^ 2 = (ρ + 2) * M := by rw [hM]; ring
  refine (weighted_law_of_sum_approximation (J := Real.exp j) _ _ (fun τ hτ => ?_) θ₁ Z int_109).mono (exists_discriminant_log_bound hL hlo_101 hN) ?_ le_rfl
  · obtain ⟨ω, h_loc_23833, hω⟩ := exists_compatible_chart_sum (M := M) hτ (by rw [hN]; exact le_of_eq (by ring))
    simpa only [h_loc_23833] using hj ω α β (by rwa [sum_normalized_chart_values hm hh hω]) (by rwa [sum_comparison_weights hh hω])
  · rw [add_mul, one_mul, Real.exp_add, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (card_local_derivation_defect_le ..) (Real.exp_pos _).le

theorem dyadic_tail_le_exp_neg {x : ℝ} {M : ℕ} (hx : 1 ≤ x) (hM : 8 * x ≤ M) : (2 : ℝ) / 2 ^ M ≤ Real.exp (-x) := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div (by positivity) (by positivity), Real.log_pow]
  nlinarith [Real.log_two_gt_d9]

theorem division_block_bounds {w : ℕ} (hw : 2 ≤ w) (n : ℕ) :
    n ≤ w * (n / w + 1) ∧ w * (n / w + 1) ≤ n + w ∧ 2 * (n / w + 1) ≤ n + 2 := by
  have h1 := Nat.div_add_mod n w
  have h2 := Nat.mod_lt n (by omega : 0 < w)
  have h3 := Nat.mul_le_mul_right (n / w) hw
  rw [mul_add, mul_add]
  omega

theorem comparison_value_of_integral_tensors [Nonempty Q] (hL : MatrixSplittingConditions L e b) (hlo_101 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : rooted_direction_relation ε q L T₁ T₂) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε) (hm : 0 < m)
    {β : ℕ} (hβ : comparison_value ε m q (ρ + 2) + 1 ≤ β) :
    tensor_growth_comparison GrowthScale.finite_bound_of_height_and_encoding (exists_common_source_indices m (Fin (ρ + 2) → Q) (Fin ((ρ + 2) * q) → Q)) (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic (2 * m + 1) T₁) (exists_uniform_valuation_bound_of_is_algebraic β T₂)) := by
  refine tensor_growth_of_power_comparison ((h₁.1.exists_uniform_valuation_bound_of_is_algebraic _).exists_bounded_integer_kernel_generators (h₂.1.exists_uniform_valuation_bound_of_is_algebraic _)) fun η hη C hC => ?_
  obtain ⟨h, hh, h_le_3895⟩ : ∃ h : ℕ, 0 < h ∧ 2 * C ≤ h := ⟨⌈2 * C⌉₊, Nat.ceil_pos.2 (by linarith), Nat.le_ceil _⟩
  obtain ⟨k, hk, hΛ⟩ := exists_divisible_log_cutoff (3 * (2 * m * h : ℕ) ^ 2) (ρ + 2) (half_pos hη)
  obtain ⟨r, hr⟩ := exists_eventual_integral_comparison hL hlo_101 hB h₁ h₂ hε hm hh k
  have hw : 2 ≤ h * k := hk.trans (Nat.le_mul_of_pos_left k hh)
  have hR : 0 ≤ comparison_value ε m q (ρ + 2) := comparison_value_nonneg hε (by omega)
  have hj : Tendsto (fun n : ℕ => n / (h * k) + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (by omega))
  filter_upwards [hj.eventually hr, eventually_linear_le_exponential (|r| * (1 + (2 * m + 1) + β)) hη,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * ((2 * m + comparison_value ε m q (ρ + 2)) * (h * k : ℕ) + 1)),
    eventually_ge_atTop (h * k)] with n hn h_le_2133 h_loc_16619 analytic_bound_of_normalizer_reduction θ
  obtain ⟨hn₁, hn₂, hn₃⟩ := division_block_bounds hw n
  generalize n / (h * k) + 1 = j at hn hn₁ hn₂ hn₃
  have hn₂' : ((h * k * j : ℕ) : ℝ) ≤ n + (h * k : ℕ) := by exact_mod_cast hn₂
  have h_loc_6849 : (2 * j : ℝ) ≤ n + 2 := by exact_mod_cast hn₃
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hw0 : (0 : ℝ) ≤ (h * k : ℕ) := Nat.cast_nonneg _
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨s, hs⟩ := exists_weight_reindexing (Q := Q) (m := m) (q := q) (ϱ := ρ + 2) hn₁
  have happ := hn (n * (2 * m + 1)) (n * β)
    (by rw [Nat.cast_mul n]; push_cast at *; nlinarith [mul_nonneg hR hw0])
    (by rw [Nat.cast_mul n]; nlinarith [mul_nonneg hm0 hw0, mul_le_mul_of_nonneg_left hn₂' hR]) θ
  have hres : tensor_comparison (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic (n * (2 * m + 1)) T₁) (exists_uniform_valuation_bound_of_is_algebraic (n * β) T₂)) (exists_uniform_valuation_bound_of_is_algebraic n (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic (2 * m + 1) T₁) (exists_uniform_valuation_bound_of_is_algebraic β T₂))) :=
    ((mul_le_pow_add T₁ n _).1.exists_bounded_integer_kernel_generators (mul_le_pow_add T₂ n β).1).trans (configuration_weight_shift _ _ n).2
  refine ((weighted_law_of_pullback happ (fun _ => s) hs).right (hres.rational_comparison_of_tensor le_rfl)).mono ?_ ?_ ?_
  ·
    have hM : 4 * h * n ≤ j * k * (2 * m * h) ^ 2 :=
      calc 4 * h * n ≤ 4 * h * (h * k * j) * m ^ 2 :=
            (Nat.mul_le_mul_left _ hn₁).trans (Nat.le_mul_of_pos_right _ (by positivity))
        _ = _ := by ring
    have hM' : (4 * h * n : ℝ) ≤ (j * k * (2 * m * h) ^ 2 : ℕ) := by exact_mod_cast hM
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    rw [neg_mul]
    exact dyadic_tail_le_exp_neg (one_le_mul_of_one_le_of_one_le hC hn1)
      (by linarith [mul_le_mul_of_nonneg_right h_le_3895 form_nonneg_of_mem])
  ·
    have hkj : k * j ≤ 2 * n := by
      have := Nat.mul_le_mul_right j (Nat.le_mul_of_pos_left k hh)
      omega
    have hkj' : (k * j : ℝ) ≤ 2 * n := by exact_mod_cast hkj
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right hΛ j.cast_nonneg).trans ?_)
    linarith [mul_le_mul_of_nonneg_left hkj' hη.le]
  ·
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
    rw [mul_one]
    refine Real.exp_le_exp.2 (((mul_le_mul_of_nonneg_right (le_abs_self r) (by positivity)).trans ?_).trans h_le_2133)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
    push_cast
    linarith

end IndexedSum

end Ari_102
