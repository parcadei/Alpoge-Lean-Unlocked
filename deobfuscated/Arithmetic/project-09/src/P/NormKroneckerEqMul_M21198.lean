module

public import P.ExistsScaledComparisonMaps_M34018
public import P.SiegelFamilyMonicEstimate_M90542
public import P.FinsumSigmaOfFiniteSupport_M40575

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialEvaluation_2

def norm_kronecker_eq_mul (p : ℕ) (ω : ℝ≥0) (e : ℕ) : ℕ := 2 * ⌊(p : ℝ≥0) ^ e * ω / 2⌋₊

theorem weight_const (p : ℕ) (ω : ℝ≥0) (e : ℕ) : wt p (fun _ => ω) e = fun _ => norm_kronecker_eq_mul p ω e := rfl

theorem even_constant_weight (p : ℕ) (ω : ℝ≥0) (e : ℕ) : Even (norm_kronecker_eq_mul p ω e) := even_two_mul _

theorem generated_le_of_subset (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (norm_kronecker_eq_mul p ω e : ℝ) ≤ p ^ e * ω := by
  have h : ((⌊(p : ℝ≥0) ^ e * ω / 2⌋₊ : ℝ≥0) : ℝ) ≤ ((p : ℝ≥0) ^ e * ω / 2 : ℝ≥0) :=
    NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  rw [norm_kronecker_eq_mul]
  push_cast at h ⊢
  linarith

theorem scaled_weight_lt_approximation_plus_two (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (p : ℝ) ^ e * ω < norm_kronecker_eq_mul p ω e + 2 := by
  have h : (((p : ℝ≥0) ^ e * ω / 2 : ℝ≥0) : ℝ) < ((⌊(p : ℝ≥0) ^ e * ω / 2⌋₊ + 1 : ℝ≥0) : ℝ) :=
    NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [norm_kronecker_eq_mul]
  push_cast at h ⊢
  linarith

variable {p : ℕ} [Fact p.Prime]

theorem prime_cast_pow_pos (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) e

theorem tendsto_div_qparam_pow (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))

theorem normalized_approximation_tendsto (ω : ℝ≥0) : Tendsto (fun e => (norm_kronecker_eq_mul p ω e : ℝ) / (p : ℝ) ^ e) atTop (𝓝 ω) := by
  have hei_109 : Tendsto (fun e : ℕ => (ω : ℝ) - 2 / (p : ℝ) ^ e) atTop (𝓝 ω) := by
    simpa using (tendsto_div_qparam_pow (p := p) 2).const_sub (ω : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hei_109 tendsto_const_nhds (fun e => ?_) fun e => ?_
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (prime_cast_pow_pos e)]
    linarith [scaled_weight_lt_approximation_plus_two p ω e]
  · rw [div_le_iff₀ (prime_cast_pow_pos e)]
    linarith [generated_le_of_subset p ω e]

variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)

theorem exists_local_reconstruction_polynomials : ∃ f g : ℕ → (ZMod p)[X], ∀ e, local_reconstruction_condition (fun _ => norm_kronecker_eq_mul p ω e) N (f e) (g e) := by
  choose f g h using fun e => exists_local_reconstruction_chart (fun _ => norm_kronecker_eq_mul p ω e) (fun _ => even_constant_weight p ω e) N
  exact ⟨f, g, fun e => (h e).1⟩

theorem projective_weight_le_of_uniform_bound {b c : ℝ} (h : ∀ (e : ℕ) (f g : (ZMod p)[X]), IsCoprime f g →
    (weighted_order_sum (fun _ => norm_kronecker_eq_mul p ω e) N f g : ℝ) ≤ b * p ^ e + c) : (projective_set_weight N ω : ℝ) ≤ b := by
  obtain ⟨f, g, hfg⟩ := exists_local_reconstruction_polynomials N ω
  have hb : Tendsto (fun e : ℕ => b + c / (p : ℝ) ^ e) atTop (𝓝 b) := by
    simpa using (tendsto_div_qparam_pow (p := p) c).const_add b
  refine le_of_tendsto_of_tendsto' (tendsto_normalized_polynomial_count N (fun _ => ω) f g hfg).1 hb fun e => ?_
  rw [div_le_iff₀ (prime_cast_pow_pos e), add_mul, div_mul_cancel₀ _ (prime_cast_pow_pos e).ne']
  exact h e _ _ (hfg e).1

theorem scaled_comparison_eq_id (h : 0 < N.card * min (ω : ℝ) (2 - ω) - 2) :
    (projective_set_weight N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 ∧ exists_scaled_comparison_maps N ω = id := by
  have com_102 : rational_map_apply (1 : (ZMod p)[X]) X = id := by simpa using rational_map_frobenius_eq_id (p := p) 0
  rw [← com_102]
  refine projective_weight_sum_eq_limit N (fun _ => ω) isCoprime_one_left h ?_
  have hl := normalized_approximation_tendsto (p := p) ω
  refine (((hl.min (hl.const_sub 2)).const_mul (N.card : ℝ)).sub_const 2).congr fun e => ?_
  have hq := prime_cast_pow_pos (p := p) e
  rw [weight_const, map_one, expand_X, weighted_order_sum_prime_power]
  push_cast
  rw [sub_div, mul_div_assoc, ← min_div_div_right hq.le, sub_div, mul_div_cancel_right₀ _ hq.ne']

theorem continuous_projective_set_weight : Continuous fun ω : ℝ≥0 => (projective_set_weight N ω : ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := N.card) fun x y => ?_).continuous
  simpa [Real.dist_eq, NNReal.dist_eq] using abs_weight_sum_sub_le N (fun _ => x) fun _ => y

theorem projective_weight_eq {u v : ℝ≥0} (huv : u < v)
    (h : ∀ x ∈ Set.Ioo u v, 0 < N.card * min (x : ℝ) (2 - x) - 2) (hω : ω ∈ Set.Icc u v) :
    (projective_set_weight N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 := by
  have nonvanishing_on_closed_ball_of_frequently : IsClosed {x : ℝ≥0 | (projective_set_weight N x : ℝ) = N.card * min (x : ℝ) (2 - x) - 2} :=
    isClosed_eq (continuous_projective_set_weight N) (by fun_prop)
  rw [← closure_Ioo huv.ne] at hω
  exact nonvanishing_on_closed_ball_of_frequently.closure_subset_iff.2 (fun x hx => (scaled_comparison_eq_id N x (h x hx)).1) hω

theorem projective_set_weight_of_card_two (h2 : N.card = 2) : (projective_set_weight N ω : ℝ) = 0 := by
  refine le_antisymm (projective_weight_le_of_uniform_bound N ω (c := 0) fun e f g h => ?_) (NNReal.coe_nonneg _)
  have := weighted_order_sum_nonpos_of_card_two (norm_kronecker_eq_mul p ω e) h2 h
  simpa using this

theorem projective_set_weight_eq (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) : (projective_set_weight N ω : ℝ) = N.card * ω - 2 := by
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  have hk : (2 : ℝ) ≤ N.card := h₁.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂')
  rcases hk.eq_or_lt with hk | hk
  · rw [projective_set_weight_of_card_two N ω (by exact_mod_cast hk.symm)]
    rw [← hk] at h₁ ⊢
    linarith
  have matrix_comparison_of_local_data : (0 : ℝ) < N.card := by linarith
  have huv : (2 / N.card : ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    rwa [div_lt_one matrix_comparison_of_local_data]
  have hu : (2 / N.card : ℝ≥0) ≤ ω := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rwa [div_le_iff₀' matrix_comparison_of_local_data]
  rw [projective_weight_eq N ω huv (fun x hx => ?_) ⟨hu, h₂⟩, min_eq_left (by linarith)]
  have hx₁ : ((2 / N.card : ℝ≥0) : ℝ) < x := hx.1
  have hx₂ : (x : ℝ) < 1 := hx.2
  push_cast at hx₁
  rw [div_lt_iff₀' matrix_comparison_of_local_data] at hx₁
  rw [min_eq_left (by linarith)]
  linarith

theorem projection_eq_four_sub (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) : (projective_set_weight N ω : ℝ) = 4 - 3 * ω := by
  have h₁' : (1 : ℝ) ≤ ω := h₁
  have h₂' : 3 * (ω : ℝ) ≤ 4 := by exact_mod_cast h₂
  have huv : (1 : ℝ≥0) < 4 / 3 := by
    rw [← NNReal.coe_lt_coe]
    norm_num
  have wed_100 : ω ≤ 4 / 3 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  rw [projective_weight_eq N ω huv (fun x hx => ?_) ⟨h₁, wed_100⟩, min_eq_right (by linarith), h3]
  · push_cast
    ring
  have hx₁ : (1 : ℝ) < x := hx.1
  have hx₂ : (x : ℝ) < (4 / 3 : ℝ≥0) := hx.2
  push_cast at hx₂
  rw [min_eq_right (by linarith), h3]
  push_cast
  linarith

theorem prime_power_gap_bound (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) {e j : ℕ}
    (hj : 2 * p ^ j < 3 * norm_kronecker_eq_mul p ω e) : 4 * (p : ℝ) ^ j - 3 * norm_kronecker_eq_mul p ω e ≤ 6 := by
  have hq := prime_cast_pow_pos (p := p) e
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hj' : 2 * (p : ℝ) ^ j < 3 * norm_kronecker_eq_mul p ω e := by exact_mod_cast hj
  have hw := h (j - e)
  rw [zpow_sub₀ hp, zpow_natCast, zpow_natCast, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hq,
    lt_div_iff₀ hq, not_and, not_lt] at hw
  have := hw (by linarith [generated_le_of_subset p ω e])
  linarith [scaled_weight_lt_approximation_plus_two p ω e]

theorem projection_le_three_fifths (h3 : N.card = 3)
    (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) : (projective_set_weight N ω : ℝ) ≤ 3 * ω / 5 := by
  refine projective_weight_le_of_uniform_bound N ω (c := 6) fun e f g hfg => ?_
  have hle := generated_le_of_subset p ω e
  rcases weighted_order_le_or_frobenius (norm_kronecker_eq_mul p ω e) h3 hfg with hb | ⟨j, rfl, hj, -⟩
  · have : 5 * (weighted_order_sum (fun _ => norm_kronecker_eq_mul p ω e) N f g : ℝ) ≤ 3 * norm_kronecker_eq_mul p ω e := by exact_mod_cast hb
    linarith
  · have hb := (weighted_order_shift_le (norm_kronecker_eq_mul p ω e) h3 (pow_ne_zero j (Fact.out : p.Prime).ne_zero) hfg).trans
      (min_le_right _ _)
    have hb' : (weighted_order_sum (fun _ => norm_kronecker_eq_mul p ω e) N f (f * X ^ p ^ j) : ℝ) ≤ 4 * (p : ℝ) ^ j - 3 * norm_kronecker_eq_mul p ω e := by
      exact_mod_cast hb
    have h0 : 0 ≤ 3 * (ω : ℝ) / 5 * p ^ e := by positivity
    linarith [prime_power_gap_bound ω h hj]

theorem exists_coprime_ratio (h : 0 < projective_set_weight N ω) : ∃ (a : ℕ) (f g : (ZMod p)[X]), Even a ∧ IsCoprime f g ∧
    0 < weighted_order_sum (fun _ => a) N f g ∧ rational_map_apply f g = exists_scaled_comparison_maps N ω := by
  obtain ⟨f, g, hfg⟩ := exists_local_reconstruction_polynomials N ω
  obtain ⟨hlim, com_102⟩ := tendsto_normalized_polynomial_count N (fun _ => ω) f g hfg
  have hpos := hlim.eventually (lt_mem_nhds (show (0 : ℝ) < projective_set_weight N ω from h))
  obtain ⟨e, he₁, he₂⟩ := (hpos.and (com_102 h)).exists
  refine ⟨norm_kronecker_eq_mul p ω e, f e, g e, even_constant_weight p ω e, (hfg e).1, ?_, he₂⟩
  exact_mod_cast (div_pos_iff_of_pos_right (prime_cast_pow_pos e)).1 he₁

end Ari_102.PrimeLocalAnalysis.PolynomialEvaluation_2
