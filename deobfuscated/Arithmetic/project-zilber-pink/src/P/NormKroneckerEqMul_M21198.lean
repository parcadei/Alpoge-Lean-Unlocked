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
  have h := NNReal.coe_le_coe.2 (Nat.floor_le (a := (p : ℝ≥0) ^ e * ω / 2) (by positivity))
  push_cast at h
  unfold norm_kronecker_eq_mul
  push_cast
  linarith

theorem scaled_weight_lt_approximation_plus_two (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (p : ℝ) ^ e * ω < norm_kronecker_eq_mul p ω e + 2 := by
  have h := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω / 2))
  push_cast at h
  unfold norm_kronecker_eq_mul
  push_cast
  linarith

variable {p : ℕ} [Fact p.Prime]

theorem prime_cast_pow_pos (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) e

theorem tendsto_div_qparam_pow (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem normalized_approximation_tendsto (ω : ℝ≥0) : Tendsto (fun e => (norm_kronecker_eq_mul p ω e : ℝ) / (p : ℝ) ^ e) atTop (𝓝 ω) := by
  have hl : Tendsto (fun e : ℕ => (ω : ℝ) - 2 / (p : ℝ) ^ e) atTop (𝓝 ω) := by
    simpa using (tendsto_const_nhds (x := (ω : ℝ))).sub (tendsto_div_qparam_pow (p := p) 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (fun e => ?_) (fun e => ?_)
  · have hp := prime_cast_pow_pos (p := p) e
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith [scaled_weight_lt_approximation_plus_two p ω e]
  · rw [div_le_iff₀ (prime_cast_pow_pos e)]
    linarith [generated_le_of_subset p ω e]

variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)

theorem exists_local_reconstruction_polynomials : ∃ f g : ℕ → (ZMod p)[X], ∀ e, local_reconstruction_condition (fun _ => norm_kronecker_eq_mul p ω e) N (f e) (g e) := by
  choose f g h using fun e => exists_local_reconstruction_chart (fun _ => norm_kronecker_eq_mul p ω e) (fun _ => even_constant_weight p ω e) N
  exact ⟨f, g, fun e => (h e).1⟩

private theorem tendsto_projective_density {f g : ℕ → (ZMod p)[X]} (h : ∀ e, local_reconstruction_condition (fun _ => norm_kronecker_eq_mul p ω e) N (f e) (g e)) :
    Tendsto (fun e => (weighted_order_sum (fun _ => norm_kronecker_eq_mul p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (projective_set_weight N ω)) ∧
      (0 < projective_set_weight N ω → ∀ᶠ e in atTop, rational_map_apply (f e) (g e) = exists_scaled_comparison_maps N ω) := by
  simpa only [weight_const] using tendsto_normalized_polynomial_count N (fun _ => ω) f g fun e => by
    rw [weight_const]
    exact h e

theorem projective_weight_le_of_uniform_bound {b c : ℝ} (h : ∀ (e : ℕ) (f g : (ZMod p)[X]), IsCoprime f g →
    (weighted_order_sum (fun _ => norm_kronecker_eq_mul p ω e) N f g : ℝ) ≤ b * p ^ e + c) : (projective_set_weight N ω : ℝ) ≤ b := by
  obtain ⟨f, g, hfg⟩ := exists_local_reconstruction_polynomials N ω
  have hu : Tendsto (fun e : ℕ => b + c / (p : ℝ) ^ e) atTop (𝓝 b) := by
    simpa using tendsto_const_nhds.add (tendsto_div_qparam_pow (p := p) c)
  refine le_of_tendsto_of_tendsto' (tendsto_projective_density N ω hfg).1 hu fun e => ?_
  have hp := prime_cast_pow_pos (p := p) e
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  linarith [h e (f e) (g e) (hfg e).1]

theorem scaled_comparison_eq_id (h : 0 < N.card * min (ω : ℝ) (2 - ω) - 2) :
    (projective_set_weight N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 ∧ exists_scaled_comparison_maps N ω = id := by
  have key : ∀ e : ℕ,
      (weighted_order_sum (wt p (fun _ => ω) e) N (expand _ (p ^ e) (1 : (ZMod p)[X]))
          (expand _ (p ^ e) X) : ℝ) / p ^ e =
        N.card * min ((norm_kronecker_eq_mul p ω e : ℝ) / p ^ e) (2 - (norm_kronecker_eq_mul p ω e : ℝ) / p ^ e) - 2 := fun e => by
    have hp := prime_cast_pow_pos (p := p) e
    have h2 : (2 : ℝ) - norm_kronecker_eq_mul p ω e / p ^ e = (2 * p ^ e - norm_kronecker_eq_mul p ω e) / p ^ e := by field_simp
    rw [weight_const, map_one, expand_X, weighted_order_sum_prime_power, h2, min_div_div_right hp.le]
    push_cast
    field_simp
  have hl := ((((normalized_approximation_tendsto (p := p) ω).min (tendsto_const_nhds.sub (normalized_approximation_tendsto ω))).const_mul
    (N.card : ℝ)).sub_const 2).congr fun e => (key e).symm
  have := projective_weight_sum_eq_limit N (fun _ => ω) (f := 1) (g := X) isCoprime_one_left h hl
  exact ⟨this.1, this.2.trans (by simpa using rational_map_frobenius_eq_id (p := p) 0)⟩

theorem continuous_projective_set_weight : Continuous fun ω : ℝ≥0 => (projective_set_weight N ω : ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.card : ℝ≥0)) fun x y => ?_).continuous
  rw [Real.dist_eq, NNReal.dist_eq]
  simpa [Finset.sum_const, nsmul_eq_mul] using abs_weight_sum_sub_le N (fun _ => x) (fun _ => y)

theorem projective_weight_eq {u v : ℝ≥0} (huv : u < v)
    (h : ∀ x ∈ Set.Ioo u v, 0 < N.card * min (x : ℝ) (2 - x) - 2) (hω : ω ∈ Set.Icc u v) :
    (projective_set_weight N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 := by
  have heq :
      Set.EqOn (fun x : ℝ≥0 => (projective_set_weight N x : ℝ)) (fun x => N.card * min (x : ℝ) (2 - x) - 2)
          (Set.Ioo u v) :=
    fun x hx => (scaled_comparison_eq_id N x (h x hx)).1
  have hc := heq.closure (continuous_projective_set_weight N)
    ((continuous_const.mul
      (NNReal.continuous_coe.min (continuous_const.sub NNReal.continuous_coe))).sub continuous_const)
  rw [closure_Ioo huv.ne] at hc
  exact hc hω

theorem projective_set_weight_of_card_two (h2 : N.card = 2) : (projective_set_weight N ω : ℝ) = 0 := by
  refine le_antisymm (projective_weight_le_of_uniform_bound N ω (b := 0) (c := 0) fun e f g hfg => ?_)
      (NNReal.coe_nonneg _)
  simpa using (Int.cast_le (R := ℝ)).2 (weighted_order_sum_nonpos_of_card_two (norm_kronecker_eq_mul p ω e) h2 hfg)

theorem projective_set_weight_eq (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) : (projective_set_weight N ω : ℝ) = N.card * ω - 2 := by
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  have h_loc_968 : (0 : ℝ) ≤ ω := ω.2
  rcases Nat.lt_or_ge N.card 3 with hc | hc
  · have hc' : (N.card : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 hc
    have : 2 ≤ N.card := by exact_mod_cast (show (2 : ℝ) ≤ N.card by nlinarith)
    have h2 : N.card = 2 := by omega
    rw [h2] at h₁ ⊢
    rw [projective_set_weight_of_card_two N ω h2]
    push_cast at h₁ ⊢
    linarith
  · have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast hc
    have hu1 : (2 / N.card : ℝ≥0) < 1 := by
      rw [← NNReal.coe_lt_coe]; push_cast; rw [div_lt_one (by linarith)]; linarith
    have hx : ∀ x ∈ Set.Ioo (2 / N.card : ℝ≥0) 1, 0 < N.card * min (x : ℝ) (2 - x) - 2 := by
      rintro x ⟨hx1, hx2⟩
      rw [← NNReal.coe_lt_coe] at hx1 hx2
      push_cast at hx1 hx2
      rw [div_lt_iff₀ (by linarith)] at hx1
      rw [min_eq_left (by linarith)]; linarith
    have hω : ω ∈ Set.Icc (2 / N.card : ℝ≥0) 1 := by
      refine ⟨?_, h₂⟩
      rw [← NNReal.coe_le_coe]; push_cast; rw [div_le_iff₀ (by linarith)]; linarith
    rw [projective_weight_eq N ω hu1 hx hω, min_eq_left (by linarith)]

theorem projection_eq_four_sub (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) : (projective_set_weight N ω : ℝ) = 4 - 3 * ω := by
  have h₁' : (1 : ℝ) ≤ ω := h₁
  have h₂' : 3 * (ω : ℝ) ≤ 4 := by exact_mod_cast h₂
  have huv : (1 : ℝ≥0) < 4 / 3 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  have hx : ∀ x ∈ Set.Ioo (1 : ℝ≥0) (4 / 3), 0 < N.card * min (x : ℝ) (2 - x) - 2 := by
    rintro x ⟨hx1, hx2⟩
    rw [← NNReal.coe_lt_coe] at hx1 hx2
    push_cast at hx1 hx2
    rw [h3, min_eq_right (by linarith)]; push_cast; linarith
  have hω : ω ∈ Set.Icc (1 : ℝ≥0) (4 / 3) := by
    refine ⟨h₁, ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  rw [projective_weight_eq N ω huv hx hω, h3, min_eq_right (by linarith)]
  push_cast
  ring

theorem prime_power_gap_bound (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) {e j : ℕ}
    (hj : 2 * p ^ j < 3 * norm_kronecker_eq_mul p ω e) : 4 * (p : ℝ) ^ j - 3 * norm_kronecker_eq_mul p ω e ≤ 6 := by
  have hpe := prime_cast_pow_pos (p := p) e
  have hj' : 2 * (p : ℝ) ^ j < 3 * norm_kronecker_eq_mul p ω e := by exact_mod_cast hj
  have h1 := generated_le_of_subset p ω e
  have h2 := scaled_weight_lt_approximation_plus_two p ω e
  by_contra hc
  refine h ((j : ℤ) - e) ?_
  rw [zpow_sub₀ (Nat.cast_pos.2 (Fact.out : p.Prime).pos).ne', zpow_natCast, zpow_natCast,
    ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hpe, lt_div_iff₀ hpe]
  constructor <;> nlinarith

theorem projection_le_three_fifths (h3 : N.card = 3)
    (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) : (projective_set_weight N ω : ℝ) ≤ 3 * ω / 5 := by
  refine projective_weight_le_of_uniform_bound N ω (c := 6) fun e f g hfg => ?_
  have hL := generated_le_of_subset p ω e
  have h0 : (0 : ℝ) ≤ 3 * ω / 5 * p ^ e := by positivity
  rcases weighted_order_le_or_frobenius (norm_kronecker_eq_mul p ω e) h3 hfg with h5 | ⟨j, rfl, hj, -⟩
  · have : (5 : ℝ) * weighted_order_sum (fun _ => norm_kronecker_eq_mul p ω e) N f g ≤ 3 * norm_kronecker_eq_mul p ω e := by exact_mod_cast h5
    nlinarith
  · have ht :=
      (weighted_order_shift_le (norm_kronecker_eq_mul p ω e) h3 (pow_ne_zero j (Fact.out : p.Prime).ne_zero) hfg).trans
      (min_le_right _ _)
    have : (weighted_order_sum (fun _ => norm_kronecker_eq_mul p ω e) N f (f * X ^ p ^ j) : ℝ)
        ≤ 4 * (p : ℝ) ^ j - 3 * norm_kronecker_eq_mul p ω e := by
      exact_mod_cast ht
    linarith [prime_power_gap_bound ω h hj]

theorem exists_coprime_ratio (h : 0 < projective_set_weight N ω) : ∃ (a : ℕ) (f g : (ZMod p)[X]), Even a ∧ IsCoprime f g ∧
    0 < weighted_order_sum (fun _ => a) N f g ∧ rational_map_apply f g = exists_scaled_comparison_maps N ω := by
  obtain ⟨f, g, hfg⟩ := exists_local_reconstruction_polynomials N ω
  obtain ⟨ht, wed_100⟩ := tendsto_projective_density N ω hfg
  obtain ⟨e, he, h_loc_20351⟩ := ((ht.eventually_const_lt (NNReal.coe_pos.2 h)).and (wed_100 h)).exists
  refine ⟨norm_kronecker_eq_mul p ω e, f e, g e, even_constant_weight p ω e, (hfg e).1, ?_, h_loc_20351⟩
  exact_mod_cast (div_pos_iff_of_pos_right (prime_cast_pow_pos e)).1 he

end Ari_102.PrimeLocalAnalysis.PolynomialEvaluation_2
