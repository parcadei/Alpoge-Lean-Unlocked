module
public import P.ResidueClassWeight_M04603

public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Real UpperHalfPlane Corollaries_1
open scoped Classical

namespace prime_residue_criterion_of_square_sum_bound

private lemma summable_gaussian_progression {β : ℝ} (hβ : 0 < β) (c : ZMod 48) :
    Summable fun k : ℤ => exp (-β * ((c.val : ℝ) + 48 * k) ^ 2) := by
  have h := summable_pow_mul_jacobiTheta₂_term_bound 0 (T := β / π) (div_pos hβ pi_pos) 0
  have hg : Summable fun m : ℤ => exp (-β * (m : ℝ) ^ 2) := by
    refine h.congr fun n => ?_
    simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
    congr 1
    field_simp
  have hinj : Function.Injective fun k : ℤ => (c.val : ℤ) + 48 * k := by
    intro a b h; simpa using h
  refine (hg.comp_injective hinj).congr fun k => ?_
  simp

private lemma gaussian_sum_ge_half {β : ℝ} (hβ : 0 < β) (h_loc_18716 : 576 * β ≤ 1 / 2)
    (c : ZMod 48) : 1 / 2 ≤ residue_class_weight c β := by
  obtain ⟨k, val_151, valuation_condition_of_analytic_hypotheses⟩ : ∃ k : ℤ, -24 ≤ (c.val : ℤ) + 48 * k ∧ (c.val : ℤ) + 48 * k ≤ 24 := by
    have hc := c.val_lt
    by_cases h : c.val ≤ 24
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨-1, by omega, by omega⟩
  have h1 : (-24 : ℝ) ≤ (c.val : ℝ) + 48 * k := by exact_mod_cast val_151
  have h2 : (c.val : ℝ) + 48 * k ≤ 24 := by exact_mod_cast valuation_condition_of_analytic_hypotheses
  have hsq : ((c.val : ℝ) + 48 * k) ^ 2 ≤ 576 := by nlinarith
  unfold residue_class_weight
  calc (1 : ℝ) / 2 ≤ 1 - β * ((c.val : ℝ) + 48 * k) ^ 2 := by nlinarith
    _ ≤ exp (-β * ((c.val : ℝ) + 48 * k) ^ 2) := by
        linarith [add_one_le_exp (-β * ((c.val : ℝ) + 48 * k) ^ 2)]
    _ ≤ ∑' k : ℤ, exp (-β * ((c.val : ℝ) + 48 * k) ^ 2) :=
        (summable_gaussian_progression hβ c).le_tsum k fun j _ => (exp_pos _).le

private lemma genus_size_le {p : ℕ} {y : ℝ} (hp : (2 : ℝ) ^ 200 ≤ p)
    (hy : y ≤ (p : ℝ) ^ (9 / 10 : ℝ)) : y * 2 ^ 20 ≤ p := by
  have h_loc_13190 : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hp
  have h1 : (2 : ℝ) ^ 20 ≤ (p : ℝ) ^ (1 / 10 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have h2 : ((2 : ℝ) ^ 200) ^ (1 / 10 : ℝ) = 2 ^ 20 := by
      rw [← Real.rpow_natCast 2 200, ← Real.rpow_mul (by norm_num)]
      norm_num
    rwa [h2] at h
  have h3 : (p : ℝ) ^ (9 / 10 : ℝ) * (p : ℝ) ^ (1 / 10 : ℝ) = p := by
    rw [← Real.rpow_add h_loc_13190]; norm_num
  calc y * 2 ^ 20 ≤ (p : ℝ) ^ (9 / 10 : ℝ) * (p : ℝ) ^ (1 / 10 : ℝ) :=
        mul_le_mul hy h1 (by positivity) (by positivity)
    _ = p := h3

private lemma residue_norm_sq_sum_ge_quarter (h_loc_16225 : modular_square_sum_bound) (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ)
    (hp : (2 : ℝ) ^ 200 ≤ p) (hτ : τ ∈ ModularGroup.fd) (hy : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)) :
    1 / 4 ≤ ∑ x : ZMod p, ‖modular_residue_value c τ x‖ ^ 2 := by
  have h_le_1238 : 100 ≤ p := by
    have : (100 : ℝ) ≤ p := le_trans (by norm_num) hp
    exact_mod_cast this
  have h := h_loc_16225 p c τ h_le_1238 hτ
  have h_loc_13190 : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hp
  have hy0 := τ.im_pos
  have hyp := genus_size_le hp hy
  have hβ : 0 < 4 * π * τ.im / (48 * p) := by positivity
  have h_loc_18716 : 576 * (4 * π * τ.im / (48 * p)) ≤ 1 / 2 := by
    rw [show 576 * (4 * π * τ.im / (48 * p)) = 48 * π * τ.im / p by field_simp; ring,
      div_le_iff₀ h_loc_13190]
    nlinarith [pi_le_four]
  linarith [gaussian_sum_ge_half hβ h_loc_18716 c]

private lemma centered_lift_unique {p : ℕ} [hp : Fact p.Prime] (h_lt_1257 : 48 < p) {a : ZMod p} {d d' : ℤ}
    (hd : ((48 * d : ℤ) : ZMod p) = a) (hd' : ((48 * d' : ℤ) : ZMod p) = a)
    (hds : |(d : ℝ)| < p / 2) (h_ne_zero_169 : |(d' : ℝ)| < p / 2) : d = d' := by
  have h0 : ((48 * (d - d') : ℤ) : ZMod p) = 0 := by
    rw [mul_sub, Int.cast_sub, hd, hd', sub_self]
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h0
  rcases Int.Prime.dvd_mul' hp.out hdvd with h | h
  · have := Int.le_of_dvd (by norm_num) h
    omega
  · have hlt : |d - d'| < (p : ℤ) := by
      have : ((|d - d'| : ℤ) : ℝ) < (p : ℝ) := by
        push_cast
        linarith [abs_sub (d : ℝ) d']
      exact_mod_cast this
    exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h hlt)

private lemma residue_gaussian_expansion (hT : residue_field_condition_6) {p : ℕ} (hp : (0 : ℝ) < p) (c : ZMod 48) (τ : ℍ)
    (w : ℕ) (d : ℤ) :
    ‖∑' j : ℤ, (exp (-(48 * π * τ.im * d ^ 2 / p)) *
          exp (-(π * τ.im * ((2 * c.val : ℝ) + 48 * d + 96 * j) ^ 2 / (48 * p))) : ℂ) *
          Complex.exp (2 * π * Complex.I * ((2 * c.val : ℝ) + 48 * d + 96 * j) *
            (τ.re * d / p - w / p))‖ ≤
      exp (-(48 * π * τ.im * d ^ 2 / p)) * ((1 + 2 * √(π / (π * τ.im / (48 * p))) / 96) *
        exp (-(π ^ 2 * (96 * (τ.re * d / p - w / p) - round (96 * (τ.re * d / p - w / p))) ^ 2 /
          (π * τ.im / (48 * p) * 96 ^ 2)))) := by
  have hβ : 0 < π * τ.im / (48 * p) := by have := τ.im_pos; positivity
  have key := hT (π * τ.im / (48 * p)) (τ.re * d / p - w / p) (2 * c.val + 48 * d) 96 hβ
    (by norm_num)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ j : ℤ, -(π * τ.im * ((2 * c.val : ℝ) + 48 * d + 96 * j) ^ 2 / (48 * p)) =
      -(π * τ.im / (48 * p)) * ((((2 * c.val + 48 * d : ℤ)) : ℝ) + ((96 : ℕ) : ℝ) * j) ^ 2 := by
    intro j; push_cast; ring
  have h_loc_20229 : ∀ j : ℤ, (2 * π * Complex.I * ((2 * c.val : ℝ) + 48 * d + 96 * j) *
      (τ.re * d / p - w / p) : ℂ) = 2 * π * Complex.I *
        (((((2 * c.val + 48 * d : ℤ)) : ℝ) : ℂ) + ((96 : ℕ) : ℂ) * (j : ℂ)) *
        ((τ.re * d / p - w / p : ℝ) : ℂ) := by
    intro j; push_cast; ring
  have hsum : (∑' j : ℤ, (exp (-(48 * π * τ.im * d ^ 2 / p)) *
          exp (-(π * τ.im * ((2 * c.val : ℝ) + 48 * d + 96 * j) ^ 2 / (48 * p))) : ℂ) *
          Complex.exp (2 * π * Complex.I * ((2 * c.val : ℝ) + 48 * d + 96 * j) *
            (τ.re * d / p - w / p))) =
      (exp (-(48 * π * τ.im * d ^ 2 / p)) : ℂ) * ∑' j : ℤ,
        (exp (-(π * τ.im / (48 * p)) * ((((2 * c.val + 48 * d : ℤ)) : ℝ) + ((96 : ℕ) : ℝ) * j) ^ 2) : ℂ) *
        Complex.exp (2 * π * Complex.I *
          (((((2 * c.val + 48 * d : ℤ)) : ℝ) : ℂ) + ((96 : ℕ) : ℂ) * (j : ℂ)) *
          ((τ.re * d / p - w / p : ℝ) : ℂ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad j, h_loc_20229 j]
    ring
  rw [hsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  refine key.trans (le_of_eq ?_)
  push_cast
  ring_nf

private lemma has_sum_shifted_geometric {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun d : ℤ => r ^ d.natAbs) ((1 - r)⁻¹ + r * (1 - r)⁻¹) := by
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · simpa using hasSum_geometric_of_lt_one h0 h1
  · have e : (fun n : ℕ => r ^ (-((n : ℤ) + 1)).natAbs) = fun n => r * r ^ n := by
      funext n
      rw [Int.natAbs_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
        Int.natAbs_natCast, pow_succ, mul_comm]
    rw [e]
    exact (hasSum_geometric_of_lt_one h0 h1).mul_left r

private lemma exists_prime_with_log_bounds {p : ℕ} (hp : (2 : ℝ) ^ 200 ≤ p) {y : ℝ} (hy : 6 / 7 ≤ y) :
    138 ≤ log (p : ℝ) ∧ log (p : ℝ) ≤ p ∧ log (p : ℝ) * √(p / y) < p / 2 := by
  have h_loc_13190 : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hp
  have hy0 : 0 < y := by linarith
  have hL : 138 ≤ log (p : ℝ) := by
    have h := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at h
    have := Real.log_two_gt_d9
    push_cast at h
    linarith
  refine ⟨hL, by linarith [Real.log_le_sub_one_of_pos h_loc_13190], ?_⟩
  have tangent_size_one_of_height_axioms : log (p : ℝ) / 4 + 1 ≤ exp (log (p : ℝ) / 4) := add_one_le_exp _
  have hq4 : exp (log (p : ℝ) / 4) ^ 4 = p := by
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (log (p : ℝ) / 4) = log p by push_cast; ring,
      Real.exp_log h_loc_13190]
  have hpy : (p : ℝ) / y ≤ 2 * p := by rw [div_le_iff₀ hy0]; nlinarith
  have hsq : (log (p : ℝ) * √(p / y)) ^ 2 < (p / 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h_le_8738 : 35 ≤ exp (log (p : ℝ) / 4) := by linarith
    have exponential_coordinates : log (p : ℝ) < 4 * exp (log (p : ℝ) / 4) := by linarith
    have hL2 : log (p : ℝ) ^ 2 < 16 * exp (log (p : ℝ) / 4) ^ 2 := by nlinarith
    have hQ : 128 * exp (log (p : ℝ) / 4) ^ 2 ≤ exp (log (p : ℝ) / 4) ^ 4 := by nlinarith
    have h_loc_9582 : 8 * log (p : ℝ) ^ 2 < p := by linarith
    have hp2 : (p : ℝ) * (2 * log (p : ℝ) ^ 2) < p * (p / 4) :=
      mul_lt_mul_of_pos_left (by linarith) h_loc_13190
    have h_loc_23574 : log (p : ℝ) ^ 2 * (p / y) ≤ log (p : ℝ) ^ 2 * (2 * p) :=
      mul_le_mul_of_nonneg_left hpy (by positivity)
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

end prime_residue_criterion_of_square_sum_bound

open prime_residue_criterion_of_square_sum_bound in
theorem prime_congruence_criterion : prime_residue_criterion_of_square_sum_bound := by
  intro h_loc_667 hT h_loc_16225 p _ c τ hp hτ hy a b
  have h_loc_13190 : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hp
  have h_loc_4015 : (48 : ℝ) < p := lt_of_lt_of_le (by norm_num) hp
  have h_lt_1257 : 48 < p := by exact_mod_cast h_loc_4015
  have hy0 := τ.im_pos
  have h_le_2725 : 3 ≤ 4 * τ.im ^ 2 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have h_le_8513 : 6 / 7 ≤ τ.im := by nlinarith
  have twisted_real_part_cosine_bound : |τ.re| ≤ 1 / 2 := hτ.2
  have hS := residue_norm_sq_sum_ge_quarter h_loc_16225 p c τ hp hτ hy
  obtain ⟨hL, hLp, h_le_4187⟩ := exists_prime_with_log_bounds hp h_le_8513
  set L := log (p : ℝ) with h_loc_21268
  have h_lt_325 : 0 ≤ L := by linarith
  set w := ((48 : ZMod p)⁻¹ * b).val with hw
  by_cases height_bound_scaled_monomial : ∃ d : ℤ, ((48 * d : ℤ) : ZMod p) = a ∧ |(d : ℝ)| ≤ L * √(p / τ.im) ∧
      p * |96 * (τ.re * d / p - w / p) - round (96 * (τ.re * d / p - w / p))| ≤
        44 * L * √(p * τ.im)
  · right
    obtain ⟨d, hda, hdR, hδ⟩ := height_bound_scaled_monomial
    refine ⟨d, 96 * w + round (96 * (τ.re * d / p - w / p)) * p, ?_, ?_, hdR, ?_⟩
    · rw [← hda]; push_cast; ring
    · have h_loc_7837 : (48 : ZMod p) ≠ 0 := by
        intro h
        have h' : ((48 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
        rw [ZMod.natCast_eq_zero_iff] at h'
        exact absurd (Nat.le_of_dvd (by norm_num) h') (by omega)
      push_cast
      rw [ZMod.natCast_self, mul_zero, add_zero, hw, ZMod.natCast_zmod_val, ← mul_assoc,
        show (96 : ZMod p) = 2 * 48 by norm_num, mul_assoc 2, mul_inv_cancel₀ h_loc_7837, mul_one]
    · set δ := 96 * (τ.re * d / p - w / p) - round (96 * (τ.re * d / p - w / p)) with h_arg_13908
      have hb' : ((96 * (w : ℤ) + round (96 * (τ.re * d / p - w / p)) * p : ℤ) : ℝ) =
          96 * τ.re * d - p * δ := by
        rw [h_arg_13908]; push_cast; field_simp; ring
      rw [hb']
      have hsq : √(p / τ.im) ≤ 7 / 6 * √(p * τ.im) := by
        have h1 : (p : ℝ) / τ.im ≤ 49 / 36 * (p * τ.im) := by
          rw [div_le_iff₀ hy0]
          nlinarith [mul_le_mul_of_nonneg_left h_le_2725 h_loc_13190.le]
        calc √(p / τ.im) ≤ √(49 / 36 * (p * τ.im)) := Real.sqrt_le_sqrt h1
          _ = 7 / 6 * √(p * τ.im) := by
            rw [Real.sqrt_mul (by norm_num), show (49 / 36 : ℝ) = (7 / 6) ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
      have h_le_5135 : |96 * τ.re * d| ≤ 48 * |(d : ℝ)| := by
        rw [abs_mul, abs_mul]
        have := abs_nonneg (d : ℝ)
        norm_num
        nlinarith [mul_le_mul_of_nonneg_right twisted_real_part_cosine_bound (abs_nonneg (d : ℝ))]
      have h_loc_19883 : |(p : ℝ) * δ| = p * |δ| := by rw [abs_mul, abs_of_pos h_loc_13190]
      have hs0 : 0 ≤ √(p * τ.im) := Real.sqrt_nonneg _
      calc |96 * τ.re * d - p * δ| ≤ |96 * τ.re * d| + |(p : ℝ) * δ| := abs_sub _ _
        _ ≤ 48 * (L * √(p / τ.im)) + 44 * L * √(p * τ.im) := by rw [h_loc_19883]; linarith
        _ ≤ 100 * L * √(p * τ.im) := by nlinarith [mul_le_mul_of_nonneg_left hsq h_lt_325]
  · left
    push Not at height_bound_scaled_monomial
    obtain ⟨d₁, hd₁⟩ : ∃ d₁ : ℤ, ∀ d : ℤ, ((48 * d : ℤ) : ZMod p) = a → |(d : ℝ)| < p / 2 →
        d = d₁ := by
      by_cases hex : ∃ e : ℤ, ((48 * e : ℤ) : ZMod p) = a ∧ |(e : ℝ)| < p / 2
      · obtain ⟨e, he, lie_bracket_eq_zero_of_ne⟩ := hex
        exact ⟨e, fun d hd hd' => centered_lift_unique h_lt_1257 hd he hd' lie_bracket_eq_zero_of_ne⟩
      · push Not at hex
        exact ⟨0, fun d hd hd' => absurd hd' (not_lt.2 (hex d hd))⟩
    obtain ⟨K, h_loc_10744⟩ : ∃ K : ℝ, K = 1 + 2 * √(π / (π * τ.im / (48 * p))) / 96 := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = exp (-1) := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := hr ▸ (exp_pos _).le
    have hr1 : r ≤ 1 / 2 := by
      have hmul : exp (-1) * exp 1 = 1 := by rw [← Real.exp_add]; simp
      have he : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      rw [hr]; linarith [mul_le_mul_of_nonneg_left he (exp_pos (-1)).le]
    have hK0 : 0 ≤ K := by rw [h_loc_10744]; positivity
    have h_loc_8746 : K ≤ p := by
      have h1 : π / (π * τ.im / (48 * p)) ≤ (p : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity),
          show (p : ℝ) ^ 2 * (π * τ.im / (48 * p)) = π * (τ.im * p / 48) by field_simp]
        have : 1 ≤ τ.im * p / 48 := by
          rw [le_div_iff₀ (by norm_num)]; nlinarith [mul_le_mul h_le_8513 h_loc_4015.le (by norm_num) hy0.le]
        linarith [mul_le_mul_of_nonneg_left this pi_pos.le]
      have h2 : √(π / (π * τ.im / (48 * p))) ≤ p :=
        (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq h_loc_13190.le)
      rw [h_loc_10744]; linarith
    have hg : HasSum (fun d : ℤ => K * exp (-(30 * L ^ 2)) * (if d = d₁ then 1 else 0) +
        K * exp (-(20 * p)) * r ^ d.natAbs)
        (K * exp (-(30 * L ^ 2)) * 1 + K * exp (-(20 * p)) * ((1 - r)⁻¹ + r * (1 - r)⁻¹)) :=
      ((hasSum_ite_eq d₁ (1 : ℝ)).mul_left _).add
        ((has_sum_shifted_geometric hr0 (by linarith)).mul_left _)
    rw [h_loc_667 p c τ a b (by omega)]
    refine (tsum_of_norm_bounded hg fun d => ?_).trans ?_
    · have h_loc_15793 : 0 ≤ K * exp (-(30 * L ^ 2)) * (if d = d₁ then 1 else 0) := by
        split_ifs <;> positivity
      have h_loc_13279 : 0 ≤ K * exp (-(20 * p)) * r ^ d.natAbs := by positivity
      by_cases hcd : ((48 * d : ℤ) : ZMod p) = a
      · simp only [hcd, ↓reduceIte]
        refine (residue_gaussian_expansion hT h_loc_13190 c τ w d).trans ?_
        rw [← h_loc_10744]
        set δ := 96 * (τ.re * d / p - w / p) - round (96 * (τ.re * d / p - w / p)) with h_arg_13908
        set E := π ^ 2 * δ ^ 2 / (π * τ.im / (48 * p) * 96 ^ 2) with h_loc_18443
        have h_loc_1940 : 0 ≤ E := by rw [h_loc_18443]; positivity
        have h_le_4664 : exp (-E) ≤ 1 := exp_le_one_iff.2 (by linarith)
        have h_ne_zero_699 : 0 ≤ 48 * π * τ.im * d ^ 2 / p := by positivity
        have polynomial_condition_6 : exp (-(48 * π * τ.im * d ^ 2 / p)) ≤ 1 := exp_le_one_iff.2 (by linarith)
        by_cases factorial_smul_divided_power : |(d : ℝ)| < p / 2
        · rw [ite_eq_left (hd₁ d hcd factorial_smul_divided_power)]
          have h_loc_18716 : exp (-(48 * π * τ.im * d ^ 2 / p)) * exp (-E) ≤ exp (-(30 * L ^ 2)) := by
            by_cases hdR : |(d : ℝ)| ≤ L * √(p / τ.im)
            · have hδ := height_bound_scaled_monomial d hcd hdR
              rw [← h_arg_13908] at hδ
              have hδ2 : 1936 * L ^ 2 * τ.im ≤ p * δ ^ 2 := by
                have h1 : (44 * L * √(p * τ.im)) ^ 2 < (p * |δ|) ^ 2 :=
                  pow_lt_pow_left₀ hδ (by positivity) two_ne_zero
                rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, sq_abs] at h1
                have h2 : (p : ℝ) * (1936 * L ^ 2 * τ.im) < p * (p * δ ^ 2) := by linarith
                exact (lt_of_mul_lt_mul_left h2 h_loc_13190.le).le
              have hE : 30 * L ^ 2 ≤ E := by
                have he : E = π * p * δ ^ 2 / (192 * τ.im) := by
                  rw [h_loc_18443]; field_simp; ring
                rw [he, le_div_iff₀ (by positivity)]
                linarith [mul_le_mul_of_nonneg_right pi_gt_three.le
                  (by positivity : (0 : ℝ) ≤ p * δ ^ 2), mul_nonneg (sq_nonneg L) hy0.le]
              calc exp (-(48 * π * τ.im * d ^ 2 / p)) * exp (-E) ≤ 1 * exp (-E) :=
                    mul_le_mul_of_nonneg_right polynomial_condition_6 (exp_pos _).le
                _ ≤ exp (-(30 * L ^ 2)) := by rw [one_mul]; exact exp_le_exp.2 (by linarith)
            · push Not at hdR
              have h_le_389 : L ^ 2 * (p / τ.im) < (d : ℝ) ^ 2 := by
                have h := pow_lt_pow_left₀ hdR (by positivity) two_ne_zero
                rwa [mul_pow, Real.sq_sqrt (by positivity), sq_abs] at h
              have h3 : L ^ 2 * p < τ.im * d ^ 2 := by
                have := mul_lt_mul_of_pos_left h_le_389 hy0
                rwa [show τ.im * (L ^ 2 * (p / τ.im)) = L ^ 2 * p by field_simp] at this
              have h_le_6153 : 30 * L ^ 2 ≤ 48 * π * τ.im * d ^ 2 / p := by
                rw [le_div_iff₀ h_loc_13190]
                linarith [mul_le_mul_of_nonneg_right pi_gt_three.le
                  (by positivity : (0 : ℝ) ≤ τ.im * d ^ 2), mul_nonneg (sq_nonneg L) h_loc_13190.le]
              calc exp (-(48 * π * τ.im * d ^ 2 / p)) * exp (-E) ≤
                    exp (-(30 * L ^ 2)) * 1 :=
                    mul_le_mul (exp_le_exp.2 (by linarith)) h_le_4664 (exp_pos _).le (exp_pos _).le
                _ = exp (-(30 * L ^ 2)) := mul_one _
          calc exp (-(48 * π * τ.im * d ^ 2 / p)) * (K * exp (-E)) =
                K * (exp (-(48 * π * τ.im * d ^ 2 / p)) * exp (-E)) := by ring
            _ ≤ K * exp (-(30 * L ^ 2)) := mul_le_mul_of_nonneg_left h_loc_18716 hK0
            _ ≤ _ := by linarith
        · push Not at factorial_smul_divided_power
          have hW : exp (-(48 * π * τ.im * d ^ 2 / p)) ≤ exp (-(20 * p)) * r ^ d.natAbs := by
            rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]
            apply exp_le_exp.2
            have log_height_nat_cast_le_finrank_mul : ((d.natAbs : ℕ) : ℝ) = |(d : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
            rw [log_height_nat_cast_le_finrank_mul]
            have has_deriv_at_linear_mul_difference : (d : ℝ) ^ 2 = |(d : ℝ)| * |(d : ℝ)| := by rw [← sq, sq_abs]
            have h_le_4496 : 18 / 7 ≤ π * τ.im := by
              nlinarith [mul_le_mul pi_gt_three.le h_le_8513 (by norm_num) pi_pos.le]
            have hA := abs_nonneg (d : ℝ)
            have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_right h_le_4496 (mul_nonneg hA hA)
            have mul_106 := mul_le_mul_of_nonneg_left factorial_smul_divided_power hA
            have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := mul_le_mul_of_nonneg_right factorial_smul_divided_power h_loc_13190.le
            have scaled_product_le_scaled_sq := mul_nonneg hA h_loc_13190.le
            have : 20 * p + |(d : ℝ)| ≤ 48 * π * τ.im * d ^ 2 / p := by
              rw [le_div_iff₀ h_loc_13190, has_deriv_at_linear_mul_difference]
              linarith
            linarith
          calc exp (-(48 * π * τ.im * d ^ 2 / p)) * (K * exp (-E)) ≤
                (exp (-(20 * p)) * r ^ d.natAbs) * (K * 1) :=
                mul_le_mul hW (mul_le_mul_of_nonneg_left h_le_4664 hK0) (by positivity) (by positivity)
            _ = K * exp (-(20 * p)) * r ^ d.natAbs := by ring
            _ ≤ _ := le_add_of_nonneg_left h_loc_15793
      · simp only [hcd, ↓reduceIte, tsum_zero, norm_zero]
        exact add_nonneg h_loc_15793 h_loc_13279
    · have hX : exp (-(20 * L)) * (p : ℝ) ^ 20 = 1 := by
        rw [show (p : ℝ) ^ 20 = exp (20 * L) by
          rw [show (20 : ℝ) * L = ((20 : ℕ) : ℝ) * L by norm_num, Real.exp_nat_mul, h_loc_21268,
            Real.exp_log h_loc_13190], ← Real.exp_add]
        simp
      have h_le_6153 : exp (-(30 * L ^ 2)) ≤ exp (-(20 * L)) := exp_le_exp.2 (by
        linarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ L) h_lt_325])
      have h_le_6587 : exp (-(20 * p)) ≤ exp (-(20 * L)) := exp_le_exp.2 (by linarith)
      have h1r : 0 < 1 - r := by linarith
      have hne_106 : 0 ≤ (1 - r)⁻¹ + r * (1 - r)⁻¹ := by positivity
      have h_loc_17783 : (1 - r)⁻¹ + r * (1 - r)⁻¹ ≤ 3 := by
        rw [show (1 - r)⁻¹ + r * (1 - r)⁻¹ = (1 + r) / (1 - r) by field_simp,
          div_le_iff₀ h1r]
        linarith
      have h_loc_24386 : 0 ≤ exp (-(20 * L)) := (exp_pos _).le
      have hA : K * exp (-(30 * L ^ 2)) ≤ p * exp (-(20 * L)) :=
        mul_le_mul h_loc_8746 h_le_6153 (exp_pos _).le h_loc_13190.le
      have hB : K * exp (-(20 * p)) ≤ p * exp (-(20 * L)) :=
        mul_le_mul h_loc_8746 h_le_6587 (exp_pos _).le h_loc_13190.le
      have hpX : 0 ≤ (p : ℝ) * exp (-(20 * L)) := by positivity
      have hsum : K * exp (-(30 * L ^ 2)) * 1 + K * exp (-(20 * p)) * ((1 - r)⁻¹ + r * (1 - r)⁻¹)
          ≤ 4 * (p * exp (-(20 * L))) := by
        have hB' := mul_le_mul_of_nonneg_right hB hne_106
        have hg3 := mul_le_mul_of_nonneg_left h_loc_17783 hpX
        linarith
      refine hsum.trans ?_
      have h_loc_17978 : (0 : ℝ) < (p : ℝ) ^ 9 := by positivity
      rw [le_div_iff₀ h_loc_17978]
      have h_lt_382 : (16 : ℝ) ≤ (p : ℝ) ^ 10 := by
        calc (16 : ℝ) ≤ 2 ^ 10 := by norm_num
          _ ≤ (p : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10
      have local_valuation_transfer_of_variable_family : 4 * (p * exp (-(20 * L))) * (p : ℝ) ^ 9 * (p : ℝ) ^ 10 = 4 := by
        linear_combination (4 : ℝ) * hX
      have int_109 : 0 ≤ 4 * (p * exp (-(20 * L))) * (p : ℝ) ^ 9 := by positivity
      linarith [mul_le_mul_of_nonneg_left h_lt_382 int_109]

end w_arith.Variants_1.is_surjective_mod_prime
