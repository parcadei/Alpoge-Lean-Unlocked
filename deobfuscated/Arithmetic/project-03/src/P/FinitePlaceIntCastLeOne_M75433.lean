module
public import P.PadicCoordinateEval_M99718

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial w_arith.V AbcStatement_1 Corollaries_1.Curves_1
private lemma finite_place_int_cast_le_one_2 (w : FinitePlace ℚ) (z : ℤ) : w (z : ℚ) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (map_one w) (map_neg_eq_map w)
    (fun a b => FinitePlace.add_le w a b)

private lemma abs_le_max_of_dvd (w : FinitePlace ℚ) {h_arg_5026 h_arg_6342 R : ℤ}
    (height_ratio_le : ∀ q : ℤ, q ∣ h_arg_5026 → q ∣ h_arg_6342 → q ∣ R) : w (R : ℚ) ≤ max (w (h_arg_5026 : ℚ)) (w (h_arg_6342 : ℚ)) := by
  obtain ⟨k, hk⟩ := height_ratio_le _ (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)
  have hb : ((Int.gcd h_arg_5026 h_arg_6342 : ℤ) : ℚ) = h_arg_5026 * h_arg_5026.gcdA h_arg_6342 + h_arg_6342 * h_arg_5026.gcdB h_arg_6342 := by
    exact_mod_cast Int.gcd_eq_gcd_ab h_arg_5026 h_arg_6342
  calc w (R : ℚ) = w ((Int.gcd h_arg_5026 h_arg_6342 : ℤ) : ℚ) * w (k : ℚ) := by rw [hk, Int.cast_mul, map_mul]
    _ ≤ w ((Int.gcd h_arg_5026 h_arg_6342 : ℤ) : ℚ) * 1 :=
      mul_le_mul_of_nonneg_left (finite_place_int_cast_le_one_2 w k) (apply_nonneg                 w _)
    _ = w ((h_arg_5026 : ℚ) * h_arg_5026.gcdA h_arg_6342 + h_arg_6342 * h_arg_5026.gcdB h_arg_6342) := by rw [mul_one, hb]
    _ ≤ max (w ((h_arg_5026 : ℚ) * h_arg_5026.gcdA h_arg_6342)) (w ((h_arg_6342 : ℚ) * h_arg_5026.gcdB h_arg_6342)) := FinitePlace.add_le w _ _
    _ ≤ max (w (h_arg_5026 : ℚ)) (w (h_arg_6342 : ℚ)) := by
      rw [map_mul, map_mul]
      exact max_le_max (mul_le_of_le_one_right (apply_nonneg w _)           (finite_place_int_cast_le_one_2 w _))
        (mul_le_of_le_one_right (apply_nonneg w _) (finite_place_int_cast_le_one_2                 w _))

private lemma finite_place_factors_eq_one (w : FinitePlace ℚ) {a b : ℤ} (h : w ((a : ℚ) * b) = 1) :
    w (a : ℚ) = 1 ∧ w (b : ℚ) = 1 := by
  rw [map_mul] at h
  have ha := finite_place_int_cast_le_one_2 w a
  have hb := finite_place_int_cast_le_one_2 w b
  have ha0 := apply_nonneg w (a : ℚ)
  have analytic_polynomial_condition_of_special_linear := apply_nonneg w (b : ℚ)
  exact ⟨le_antisymm ha (by nlinarith), le_antisymm hb (by nlinarith)⟩

private lemma finite_place_add_one_eq_one_1 (w : FinitePlace ℚ) {a : ℤ} (h : w (a : ℚ) ≠ 1) : w ((a : ℚ) + 1) = 1 := by
  have hna : IsNonarchimedean (w : ℚ → ℝ) := fun u v => FinitePlace.add_le w u v
  have hlt : w (a : ℚ) < w 1 := by rw [map_one]; exact lt_of_le_of_ne (finite_place_int_cast_le_one_2 w a) h
  rw [hna.add_eq_right_of_lt (map_neg_eq_map w) hlt, map_one]

private lemma elliptic_local_estimate (w : FinitePlace ℚ) {x y h_arg_5026 h_arg_6342 c R : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hR : R ≠ 0) (h_loc_7119 : x * h_arg_5026 + y * h_arg_6342 = c) (height_ratio_le : ∀ q : ℤ, q ∣ h_arg_5026 → q ∣ h_arg_6342 → q ∣ R) :
    ∃ i : Fin 4, ![(h_arg_6342 : ℚ) / x, -h_arg_5026 / y, h_arg_6342 / (x + 1), -h_arg_5026 / (y + 1)] i ≠ 0 ∧
      (w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) = 1) ∧
      Real.log (w (R : ℚ)) ≤ Real.log (w (![(h_arg_6342 : ℚ) / x, -h_arg_5026 / y, h_arg_6342 / (x + 1), -h_arg_5026 / (y + 1)] i)) := by
  suffices h : ∃ i : Fin 4, (w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) = 1) ∧
      w (R : ℚ) ≤ w (![(h_arg_6342 : ℚ) / x, -h_arg_5026 / y, h_arg_6342 / (x + 1), -h_arg_5026 / (y + 1)] i) by
    obtain ⟨i, hu, hle⟩ := h
    have h_loc_17074 : 0 < w (R : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hR)
    exact ⟨i, FinitePlace.pos_iff.1 (h_loc_17074.trans_le hle), hu, Real.log_le_log h_loc_17074 hle⟩
  have hxw : 0 < w (x : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hx)
  have hyw : 0 < w (y : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hy)
  have hx1 := finite_place_int_cast_le_one_2 w x
  have hy1 := finite_place_int_cast_le_one_2 w y
  have hR1 := finite_place_int_cast_le_one_2 w R
  by_cases hc : w (c : ℚ) = 1
  · have hsum : (c : ℚ) = x * h_arg_5026 + y * h_arg_6342 := by exact_mod_cast h_loc_7119.symm
    have hle := FinitePlace.add_le w ((x : ℚ) * h_arg_5026)   ((y : ℚ) * h_arg_6342)
    rw [← hsum, hc] at hle
    have hX : w ((x : ℚ) * h_arg_5026) ≤ 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hx1 (apply_nonneg  w _)).trans
        ((one_mul _).trans_le (finite_place_int_cast_le_one_2                     w _))
    have hY : w ((y : ℚ) * h_arg_6342) ≤ 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hy1 (apply_nonneg  w _)).trans
        ((one_mul _).trans_le (finite_place_int_cast_le_one_2                     w _))
    have bounded_field_representation_one : w ((x : ℚ) * h_arg_5026) = 1 ∨ w ((y : ℚ)  * h_arg_6342) = 1 := by
      by_contra! h
      have := max_lt (lt_of_le_of_ne hX h.1) (lt_of_le_of_ne hY h.2)
      linarith
    rcases bounded_field_representation_one with h | h
    · obtain ⟨hxu, h_diff_47⟩ := finite_place_factors_eq_one                     w h
      by_cases h_loc_99 : w (y : ℚ) = 1
      · refine ⟨1, fun _ => h_loc_99, ?_⟩
        show w (R : ℚ) ≤ w (-(h_arg_5026 : ℚ) / y)
        rw [neg_div, map_neg_eq_map, map_div₀, h_diff_47,    h_loc_99, div_one]
        exact hR1
      · have hy' := finite_place_add_one_eq_one_1 w h_loc_99
        refine ⟨3, fun _ => by simpa using hy', ?_⟩
        show w (R : ℚ) ≤ w (-(h_arg_5026 : ℚ) / (y + 1))
        rw [neg_div, map_neg_eq_map, map_div₀, h_diff_47,    hy', div_one]
        exact hR1
    · obtain ⟨h_loc_99, h_loc_10489⟩ := finite_place_factors_eq_one                 w h
      by_cases hxu : w (x : ℚ) = 1
      · refine ⟨0, fun _ => hxu, ?_⟩
        show w (R : ℚ) ≤ w ((h_arg_6342 : ℚ) / x)
        rw [map_div₀, h_loc_10489, hxu, div_one]
        exact hR1
      · have hx' := finite_place_add_one_eq_one_1 w hxu
        refine ⟨2, fun _ => by simpa using hx', ?_⟩
        show w (R : ℚ) ≤ w ((h_arg_6342 : ℚ) / (x + 1))
        rw [map_div₀, h_loc_10489, hx', div_one]
        exact hR1
  · have key := abs_le_max_of_dvd w height_ratio_le
    by_cases hxy : w (h_arg_5026 : ℚ) ≤ w (h_arg_6342 : ℚ)
    · refine ⟨0, fun h => absurd h hc, ?_⟩
      show w (R : ℚ) ≤ w ((h_arg_6342 : ℚ) / x)
      rw [map_div₀]
      exact (key.trans (max_le hxy le_rfl)).trans (le_div_self (apply_nonneg w _) hxw hx1)
    · refine ⟨1, fun h => absurd h hc, ?_⟩
      show w (R : ℚ) ≤ w (-(h_arg_5026 : ℚ) / y)
      rw [neg_div, map_neg_eq_map, map_div₀]
      exact (key.trans (max_le le_rfl (le_of_not_ge hxy))).trans (le_div_self (apply_nonneg w _) hyw hy1)

private lemma exists_four_term_index {n : ℕ} (hn : 1 ≤ n) {x y h_arg_5026 h_arg_6342 : ℤ} {B : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h_loc_14348 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(h_arg_5026 : ℝ)| |(h_arg_6342 : ℝ)|) :
    ∃ i : Fin 4, ![(h_arg_6342 : ℚ) / x, -h_arg_5026 / y, h_arg_6342 / (x + 1), -h_arg_5026 / (y + 1)] i ≠ 0 ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B ≤
      Real.log |(((![(h_arg_6342 : ℚ) / x, -h_arg_5026 / y, h_arg_6342 / (x + 1), -h_arg_5026 / (y + 1)] i : ℚ)) : ℝ)| := by
  have hxa : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hx
  have hya : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast Int.one_le_abs hy
  have h_loc_19113 : |(x : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_left _ _
  have h_mem_436 : |(y : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_right _ _
  have hM1 : (1 : ℝ) ≤ max |(x : ℝ)| |(y : ℝ)| := hxa.trans h_loc_19113
  have first_period_eq : (0 : ℝ) < max |(x : ℝ)| |(y : ℝ)| := zero_lt_one.trans_le hM1
  have hne_106 : (0 : ℝ) ≤ max |(h_arg_5026 : ℝ)| |(h_arg_6342 : ℝ)| := le_max_of_le_left (abs_nonneg _)
  have h_lt_646 : 0 < B * max |(h_arg_5026 : ℝ)| |(h_arg_6342 : ℝ)| := zero_lt_one.trans_le ((one_le_pow₀ hM1).trans h_loc_14348)
  have hG : (0 : ℝ) < max |(h_arg_5026 : ℝ)| |(h_arg_6342 : ℝ)| := by
    rcases hne_106.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at h_lt_646; exact absurd h_lt_646 (lt_irrefl 0)
  have hB : 0 < B := by
    by_contra! h
    nlinarith
  have exh_100 : ((n : ℝ) - 1) * Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
      Real.log B + Real.log (max |(h_arg_5026 : ℝ)| |(h_arg_6342 : ℝ)|) := by
    have h := Real.log_le_log (pow_pos first_period_eq _) h_loc_14348
    rw [Real.log_pow, Real.log_mul hB.ne' hG.ne', Nat.cast_sub hn, Nat.cast_one] at h
    exact h
  have main : ∀ t : ℝ, max |(h_arg_5026 : ℝ)| |(h_arg_6342 : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ t →
      ((n : ℝ) - 2) * Real.log (max |(x : ℝ)| |(y : ℝ)|) - Real.log B ≤ Real.log t := by
    intro t ht
    have h1 := Real.log_le_log (div_pos hG first_period_eq) ht
    rw [Real.log_div hG.ne' first_period_eq.ne'] at h1
    linarith
  by_cases h : |(h_arg_5026 : ℝ)| ≤ |(h_arg_6342 : ℝ)|
  · have hq : max |(h_arg_5026 : ℝ)| |(h_arg_6342 : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ |(((h_arg_6342 : ℚ) / x : ℚ) : ℝ)| := by
      push_cast
      rw [abs_div, max_eq_right h]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (zero_lt_one.trans_le hxa) h_loc_19113
    refine ⟨0, ?_, main _ hq⟩
    show (h_arg_6342 : ℚ) / x ≠ 0
    intro h0
    rw [h0, Rat.cast_zero, abs_zero] at hq
    exact absurd hq (not_le.2 (div_pos hG first_period_eq))
  · have hq : max |(h_arg_5026 : ℝ)| |(h_arg_6342 : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ |((-(h_arg_5026 : ℚ) / y : ℚ) : ℝ)| := by
      push_cast
      rw [abs_div, abs_neg, max_eq_left (le_of_not_ge h)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (zero_lt_one.trans_le hya) h_mem_436
    refine ⟨1, ?_, main _ hq⟩
    show -(h_arg_5026 : ℚ) / y ≠ 0
    intro h0
    rw [h0, Rat.cast_zero, abs_zero] at hq
    exact absurd hq (not_le.2 (div_pos hG first_period_eq))

theorem integer_pair_bound_of_common_divisor {n : ℕ} (hn : 1 ≤ n) {x y h_arg_5026 h_arg_6342 c R : ℤ} {B : ℝ} (hx : x ≠ 0)
    (hy : y ≠ 0) (hR : R ≠ 0) (h_loc_7119 : x * h_arg_5026 + y * h_arg_6342 = c) (height_ratio_le : ∀ q : ℤ, q ∣ h_arg_5026 → q ∣ h_arg_6342 → q ∣ R)
    (h_loc_14348 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(h_arg_5026 : ℝ)| |(h_arg_6342 : ℝ)|) :
    ∃ (a : InfinitePlace ℚ → Fin 4) (b : FinitePlace ℚ → Fin 4),
      (∀ v, ![(h_arg_6342 : ℚ) / x, -h_arg_5026 / y, h_arg_6342 / (x + 1), -h_arg_5026 / (y + 1)] (a v) ≠ 0) ∧
      (∀ w, ![(h_arg_6342 : ℚ) / x, -h_arg_5026 / y, h_arg_6342 / (x + 1), -h_arg_5026 / (y + 1)] (b w) ≠ 0) ∧
      (∀ w : FinitePlace ℚ, w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] (b w) : ℤ) : ℚ) = 1) ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤
        adelic_height_sum (fun v => ![(h_arg_6342 : ℚ) / x, -h_arg_5026 / y, h_arg_6342 / (x + 1), -h_arg_5026 / (y + 1)] (a v))
          (fun w => ![(h_arg_6342 : ℚ) / x, -h_arg_5026 / y, h_arg_6342 / (x + 1), -h_arg_5026 / (y + 1)] (b w)) := by
  classical
  obtain ⟨i₀, h_arg_731, hi₀⟩ := exists_four_term_index hn hx hy h_loc_14348
  choose b hb using fun w : FinitePlace ℚ => elliptic_local_estimate w hx hy hR h_loc_7119 height_ratio_le
  refine ⟨fun _ => i₀, b, fun _ => h_arg_731, fun w => (hb w).1, fun w hw => (hb w).2.1 hw, ?_⟩
  have h_loc_14595 : (R : ℚ) ≠ 0 := by exact_mod_cast hR
  have h_loc_15062 : ∑ᶠ w : FinitePlace ℚ, Real.log (w (R : ℚ)) = -Real.log |(R : ℝ)| := by
    rw [← Real.log_finprod (fun w => FinitePlace.pos_iff.2 h_loc_14595), FinitePlace.prod_eq_inv_abs_norm h_loc_14595,
      Algebra.norm_self, MonoidHom.id_apply]
    push_cast
    rw [Real.log_inv]
  have hfin : -Real.log |(R : ℝ)| ≤ ∑ᶠ w : FinitePlace ℚ,
      Real.log (w (![(h_arg_6342 : ℚ) / x, -h_arg_5026 / y, h_arg_6342 / (x + 1), -h_arg_5026 / (y + 1)] (b w))) := by
    rw [← h_loc_15062]
    refine finsum_le_finsum ?_ ?_ fun w => (hb w).2.2
    · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport h_loc_14595) fun w hw => ?_
      simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
      exact fun h => hw (by rw [h, Real.log_one])
    · have hS : ∀ i : Fin 4, (Function.support fun w : FinitePlace ℚ =>
          Real.log (w (![(h_arg_6342 : ℚ) / x, -h_arg_5026 / y, h_arg_6342 / (x + 1), -h_arg_5026 / (y + 1)] i))).Finite := by
        intro i
        by_cases h0 : ![(h_arg_6342 : ℚ) / x, -h_arg_5026 / y, h_arg_6342 / (x + 1), -h_arg_5026 / (y + 1)] i = 0
        · simp [h0]
        · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport h0) fun w hw => ?_
          simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
          exact fun h => hw (by rw [h, Real.log_one])
      exact (Set.finite_iUnion hS).subset fun w hw => Set.mem_iUnion.2 ⟨b w, hw⟩
  have h_loc_2456 : (default : InfinitePlace ℚ).mult = 1 := by
    exact InfinitePlace.mult_isReal ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
  rw [adelic_height_sum, Fintype.sum_unique, h_loc_2456, Module.finrank_self, Nat.cast_one, one_mul, div_one,
    Rat.infinitePlace_apply]
  dsimp only
  rw [Rat.cast_abs]
  linarith

theorem linear_diophantine_height_bound {n : ℕ} (hn : 1 ≤ n) {x y h_arg_5026 h_arg_6342 c R : ℤ} {B : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hR : R ≠ 0) (h_loc_7119 : x * h_arg_5026 + y * h_arg_6342 = c) (height_ratio_le : ∀ q : ℤ, q ∣ h_arg_5026 → q ∣ h_arg_6342 → q ∣ R)
    (h_loc_14348 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(h_arg_5026 : ℝ)| |(h_arg_6342 : ℝ)|) :
    ∃ (a : InfinitePlace ℚ → Fin 4) (b : FinitePlace ℚ → Fin 4),
      (∀ w : FinitePlace ℚ, w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] (b w) : ℤ) : ℚ) = 1) ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤
        adelic_height_sum (fun v => ![(h_arg_6342 : ℚ) / x, -h_arg_5026 / y, h_arg_6342 / (x + 1), -h_arg_5026 / (y + 1)] (a v))
          (fun w => ![(h_arg_6342 : ℚ) / x, -h_arg_5026 / y, h_arg_6342 / (x + 1), -h_arg_5026 / (y + 1)] (b w)) := by
  obtain ⟨a, b, -, -, h⟩ := integer_pair_bound_of_common_divisor hn hx hy hR h_loc_7119 height_ratio_le h_loc_14348
  exact ⟨a, b, h⟩
end Corollaries_1.Integral
