module
public import P.LocalOrderIndex_M95243

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 IsDedekindDomain NumberField

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma finite_place_order_mul_1 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    finite_place_order w (x * y) = finite_place_order w x + finite_place_order w y := by
  unfold finite_place_order
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma finite_place_order_div_1 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    finite_place_order w (x / y) = finite_place_order w x - finite_place_order w y := by
  unfold finite_place_order
  rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma finite_place_order_pow_2 (x : L) (n : ℕ) : finite_place_order w (x ^ n) = n * finite_place_order w x := by
  unfold finite_place_order
  rw [map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma finite_place_order_zero_2 : finite_place_order w (0 : L) = 0 := by
  unfold finite_place_order
  rw [map_zero, WithZero.log_zero, neg_zero]

private lemma finite_place_order_eq_zero_of_unit {x : L} (hx : w.valuation L x = 1) : finite_place_order w x = 0 := by
  unfold finite_place_order
  rw [hx, WithZero.log_one, neg_zero]

private lemma order_pos_iff_valuation_lt_one {x : L} (hx : x ≠ 0) : 0 < finite_place_order w x ↔ w.valuation L x < 1 := by
  unfold finite_place_order
  rw [neg_pos, ← WithZero.log_one, WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 hx) one_ne_zero]

private lemma valuation_of_twelve_cubed (abv_100 : w.valuation L 6 = 1) : w.valuation L 1728 = 1 := by
  have h2 : w.valuation L 2 ≤ 1 := by
    have h := w.valuation_le_one (K := L) (2 : 𝓞 L)
    exact_mod_cast h
  have h3 : w.valuation L 3 ≤ 1 := by
    have h := w.valuation_le_one (K := L) (3 : 𝓞 L)
    exact_mod_cast h
  have h23 : w.valuation L 2 * w.valuation L 3 = 1 := by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, abv_100]
  have h2' : w.valuation L 2 = 1 := by
    refine le_antisymm h2 ?_
    calc 1 = w.valuation L 2 * w.valuation L 3 := h23.symm
      _ ≤ w.valuation L 2 * 1 := by gcongr
      _ = w.valuation L 2 := mul_one _
  have h_loc_24669 : w.valuation L 3 = 1 := by rwa [h2', one_mul] at h23
  rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2', h_loc_24669, one_pow, one_pow,
    one_mul]

private lemma invariant_orders_div_discriminant {c₄ c₆ Δ : L} (hdisc : 1728 * Δ = c₄ ^ 3 - c₆ ^ 2) (hΔ : Δ ≠ 0)
    (hunit : w.valuation L 1728 = 1) (hpos : 0 < finite_place_order w (c₄ ^ 3 / Δ)) :
    3 * finite_place_order w c₄ - finite_place_order w Δ = finite_place_order w (c₄ ^ 3 / Δ) ∧ 2 * finite_place_order w c₆ - finite_place_order w Δ = 0 := by
  have hsub : c₄ ^ 3 / Δ - 1728 = c₆ ^ 2 / Δ := by
    field_simp
    linear_combination -hdisc
  have hc₄ : c₄ ≠ 0 := by
    rintro rfl
    rw [zero_pow three_ne_zero, zero_div, finite_place_order_zero_2] at hpos
    exact lt_irrefl _ hpos
  have hj : c₄ ^ 3 / Δ ≠ 0 := div_ne_zero (pow_ne_zero _ hc₄) hΔ
  have hlt : w.valuation L (c₄ ^ 3 / Δ) < w.valuation L 1728 := hunit ▸ (order_pos_iff_valuation_lt_one w hj).1 hpos
  have com_102 : w.valuation L (c₄ ^ 3 / Δ - 1728) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, hunit]
  have h_loc_21644 : c₆ ≠ 0 := by
    rintro rfl
    rw [hsub, zero_pow two_ne_zero, zero_div, map_zero] at com_102
    exact zero_ne_one com_102
  have hb := finite_place_order_eq_zero_of_unit w com_102
  rw [hsub, finite_place_order_div_1 w (pow_ne_zero _ h_loc_21644) hΔ, finite_place_order_pow_2] at hb
  rw [finite_place_order_div_1 w (pow_ne_zero _ hc₄) hΔ, finite_place_order_pow_2]
  push_cast at hb ⊢
  constructor <;> linarith

theorem prime_finset_estimate_1 : polynomial_coefficient_condition_14 := by
  intro L _ _ w c₄ c₆ Δ y k hdisc hΔ hy abv_100 hj hk hN
  have hunit := valuation_of_twelve_cubed w abv_100
  have hN' : finite_place_order w (y ^ 24 / Δ ^ (2 * k)) = 24 * finite_place_order w y - (2 * k : ℕ) * finite_place_order w Δ := by
    rw [finite_place_order_div_1 w (pow_ne_zero _ hy) (pow_ne_zero _ hΔ), finite_place_order_pow_2, finite_place_order_pow_2]
    push_cast
    ring
  rw [hN'] at hN ⊢
  have hsub : c₄ ^ 3 / Δ - 1728 = c₆ ^ 2 / Δ := by
    field_simp
    linear_combination -hdisc
  unfold integer_curve_bound
  split_ifs with hB hA₁ hA₂
  · have h_loc_21644 : c₆ ≠ 0 := by
      rintro rfl
      rw [hsub, zero_pow two_ne_zero, zero_div, finite_place_order_zero_2] at hB
      exact zero_ne_one hB
    have hc₄ : c₄ ≠ 0 := by
      rintro rfl
      rw [zero_pow three_ne_zero, zero_div, zero_sub] at hB
      unfold finite_place_order at hB
      rw [Valuation.map_neg, hunit, WithZero.log_one, neg_zero] at hB
      exact zero_ne_one hB
    have h_loc_6635 : finite_place_order w (c₄ ^ 3 / Δ) = 0 := by
      by_contra eva_108
      have h₁ := (order_pos_iff_valuation_lt_one w (div_ne_zero (pow_ne_zero _ hc₄) hΔ)).1
        (lt_of_le_of_ne hj (Ne.symm eva_108))
      have hs : c₄ ^ 3 / Δ - 1728 ≠ 0 := by
        rw [hsub]
        exact div_ne_zero (pow_ne_zero _ h_loc_21644) hΔ
      have h₂ := (order_pos_iff_valuation_lt_one w hs).1 (by rw [hB]; exact one_pos)
      have hle := Valuation.map_sub (w.valuation L) (c₄ ^ 3 / Δ) (c₄ ^ 3 / Δ - 1728)
      rw [sub_sub_cancel, hunit] at hle
      exact absurd hle (not_le.2 (max_lt h₁ h₂))
    rw [hsub, finite_place_order_div_1 w (pow_ne_zero _ h_loc_21644) hΔ, finite_place_order_pow_2] at hB
    rw [finite_place_order_div_1 w (pow_ne_zero _ hc₄) hΔ, finite_place_order_pow_2] at h_loc_6635
    push_cast at hB h_loc_6635
    rcases hk with rfl | ⟨rfl, -⟩ <;> · push_cast at hN ⊢; omega
  · obtain ⟨rfl, hA⟩ := hA₁
    obtain ⟨ha, hb⟩ := invariant_orders_div_discriminant w hdisc hΔ hunit (by rw [hA]; exact one_pos)
    rw [hA] at ha
    push_cast at hN ⊢
    omega
  · obtain ⟨rfl, hA⟩ := hA₂
    obtain ⟨ha, hb⟩ := invariant_orders_div_discriminant w hdisc hΔ hunit (by rw [hA]; exact two_pos)
    rw [hA] at ha
    push_cast at hN ⊢
    omega
  · exact_mod_cast hN

end w_arith.Variants_1.is_surjective_mod_prime
