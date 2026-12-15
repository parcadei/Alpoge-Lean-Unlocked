import Mathlib
import P.CurvePointBound_M13907

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.C.EllipticFunctionFields
open Polynomial WeierstrassCurve.Affine

section Val

variable {characteristic_locus : Type} [Field characteristic_locus] (O : ValuationSubring characteristic_locus)

theorem absolute_value_le_inv (n : ℕ) : O.valuation (n : characteristic_locus) ≤ 1 := by
  simpa using O.valuation_le_one (n : O)

theorem le_sqrt_mul_rpow_of_sq_le {a : O.ValueGroup} (h : a ^ 2 ≤ 1) : a ≤ 1 := by
  by_contra h'
  have : 1 < a ^ 2 := one_lt_pow' (not_le.mp h') two_ne_zero
  exact absurd h (not_le.mpr this)

theorem lt_one_of_sq_lt_one_1 {a : O.ValueGroup} (h : a ^ 2 < 1) : a < 1 := by
  by_contra h'
  have : 1 ≤ a ^ 2 := one_le_pow_of_one_le' (not_lt.mp h') 2
  exact absurd h (not_lt.mpr this)

theorem eq_or_eq_of_sq_eq {a : O.ValueGroup} (h : a ^ 2 = 1) (h1 : a ≤ 1) : a = 1 := by
  rcases h1.lt_or_eq with h1 | h1
  · have : a ^ 2 < 1 := pow_lt_one' h1 two_ne_zero
    exact absurd h this.ne
  · exact h1

theorem valuation_mul_lt_one_of_lt_of_le_2 {a b : characteristic_locus} (ha : O.valuation a < 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le ha hb

theorem valuation_mul_lt_one_of_le_of_lt_1 {a b : characteristic_locus} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [mul_comm]; exact valuation_mul_lt_one_of_lt_of_le_2 O hb ha

theorem mat_101 {a b : characteristic_locus} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb

theorem pow_le_span_bounded_monomials {a : characteristic_locus} (ha : O.valuation a ≤ 1) (k : ℕ) : O.valuation (a ^ k) ≤ 1 := by
  rw [map_pow]; exact pow_le_one' ha k

theorem valuation_sub_lt_one_1 {a b : characteristic_locus} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a - b) < 1 :=
  lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha hb)

theorem functional_sub_le_of_replacement {a b : characteristic_locus} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a - b) ≤ 1 :=
  le_trans (Valuation.map_sub _ _ _) (max_le ha hb)

theorem lev_100 {a b : characteristic_locus} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a + b) ≤ 1 :=
  le_trans (Valuation.map_add _ _ _) (max_le ha hb)

theorem right_eq_one_of_mul_eq_one_1 {a b : O.ValueGroup} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : b = 1 := by
  rcases hb.lt_or_eq with hb | hb
  · have := mul_lt_one_of_lt_of_le hb ha
    rw [mul_comm] at this
    exact absurd h this.ne
  · exact hb

theorem valuation_two_and_integer_eq_one {n : ℕ} (h : O.valuation (2 * (n : characteristic_locus)) = 1) :
    O.valuation (2 : characteristic_locus) = 1 ∧ O.valuation (n : characteristic_locus) = 1 := by
  have h2 : O.valuation (2 : characteristic_locus) ≤ 1 := by simpa using absolute_value_le_inv O 2
  rw [map_mul] at h
  refine ⟨right_eq_one_of_mul_eq_one_1 O (absolute_value_le_inv O n) h2 ?_, right_eq_one_of_mul_eq_one_1 O h2 (absolute_value_le_inv O n) h⟩
  rw [mul_comm]; exact h

end Val

section Poly

variable {characteristic_locus : Type} [Field characteristic_locus]

theorem eval_cubic_family (l x : characteristic_locus) : (f l).eval x = x ^ 3 + exists_adjoin_generator_smul_sq l * x ^ 2 + l * x := by
  simp only [f, exists_adjoin_generator_smul_sq, eval_mul, eval_sub, eval_X, eval_C, eval_one]; ring

variable (O : ValuationSubring characteristic_locus)

theorem valuation_generator_le_one {l : characteristic_locus} (hl : O.valuation l = 1) : O.valuation (exists_adjoin_generator_smul_sq l) ≤ 1 := by
  simp only [exists_adjoin_generator_smul_sq]; rw [Valuation.map_neg]; exact lev_100 O (by simp) hl.le

theorem valuation_eval_le_one {l x : characteristic_locus} (hl : O.valuation l = 1) (hx : O.valuation x ≤ 1) :
    O.valuation ((f l).eval x) ≤ 1 := by
  rw [eval_cubic_family]
  exact lev_100 O (lev_100 O (pow_le_span_bounded_monomials O hx 3) (mat_101 O (valuation_generator_le_one O hl) (pow_le_span_bounded_monomials O hx 2)))
    (mat_101 O hl.le hx)

theorem valuation_eval_eq_one {l x : characteristic_locus} (hl : O.valuation l = 1) (h1l : O.valuation (1 - l) = 1)
    (hx : O.valuation x ≤ 1) (h : O.valuation ((x ^ 2 - l) ^ 2) ≤ O.valuation ((f l).eval x)) :
    O.valuation ((f l).eval x) = 1 := by
  have hf := valuation_eval_le_one O hl hx
  by_contra eva_108
  have hlt := lt_of_le_of_ne hf eva_108
  have hq : O.valuation (x ^ 2 - l) < 1 := by
    apply lt_one_of_sq_lt_one_1 O
    rw [← map_pow]; exact lt_of_le_of_lt h hlt
  have h1 : O.valuation (1 : characteristic_locus) ≤ 1 := by simp
  have hfe : (f l).eval x = x * (x - 1) * (x - l) := by
    simp only [f, eval_mul, eval_sub, eval_X, eval_C, eval_one]
  rw [hfe, map_mul, map_mul] at eva_108
  by_cases hx0 : O.valuation x = 1
  · by_cases hx1 : O.valuation (x - 1) = 1
    · have hxl : O.valuation (x - l) < 1 :=
        lt_of_le_of_ne (functional_sub_le_of_replacement O hx hl.le) (fun e => eva_108 (by rw [hx0, hx1, e, one_mul, one_mul]))
      have e : l * (1 - l) = (x - l) * (x + l) - (x ^ 2 - l) := by ring
      have : O.valuation (l * (1 - l)) < 1 := by
        rw [e]; exact valuation_sub_lt_one_1 O (valuation_mul_lt_one_of_lt_of_le_2 O hxl (lev_100 O hx hl.le)) hq
      rw [map_mul, hl, h1l, one_mul] at this
      exact lt_irrefl _ this
    · have h_loc_3325 : O.valuation (x - 1) < 1 := lt_of_le_of_ne (functional_sub_le_of_replacement O hx h1) hx1
      have e : 1 - l = (x ^ 2 - l) - (x - 1) * (x + 1) := by ring
      have : O.valuation (1 - l) < 1 := by
        rw [e]; exact valuation_sub_lt_one_1 O hq (valuation_mul_lt_one_of_lt_of_le_2 O h_loc_3325 (lev_100 O hx h1))
      rw [h1l] at this
      exact lt_irrefl _ this
  · have h_loc_24277 : O.valuation x < 1 := lt_of_le_of_ne hx hx0
    have e : l = x * x - (x ^ 2 - l) := by ring
    have : O.valuation l < 1 := by
      rw [e]; exact valuation_sub_lt_one_1 O (valuation_mul_lt_one_of_lt_of_le_2 O h_loc_24277 hx) hq
    rw [hl] at this
    exact lt_irrefl _ this

theorem valuation_cubic_derivative {l x : characteristic_locus} (hl : O.valuation l = 1) (h1l : O.valuation (1 - l) = 1)
    (hf : (f l).eval x = 0) : O.valuation (3 * x ^ 2 + 2 * exists_adjoin_generator_smul_sq l * x + l) = 1 := by
  simp only [f, eval_mul, eval_sub, eval_X, eval_C, eval_one, mul_eq_zero, sub_eq_zero] at hf
  rcases hf with (h | h) | h <;> rw [h]
  · simpa using hl
  · have e : 3 * (1 : characteristic_locus) ^ 2 + 2 * exists_adjoin_generator_smul_sq l * 1 + l = 1 - l := by simp only [exists_adjoin_generator_smul_sq]; ring
    rw [e]; exact h1l
  · have e : 3 * l ^ 2 + 2 * exists_adjoin_generator_smul_sq l * l + l = -(l * (1 - l)) := by simp only [exists_adjoin_generator_smul_sq]; ring
    rw [e, Valuation.map_neg, map_mul, hl, h1l, one_mul]

end Poly

section FixedPairDecomposition

variable {characteristic_locus : Type} [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus]

omit [CharZero characteristic_locus] [DecidableEq characteristic_locus] in
theorem remainder_sq_eq_polynomial_eval (l : characteristic_locus) (T : (MarkedLabel l).toAffine.Point) (hT : T ≠ 0) :
    V.derivation_expansion_with_integral_remainder T ^ 2 = (f l).eval (definable_exists_of_reindexing T) := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h =>
    have he := h.1
    rw [equation_iff] at he
    simp only [V.derivation_expansion_with_integral_remainder, definable_exists_of_reindexing, eval_cubic_family]
    simp only [MarkedLabel] at he
    linear_combination he

theorem expansion_two_torsion_zero {l : characteristic_locus} (T : (MarkedLabel l).toAffine.Point) (h2 : 2 • T = 0) : V.derivation_expansion_with_integral_remainder T = 0 := by
  cases T with
  | zero => rfl
  | some x y h =>
    have hneg : Point.some x y h = -Point.some x y h := by
      rw [two_smul] at h2; exact eq_neg_of_add_eq_zero_left h2
    rw [Point.neg_some] at hneg
    obtain ⟨-, hy⟩ := Point.some.inj hneg
    simp only [V.derivation_expansion_with_integral_remainder]
    have hy' : y = -y := by simpa [negY, MarkedLabel] using hy
    have h_loc_21959 : (2 : characteristic_locus) * y = 0 := by linear_combination hy'
    exact (mul_eq_zero.mp h_loc_21959).resolve_left two_ne_zero

omit [CharZero characteristic_locus] [DecidableEq characteristic_locus] in
theorem eq_or_neg_of_coord_eq {l : characteristic_locus} (S T : (MarkedLabel l).toAffine.Point) (hS : S ≠ 0) (hT : T ≠ 0)
    (h : definable_exists_of_reindexing S = definable_exists_of_reindexing T) : S = T ∨ S = -T := by
  cases S with
  | zero => exact absurd rfl hS
  | some x y hs =>
    cases T with
    | zero => exact absurd rfl hT
    | some x' y' ht =>
      simp only [definable_exists_of_reindexing] at h
      rcases Y_eq_of_X_eq hs.1 ht.1 h with hy | hy
      · left; subst h; subst hy; rfl
      · right; rw [Point.neg_some]; subst h; simp only [Point.some.injEq, true_and]; exact hy

end FixedPairDecomposition

theorem valuation_field_condition_of_group_condition (h3 : weierstrass_torsion_valuation_bound_1) : weierstrass_number_field_condition_14 := by
  intro characteristic_locus _ _ _ O l n hn h2n hl h1l T h_le_4595 hT
  have hlo_200 : l ≠ 0 := by rintro rfl; simp at hl
  have level_ne_one : l ≠ 1 := by rintro rfl; simp at h1l
  have h_loc_21870 := (valuation_two_and_integer_eq_one O h2n).2
  have hx := h3 characteristic_locus O.ValueGroup O.valuation l hlo_200 level_ne_one T n hn h_le_4595 hT
  rw [h_loc_21870, one_pow, mul_one, hl, max_self] at hx
  refine ⟨hx, le_sqrt_mul_rpow_of_sq_le O ?_⟩
  rw [← map_pow, remainder_sq_eq_polynomial_eval l T hT]
  exact valuation_eval_le_one O hl hx

theorem valuation_field_of_group (h3 : weierstrass_torsion_valuation_bound_1) (hd : weierstrass_number_field_condition) : torsion_point_valuation_eq_one := by
  intro characteristic_locus _ _ _ O l n hn h2n hl h1l T h_le_4595 hT h_loc_20011
  have hlo_200 : l ≠ 0 := by rintro rfl; simp at hl
  have level_ne_one : l ≠ 1 := by rintro rfl; simp at h1l
  have polynomial_span_condition_holds := (valuation_two_and_integer_eq_one O h2n).1
  have hint := valuation_field_condition_of_group_condition h3 characteristic_locus O l n hn h2n hl h1l
  have h_loc_6446 := (hint T h_le_4595 hT).1
  have h2 := (hint (2 • T) (by rw [smul_comm, h_le_4595, smul_zero]) h_loc_20011).1
  obtain ⟨eq_zero_of_rat_mul_integral, hx2⟩ := hd characteristic_locus l hlo_200 level_ne_one T hT h_loc_20011
  have h_ne_zero_791 : (4 : characteristic_locus) * (f l).eval (definable_exists_of_reindexing T) ≠ 0 := mul_ne_zero (by norm_num) eq_zero_of_rat_mul_integral
  have h4 : O.valuation (4 : characteristic_locus) = 1 := by
    have e : (4 : characteristic_locus) = 2 * 2 := by norm_num
    rw [e, map_mul, polynomial_span_condition_holds, one_mul]
  have key : O.valuation ((definable_exists_of_reindexing T ^ 2 - l) ^ 2) ≤ O.valuation ((f l).eval (definable_exists_of_reindexing T)) := by
    have e : (definable_exists_of_reindexing T ^ 2 - l) ^ 2 = definable_exists_of_reindexing (2 • T) * (4 * (f l).eval (definable_exists_of_reindexing T)) := by
      rw [hx2]; exact (div_mul_cancel₀ _ h_ne_zero_791).symm
    rw [e, map_mul, map_mul, h4, one_mul]
    exact mul_le_of_le_one_left' h2
  have hfu := valuation_eval_eq_one O hl h1l h_loc_6446 key
  rw [← remainder_sq_eq_polynomial_eval l T hT, map_pow] at hfu
  exact eq_or_eq_of_sq_eq O hfu (hint T h_le_4595 hT).2

theorem valuation_condition_of_field_data (h3 : weierstrass_torsion_valuation_bound_1) (hd : weierstrass_number_field_condition) (hs : marked_curve_add_sub_product_and_sum) : torsion_difference_valuation_eq_one := by
  intro characteristic_locus _ _ _ O l n hn h2n hl h1l S T hnS h_le_4595 hS hT hST h_arg_14713
  have hlo_200 : l ≠ 0 := by rintro rfl; simp at hl
  have level_ne_one : l ≠ 1 := by rintro rfl; simp at h1l
  have polynomial_span_condition_holds := (valuation_two_and_integer_eq_one O h2n).1
  have hint := valuation_field_condition_of_group_condition h3 characteristic_locus O l n hn h2n hl h1l
  have hxS := (hint S hnS hS).1
  have h_loc_6446 := (hint T h_le_4595 hT).1
  have hp : S + T ≠ 0 := fun h => h_arg_14713 (eq_neg_of_add_eq_zero_left h)
  have hm : S - T ≠ 0 := fun h => hST (sub_eq_zero.mp h)
  have hxp := (hint (S + T) (by rw [smul_add, hnS, h_le_4595, add_zero]) hp).1
  have hxm := (hint (S - T) (by rw [smul_sub, hnS, h_le_4595, sub_zero]) hm).1
  obtain ⟨-, hsum⟩ := hs characteristic_locus l hlo_200 level_ne_one S T hS hT hST h_arg_14713
  have h_loc_14126 : (definable_exists_of_reindexing (S + T) + definable_exists_of_reindexing (S - T)) * (definable_exists_of_reindexing S - definable_exists_of_reindexing T) ^ 2 =
      4 * (f l).eval (definable_exists_of_reindexing T) + (definable_exists_of_reindexing S - definable_exists_of_reindexing T) *
        (2 * (3 * definable_exists_of_reindexing T ^ 2 + 2 * exists_adjoin_generator_smul_sq l * definable_exists_of_reindexing T + l) + 2 * definable_exists_of_reindexing T * (definable_exists_of_reindexing S - definable_exists_of_reindexing T)) := by
    rw [hsum, eval_cubic_family]; ring
  have hsle : O.valuation (definable_exists_of_reindexing S - definable_exists_of_reindexing T) ≤ 1 := functional_sub_le_of_replacement O hxS h_loc_6446
  have projection_intertwines_matrix : O.valuation (definable_exists_of_reindexing (S + T) + definable_exists_of_reindexing (S - T)) ≤ 1 := lev_100 O hxp hxm
  have h1 : O.valuation (1 : characteristic_locus) ≤ 1 := by simp
  have h_le_3006 : O.valuation (3 * definable_exists_of_reindexing T ^ 2 + 2 * exists_adjoin_generator_smul_sq l * definable_exists_of_reindexing T + l) ≤ 1 :=
    lev_100 O (lev_100 O (mat_101 O (by simpa using absolute_value_le_inv O 3) (pow_le_span_bounded_monomials O h_loc_6446 2))
      (mat_101 O (mat_101 O polynomial_span_condition_holds.le (valuation_generator_le_one O hl)) h_loc_6446)) hl.le
  have h_le_472 : O.valuation (2 * (3 * definable_exists_of_reindexing T ^ 2 + 2 * exists_adjoin_generator_smul_sq l * definable_exists_of_reindexing T + l) + 2 * definable_exists_of_reindexing T * (definable_exists_of_reindexing S - definable_exists_of_reindexing T)) ≤ 1 :=
    lev_100 O (mat_101 O polynomial_span_condition_holds.le h_le_3006) (mat_101 O (mat_101 O polynomial_span_condition_holds.le h_loc_6446) hsle)
  by_contra eva_108
  have hslt : O.valuation (definable_exists_of_reindexing S - definable_exists_of_reindexing T) < 1 := lt_of_le_of_ne hsle eva_108
  by_cases h_loc_20011 : 2 • T = 0
  · have eq_zero_of_rat_mul_integral : (f l).eval (definable_exists_of_reindexing T) = 0 := by
      rw [← remainder_sq_eq_polynomial_eval l T hT, expansion_two_torsion_zero T h_loc_20011]; ring
    have hs0 : definable_exists_of_reindexing S - definable_exists_of_reindexing T ≠ 0 := fun h => by
      rcases eq_or_neg_of_coord_eq S T hS hT (sub_eq_zero.mp h) with h | h
      exacts [hST h, h_arg_14713 h]
    have e2 : (definable_exists_of_reindexing (S + T) + definable_exists_of_reindexing (S - T)) * (definable_exists_of_reindexing S - definable_exists_of_reindexing T) =
        2 * (3 * definable_exists_of_reindexing T ^ 2 + 2 * exists_adjoin_generator_smul_sq l * definable_exists_of_reindexing T + l) + 2 * definable_exists_of_reindexing T * (definable_exists_of_reindexing S - definable_exists_of_reindexing T) := by
      have := h_loc_14126
      rw [eq_zero_of_rat_mul_integral, mul_zero, zero_add] at this
      apply mul_left_cancel₀ hs0
      linear_combination this
    have spe_100 : 2 * (3 * definable_exists_of_reindexing T ^ 2 + 2 * exists_adjoin_generator_smul_sq l * definable_exists_of_reindexing T + l) =
        (definable_exists_of_reindexing (S + T) + definable_exists_of_reindexing (S - T)) * (definable_exists_of_reindexing S - definable_exists_of_reindexing T) - 2 * definable_exists_of_reindexing T * (definable_exists_of_reindexing S - definable_exists_of_reindexing T) := by
      rw [e2]; ring
    have hlt : O.valuation (2 * (3 * definable_exists_of_reindexing T ^ 2 + 2 * exists_adjoin_generator_smul_sq l * definable_exists_of_reindexing T + l)) < 1 := by
      rw [spe_100]
      exact valuation_sub_lt_one_1 O (valuation_mul_lt_one_of_le_of_lt_1 O projection_intertwines_matrix hslt) (valuation_mul_lt_one_of_le_of_lt_1 O (mat_101 O polynomial_span_condition_holds.le h_loc_6446) hslt)
    rw [map_mul, polynomial_span_condition_holds, one_mul, valuation_cubic_derivative O hl h1l eq_zero_of_rat_mul_integral] at hlt
    exact lt_irrefl _ hlt
  · have hfu : O.valuation ((f l).eval (definable_exists_of_reindexing T)) = 1 := by
      rw [← remainder_sq_eq_polynomial_eval l T hT, map_pow, valuation_field_of_group h3 hd characteristic_locus O l n hn h2n hl h1l T h_le_4595 hT h_loc_20011, one_pow]
    have h4 : O.valuation (4 : characteristic_locus) = 1 := by
      have e : (4 : characteristic_locus) = 2 * 2 := by norm_num
      rw [e, map_mul, polynomial_span_condition_holds, one_mul]
    have finite_prime_condition_of_max_valuation_diff : 4 * (f l).eval (definable_exists_of_reindexing T) = (definable_exists_of_reindexing (S + T) + definable_exists_of_reindexing (S - T)) * (definable_exists_of_reindexing S - definable_exists_of_reindexing T) ^ 2 -
        (definable_exists_of_reindexing S - definable_exists_of_reindexing T) *
          (2 * (3 * definable_exists_of_reindexing T ^ 2 + 2 * exists_adjoin_generator_smul_sq l * definable_exists_of_reindexing T + l) + 2 * definable_exists_of_reindexing T * (definable_exists_of_reindexing S - definable_exists_of_reindexing T)) := by
      rw [h_loc_14126]; ring
    have hlt : O.valuation (4 * (f l).eval (definable_exists_of_reindexing T)) < 1 := by
      rw [finite_prime_condition_of_max_valuation_diff]
      refine valuation_sub_lt_one_1 O (valuation_mul_lt_one_of_le_of_lt_1 O projection_intertwines_matrix ?_) (valuation_mul_lt_one_of_lt_of_le_2 O hslt h_le_472)
      rw [map_pow]; exact pow_lt_one' hslt two_ne_zero
    rw [map_mul, h4, hfu, one_mul] at hlt
    exact lt_irrefl _ hlt

end residue_matrix_condition_6.C.EllipticFunctionFields
