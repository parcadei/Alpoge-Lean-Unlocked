module

public import P.FinitePrimeCondition_M38247

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3 Finset Real

private def pair_index (m : ℕ) (q : ℤ × ℤ) : ℕ × ℕ :=
  ((q.1 % (m : ℤ)).toNat, (q.2 % (m : ℤ)).toNat)

private theorem emod_to_nat_eq_iff_mod_eq {m a : ℕ} (ha : a < m) (x : ℤ) :
    (x % (m : ℤ)).toNat = a ↔ x ≡ a [ZMOD m] := by
  have h0 : 0 ≤ x % (m : ℤ) := Int.emod_nonneg x (by omega)
  have ha' : (a : ℤ) < m := by exact_mod_cast ha
  rw [Int.ModEq, Int.emod_eq_of_lt (by positivity : (0 : ℤ) ≤ a) ha']
  omega

private theorem residue_pair_mem_range_product {m : ℕ} (hm : 0 < m) (q : ℤ × ℤ) :
    pair_index m q ∈ range m ×ˢ range m := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have h1 := Int.emod_nonneg q.1 hm'.ne'
  have h2 := Int.emod_lt_of_pos q.1 hm'
  have h3 := Int.emod_nonneg q.2 hm'.ne'
  have h4 := Int.emod_lt_of_pos q.2 hm'
  simp only [pair_index, mem_product, mem_range]
  omega

private theorem pair_residue_eq_iff {m : ℕ} {p : ℕ × ℕ} (hp : p ∈ range m ×ˢ range m)
    (q : ℤ × ℤ) : pair_index m q = p ↔ q.1 ≡ p.1 [ZMOD m] ∧ q.2 ≡ p.2 [ZMOD m] := by
  rw [mem_product, mem_range, mem_range] at hp
  rw [pair_index, Prod.ext_iff, emod_to_nat_eq_iff_mod_eq hp.1, emod_to_nat_eq_iff_mod_eq hp.2]

private theorem weierstrass_count_error_le {n : ℕ} {X V : ℝ} (hn : 1 ≤ n) (hX : 1 ≤ X) (hV0 : 0 ≤ V)
    (hV : V ≤ n * X) :
    16 * ((X ^ 2) ^ ((1 : ℝ) / 3) + V ^ ((1 : ℝ) / 2) + V * (X ^ 2) ^ (-(1 : ℝ) / 6)) ≤
      48 * n * X ^ ((2 : ℝ) / 3) := by
  have h_loc_24386 : 0 < X := zero_lt_one.trans_le hX
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ten_101 : ∀ r : ℝ, (X ^ 2) ^ r = X ^ (2 * r) := fun r => by
    rw [← rpow_natCast, ← rpow_mul h_loc_24386.le]; norm_num
  rw [ten_101, ten_101]
  have hXe : 0 ≤ X ^ ((2 : ℝ) / 3) := rpow_nonneg h_loc_24386.le _
  have h1 : X ^ (2 * ((1 : ℝ) / 3)) ≤ n * X ^ ((2 : ℝ) / 3) := by
    rw [show 2 * ((1 : ℝ) / 3) = 2 / 3 by norm_num]
    exact le_mul_of_one_le_left hXe hn1
  have h2 : V ^ ((1 : ℝ) / 2) ≤ n * X ^ ((2 : ℝ) / 3) := by
    calc V ^ ((1 : ℝ) / 2) ≤ (n * X) ^ ((1 : ℝ) / 2) := rpow_le_rpow hV0 hV (by norm_num)
      _ = (n : ℝ) ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) := mul_rpow (by positivity) h_loc_24386.le
      _ ≤ (n : ℝ) ^ (1 : ℝ) * X ^ ((2 : ℝ) / 3) :=
          mul_le_mul (rpow_le_rpow_of_exponent_le hn1 (by norm_num))
            (rpow_le_rpow_of_exponent_le hX (by norm_num)) (rpow_nonneg h_loc_24386.le _) (by positivity)
      _ = n * X ^ ((2 : ℝ) / 3) := by rw [rpow_one]
  have h3 : V * X ^ (2 * (-(1 : ℝ) / 6)) ≤ n * X ^ ((2 : ℝ) / 3) := by
    have hsplit : X ^ ((2 : ℝ) / 3) = X * X ^ (2 * (-(1 : ℝ) / 6)) := by
      rw [← rpow_one_add' h_loc_24386.le (by norm_num)]; norm_num
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hV (rpow_nonneg h_loc_24386.le _)
  linarith

private noncomputable def weighted_pair_count (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  integer_pair_expression n p.1 p.2 *
    (sum_weights_at_one_and_neg_one * (counting_estimate f n p.1 p.2 * X) ^ ((5 : ℝ) / 6) / ((n ^ 6 : ℕ) : ℝ) ^ 2)

private theorem card_weierstrass_pairs_le (h_loc_18314 : number_field_polynomial_bound_1) (hper : factorization_products_congr_mod_sixth_power)
    (noe_100 : factorization_product_bounds) {f : ℕ → ℤ → ℤ → ℕ} (hf : prime_family_bound_spec f) {n : ℕ} {X : ℝ}
    (hn : 1 ≤ n) (h_le_6745 : (n : ℝ) ≤ X) {U : Finset (ℤ × ℤ)}
    (hU : ∀ q ∈ U, weierstrass_invariant q.1 q.2 ≠ 0 ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2)
    (h_mem_114 : ∀ q : ℤ × ℤ, weierstrass_invariant q.1 q.2 ≠ 0 → ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 →
      ((|weierstrass_invariant q.1 q.2| : ℤ) : ℝ) ≤ n * X → q ∈ U)
    {p : ℕ × ℕ} (hp : p ∈ range (n ^ 6) ×ˢ range (n ^ 6)) :
    |∑ q ∈ U with pair_index (n ^ 6) q = p, normalized_count f X n q.1 q.2 - weighted_pair_count f X n p| ≤
      48 * n * X ^ ((2 : ℝ) / 3) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hX : 1 ≤ X := hn1.trans h_le_6745
  have h_loc_24386 : 0 < X := zero_lt_one.trans_le hX
  have h_loc_5256 : ∀ q ∈ {q ∈ U | pair_index (n ^ 6) q = p},
      integer_pair_expression n q.1 q.2 = integer_pair_expression n p.1 p.2 ∧
      (integer_pair_expression n p.1 p.2 ≠ 0 → counting_estimate f n q.1 q.2 = counting_estimate f n p.1 p.2) := by
    intro q hq
    rw [mem_filter, pair_residue_eq_iff hp] at hq
    have h := hper f hf n q.1 q.2 p.1 p.2 (by exact_mod_cast hq.2.1) (by exact_mod_cast hq.2.2)
    exact ⟨h.1, fun hs => h.2 (h.1 ▸ hs)⟩
  rcases eq_or_ne (integer_pair_expression n p.1 p.2) 0 with hs | hs
  · have house_zero_2 : ∑ q ∈ U with pair_index (n ^ 6) q = p, normalized_count f X n q.1 q.2 = 0 :=
      sum_eq_zero fun q hq => by simp [normalized_count, (h_loc_5256 q hq).1, hs]
    rw [house_zero_2, weighted_pair_count, hs]
    simp only [Int.cast_zero, zero_mul, sub_zero, abs_zero]
    positivity
  set v := counting_estimate f n p.1 p.2
  have wed_100 := (noe_100 f n p.1 p.2).2 hn
  set S := {q ∈ U | pair_index (n ^ 6) q = p ∧ ((|weierstrass_invariant q.1 q.2| : ℤ) : ℝ) ≤ v * X}
  have hsum : ∑ q ∈ U with pair_index (n ^ 6) q = p, normalized_count f X n q.1 q.2 =
      integer_pair_expression n p.1 p.2 * (S.card : ℝ) := by
    rw [card_filter, Nat.cast_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun q hq => ?_
    by_cases hqp : pair_index (n ^ 6) q = p
    · have hq' : q ∈ {q ∈ U | pair_index (n ^ 6) q = p} := mem_filter.2 ⟨hq, hqp⟩
      simp only [hqp, true_and, normalized_count, (h_loc_5256 q hq').1, (h_loc_5256 q hq').2 hs, prop_indicator]
      split_ifs <;> simp
    · simp [hqp]
  have hS : ∀ q : ℤ × ℤ, q ∈ S ↔ weierstrass_invariant q.1 q.2 ≠ 0 ∧
      ((|weierstrass_invariant q.1 q.2| : ℤ) : ℝ) ≤ v * X ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 ∧
      q.1 ≡ p.1 [ZMOD (n ^ 6 : ℕ)] ∧ q.2 ≡ p.2 [ZMOD (n ^ 6 : ℕ)] := by
    intro q
    rw [mem_filter, pair_residue_eq_iff hp]
    constructor
    · rintro ⟨hq, nonvanishing_on_closed_ball_of_frequently, hD⟩
      exact ⟨(hU q hq).1, hD, (hU q hq).2, nonvanishing_on_closed_ball_of_frequently⟩
    · rintro ⟨hD0, hD, hA, nonvanishing_on_closed_ball_of_frequently⟩
      refine ⟨h_mem_114 q hD0 hA (hD.trans ?_), nonvanishing_on_closed_ball_of_frequently, hD⟩
      exact mul_le_mul_of_nonneg_right wed_100.2 h_loc_24386.le
  have h_le_6061 : v * X ≤ X ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (wed_100.2.trans h_le_6745) h_loc_24386.le
  have h_loc_20465 := h_loc_18314 (v * X) (X ^ 2) (mul_pos wed_100.1 h_loc_24386) h_le_6061 (one_le_pow₀ hX) (n ^ 6)
    (Nat.one_le_iff_ne_zero.2 (by positivity)) p.1 p.2 S hS
  have hs1 : |(integer_pair_expression n p.1 p.2 : ℝ)| ≤ 1 := by exact_mod_cast (noe_100 f n p.1 p.2).1
  rw [hsum, weighted_pair_count, ← mul_sub, abs_mul]
  calc |(integer_pair_expression n p.1 p.2 : ℝ)| *
        |(S.card : ℝ) - sum_weights_at_one_and_neg_one * (v * X) ^ ((5 : ℝ) / 6) / ((n ^ 6 : ℕ) : ℝ) ^ 2|
      ≤ 1 * (16 * ((X ^ 2) ^ ((1 : ℝ) / 3) + (v * X) ^ ((1 : ℝ) / 2) +
          v * X * (X ^ 2) ^ (-(1 : ℝ) / 6))) :=
        mul_le_mul hs1 h_loc_20465 (abs_nonneg _) zero_le_one
    _ ≤ 48 * n * X ^ ((2 : ℝ) / 3) := by
        rw [one_mul]
        exact weierstrass_count_error_le hn hX (mul_pos wed_100.1 h_loc_24386).le
          (mul_le_mul_of_nonneg_right wed_100.2 h_loc_24386.le)

theorem prime_pair_count_bound_1 : prime_pair_count_condition := by
  intro h_loc_18314 hper noe_100 f hf n X hn h_le_6745 U hU h_mem_114
  have hm : 0 < n ^ 6 := by positivity
  have h_loc_24386 : 0 ≤ X := (Nat.cast_nonneg n).trans h_le_6745
  have h_loc_3471 : sum_weights_at_one_and_neg_one * arithmetic_count_weight f n * X ^ ((5 : ℝ) / 6) =
      ∑ p ∈ range (n ^ 6) ×ˢ range (n ^ 6), weighted_pair_count f X n p := by
    rw [sum_product, arithmetic_count_weight, lattice_pair_sum]
    simp only [weighted_pair_count, mul_sum, sum_mul, sum_div]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [mul_rpow ((noe_100 f n a b).2 hn).1.le h_loc_24386]
    ring
  rw [h_loc_3471, ← sum_fiberwise_of_maps_to (fun q _ => residue_pair_mem_range_product hm q), ← sum_sub_distrib]
  calc |∑ p ∈ range (n ^ 6) ×ˢ range (n ^ 6),
        (∑ q ∈ U with pair_index (n ^ 6) q = p, normalized_count f X n q.1 q.2 -
          weighted_pair_count f X n p)|
      ≤ ∑ p ∈ range (n ^ 6) ×ˢ range (n ^ 6),
          |∑ q ∈ U with pair_index (n ^ 6) q = p, normalized_count f X n q.1 q.2 -
            weighted_pair_count f X n p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ range (n ^ 6) ×ˢ range (n ^ 6), 48 * (n : ℝ) * X ^ ((2 : ℝ) / 3) :=
        sum_le_sum fun p hp => card_weierstrass_pairs_le h_loc_18314 hper noe_100 hf hn h_le_6745 hU h_mem_114 hp
    _ = 48 * (n : ℝ) ^ 13 * X ^ ((2 : ℝ) / 3) := by
        rw [sum_const, card_product, card_range, nsmul_eq_mul]
        push_cast
        ring

end Corollaries_1.ConductorCount_1
