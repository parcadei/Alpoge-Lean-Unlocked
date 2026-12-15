module

public import P.FinitePrimeCondition_M38247

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3

private theorem sum_thirteenth_pow_le {Y : ℝ} (hY : 0 ≤ Y) :
    ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (m : ℝ) ^ 13 ≤ Y ^ 14 :=
  calc ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (m : ℝ) ^ 13 ≤ ∑ _m ∈ Finset.Icc 1 ⌊Y⌋₊, Y ^ 13 :=
        Finset.sum_le_sum fun m hm => pow_le_pow_left₀ (Nat.cast_nonneg m)
          ((Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans (Nat.floor_le hY)) 13
    _ = ⌊Y⌋₊ * Y ^ 13 := by simp
    _ ≤ Y * Y ^ 13 := by gcongr; exact Nat.floor_le hY
    _ = Y ^ 14 := by ring

open Classical in
private theorem sum_indicator_eq_card_filter {α : Type*} (U : Finset α) (P : α → Prop) :
    ∑ q ∈ U, prop_indicator (P q) = ((U.filter P).card : ℝ) := by
  simp [prop_indicator, Finset.sum_boole]

theorem finite_prime_sum_bound : prime_product_condition := by
  classical
  intro h_le_7061 h_le_1102 filtered_interpolant h_loc_15266 C₁ C₂ h_loc_6248 f hf n X Y hY hYX S hS
  have hX : 1 ≤ X := hY.trans hYX
  set U : Finset (ℤ × ℤ) := S ∪ (filtered_interpolant 1 (Y * X) (X ^ 2)).toFinset ∪
    (filtered_interpolant (-1) (Y * X) (X ^ 2)).toFinset with hU
  have h_mem_1572 : ∀ q ∈ U, weierstrass_invariant q.1 q.2 ≠ 0 ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 := by
    intro q hq
    simp only [hU, Finset.mem_union, Set.Finite.mem_toFinset, integer_pair_region,
      Set.mem_ofPred_eq] at hq
    rcases hq with (hq | hq) | hq
    · obtain ⟨⟨-, hD, -⟩, hA⟩ := (hS q).1 hq
      exact ⟨hD, hA⟩
    · exact ⟨fun h => by linarith [hq.1, h], hq.2.2⟩
    · exact ⟨fun h => by linarith [hq.1, h], hq.2.2⟩
  have h_mem_114 : ∀ m ∈ Finset.Icc 1 ⌊Y⌋₊, ∀ q : ℤ × ℤ, weierstrass_invariant q.1 q.2 ≠ 0 →
      ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 → ((|weierstrass_invariant q.1 q.2| : ℤ) : ℝ) ≤ m * X → q ∈ U := by
    intro m hm q hD hA hle
    have h_loc_22842 : (m : ℝ) ≤ Y :=
      (Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans (Nat.floor_le (by linarith))
    have hle' : ((|weierstrass_invariant q.1 q.2| : ℤ) : ℝ) ≤ Y * X :=
      hle.trans (mul_le_mul_of_nonneg_right h_loc_22842 (by linarith))
    simp only [hU, Finset.mem_union, Set.Finite.mem_toFinset, integer_pair_region, Set.mem_ofPred_eq]
    rcases hD.lt_or_gt with hneg | hpos
    · exact Or.inr ⟨by linarith, by simpa [abs_of_neg hneg] using hle', hA⟩
    · exact Or.inl (Or.inr ⟨by linarith, by simpa [abs_of_pos hpos] using hle', hA⟩)
  have hcard : (S.card : ℝ) =
      ∑ q ∈ U, prop_indicator (szpiro_pair_condition q.1 q.2 ∧ (integer_pair_bound_1 f q.1 q.2 : ℝ) ≤ X) := by
    rw [sum_indicator_eq_card_filter]
    congr 2
    ext q
    simp only [Finset.mem_filter]
    constructor
    · intro hq
      obtain ⟨⟨hR, -, hN⟩, -⟩ := (hS q).1 hq
      exact ⟨by simp [hU, hq], hR, hN⟩
    · rintro ⟨hq, hR, hN⟩
      exact (hS q).2 ⟨⟨hR, (h_mem_1572 q hq).1, hN⟩, (h_mem_1572 q hq).2⟩
  have htail : |∑ q ∈ U, (prop_indicator (szpiro_pair_condition q.1 q.2 ∧
        (integer_pair_bound_1 f q.1 q.2 : ℝ) ≤ X) -
        ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, normalized_count f X m q.1 q.2)| ≤
      9 * (two_parameter_polynomial_degree_bound n : ℝ) ^ 2 * iterated_prime_bound C₁ C₂ n *
        X ^ ((5 : ℝ) / 6 + 3 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) := by
    have hW : ∀ q ∈ U, prop_indicator (prime_counting_bound_1 f X Y q.1 q.2) *
          (9 * 3 ^ (integer_pair_modulus q.1 q.2).primeFactors.card) ≤
        prop_indicator (prime_counting_bound_1 f X Y q.1 q.2) *
          (9 * ((two_parameter_polynomial_degree_bound n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := by
      intro q _
      unfold prop_indicator
      split_ifs with h
      · gcongr
        exact h_loc_15266 f n X Y hX hY q.1 q.2 h
      · simp
    have h_loc_18314 := h_loc_6248 f n X Y hY hYX (U.filter fun q => prime_counting_bound_1 f X Y q.1 q.2)
      fun q hq => (Finset.mem_filter.1 hq).2
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : X ^ ((5 : ℝ) / 6 + 3 / ((n : ℝ) + 1)) =
        X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * X ^ (2 / ((n : ℝ) + 1)) := by
      rw [← Real.rpow_add (by linarith)]
      ring_nf
    calc _ ≤ ∑ q ∈ U, |prop_indicator (szpiro_pair_condition q.1 q.2 ∧
            (integer_pair_bound_1 f q.1 q.2 : ℝ) ≤ X) -
            ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, normalized_count f X m q.1 q.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ U, prop_indicator (prime_counting_bound_1 f X Y q.1 q.2) *
            (9 * 3 ^ (integer_pair_modulus q.1 q.2).primeFactors.card) :=
          Finset.sum_le_sum fun q hq => h_le_7061 f X Y hY q.1 q.2 (h_mem_1572 q hq).1
      _ ≤ ∑ q ∈ U, prop_indicator (prime_counting_bound_1 f X Y q.1 q.2) *
            (9 * ((two_parameter_polynomial_degree_bound n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := Finset.sum_le_sum hW
      _ = ((U.filter fun q => prime_counting_bound_1 f X Y q.1 q.2).card : ℝ) *
            (9 * ((two_parameter_polynomial_degree_bound n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := by
          rw [← Finset.sum_mul, sum_indicator_eq_card_filter]
      _ ≤ iterated_prime_bound C₁ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) *
            (9 * ((two_parameter_polynomial_degree_bound n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := by gcongr
      _ = _ := by rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]; ring
  have h_le_1261 : |∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (∑ q ∈ U, normalized_count f X m q.1 q.2 -
        sum_weights_at_one_and_neg_one * arithmetic_count_weight f m * X ^ ((5 : ℝ) / 6))| ≤ 48 * Y ^ 14 * X ^ ((2 : ℝ) / 3) :=
    calc _ ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, |∑ q ∈ U, normalized_count f X m q.1 q.2 -
            sum_weights_at_one_and_neg_one * arithmetic_count_weight f m * X ^ ((5 : ℝ) / 6)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, 48 * (m : ℝ) ^ 13 * X ^ ((2 : ℝ) / 3) := by
          refine Finset.sum_le_sum fun m hm => h_le_1102 f hf m X (Finset.mem_Icc.1 hm).1 ?_ U h_mem_1572
            (h_mem_114 m hm)
          exact (Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans
            ((Nat.floor_le (by linarith)).trans hYX)
      _ = 48 * (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (m : ℝ) ^ 13) * X ^ ((2 : ℝ) / 3) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ 48 * Y ^ 14 * X ^ ((2 : ℝ) / 3) := by
          gcongr
          exact sum_thirteenth_pow_le (by linarith)
  have hsplit : (S.card : ℝ) -
      sum_weights_at_one_and_neg_one * (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, arithmetic_count_weight f m) * X ^ ((5 : ℝ) / 6) =
      ∑ q ∈ U, (prop_indicator (szpiro_pair_condition q.1 q.2 ∧ (integer_pair_bound_1 f q.1 q.2 : ℝ) ≤ X) -
        ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, normalized_count f X m q.1 q.2) +
      ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (∑ q ∈ U, normalized_count f X m q.1 q.2 -
        sum_weights_at_one_and_neg_one * arithmetic_count_weight f m * X ^ ((5 : ℝ) / 6)) := by
    rw [hcard, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm (s := U),
      Finset.mul_sum, Finset.sum_mul]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

end Corollaries_1.ConductorCount_1
