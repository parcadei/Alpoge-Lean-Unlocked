module
public import P.RationalFiberCardBound_M40494

@[expose] public section

namespace Corollaries_1.PrimeWeights_3

private lemma rpow_le_five_sixths_add {X : ℝ} (hX : 1 ≤ X) {a : ℝ} (ha : a ≤ 5 / 6)
    (ε : ℝ) : X ^ (a + ε) ≤ X ^ ((5 : ℝ) / 6 + ε) :=
  Real.rpow_le_rpow_of_exponent_le hX (by linarith)

private lemma rpow_mul_inverse_sixth {X : ℝ} (hX : 0 < X) (ε : ℝ) :
    X ^ (1 + ε) * X ^ (-(1 : ℝ) / 6) = X ^ ((5 : ℝ) / 6 + ε) := by
  rw [← Real.rpow_add hX]
  ring_nf

theorem finite_power_estimate_computability : computable_card_bound := by
  intro C h_loc_18029 hAx h_loc_11661 n X hX S hS
  classical
  have h_le_5730 : (0 : ℝ) < X := by linarith
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  let h_loc_15414 : ℤ × ℤ → Prop := fun q => q.1 = 0 ∨ q.2 = 0
  let low : ℤ × ℤ → Prop := fun q => (integer_pair_scale q.1 q.2 : ℝ) ≤ X
  let R := S.filter fun q => ¬ h_loc_15414 q
  have hcard : (S.card : ℝ) =
      (S.filter h_loc_15414).card + (R.filter low).card + (R.filter fun q => ¬ low q).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := S) h_loc_15414,
      ← Finset.card_filter_add_card_filter_not (s := R) low]
    push_cast
    ring
  have h₁ : ((S.filter h_loc_15414).card : ℝ) ≤
      measure_partition_size n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
    refine (hAx n X hX _ fun q hq => ?_).trans ?_
    · obtain ⟨h_mem_1460, hq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hr, hd, hc⟩ := hS q h_mem_1460
      exact ⟨hr, hq, hd, hc⟩
    · exact mul_le_mul_of_nonneg_left
        (rpow_le_five_sixths_add hX (by norm_num) _) (Nat.cast_nonneg _)
  have h₂ : ((R.filter low).card : ℝ) ≤ 9 * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
    refine (h_loc_11661 X hX _ fun q hq => (Finset.mem_filter.mp hq).2).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by norm_num)
  have h₃ : ((R.filter fun q => ¬ low q).card : ℝ) ≤
      C n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
    refine (h_loc_18029 n X X hX hX _ fun q hq => ?_).trans_eq ?_
    · obtain ⟨h_monic_15, hh⟩ := Finset.mem_filter.mp hq
      obtain ⟨h_mem_1460, hq⟩ := Finset.mem_filter.mp h_monic_15
      obtain ⟨hr, hd, hc⟩ := hS q h_mem_1460
      simp only [h_loc_15414, not_or] at hq
      exact ⟨hr, hq.1, hq.2, hd, hc, (not_le.mp hh).le⟩
    · rw [mul_assoc, rpow_mul_inverse_sixth h_le_5730]
  rw [hcard]
  push_cast [combined_growth_bound_1]
  linarith

end Corollaries_1.PrimeWeights_3
