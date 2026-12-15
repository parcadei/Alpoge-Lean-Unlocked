module

public import P.FinitePrimeCondition_M38247

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3 Real

private theorem measure_condition_of_large_cubic_term {A B : ℤ} {X : ℝ} (h_loc_10644 : szpiro_pair_condition A B)
    (hA : A ≠ 0) (hB : B ≠ 0) (hD : weierstrass_invariant A B ≠ 0)
    (hN : (integer_pair_modulus A B : ℝ) ≤ X) (h_loc_14487 : X ^ 2 < ((|A| ^ 3 : ℤ) : ℝ)) :
    model_range_condition X (X ^ 2) A B := by
  refine ⟨h_loc_10644, hA, hB, hD, hN, ?_⟩
  have h : ((|A| ^ 3 : ℤ) : ℝ) = ((A.natAbs ^ 3 : ℕ) : ℝ) := by
    push_cast [Nat.cast_natAbs]; rfl
  calc X ^ 2 ≤ ((A.natAbs ^ 3 : ℕ) : ℝ) := h ▸ h_loc_14487.le
    _ ≤ integer_pair_scale A B := by exact_mod_cast le_max_left _ _

theorem prime_pair_count_bound : prime_residue_condition_86 := by
  intro h_arg_4869 C hC n X hX S hS
  have h_loc_24386 : 0 < X := zero_lt_one.trans_le hX
  have h_ne_zero_861 : ∀ q ∈ S, q.1 ≠ 0 := fun q hq h => by
    have := (hS q hq).2.2.2
    rw [h] at this
    norm_num at this
    nlinarith
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  have h_loc_21657 := h_arg_4869 n X hX (S.filter fun q => q.2 = 0) fun q hq => by
    obtain ⟨hq, hB⟩ := Finset.mem_filter.mp hq
    exact ⟨(hS q hq).1, Or.inr hB, (hS q hq).2.1, (hS q hq).2.2.1⟩
  have h_le_6125 := hC n X (X ^ 2) hX (one_le_pow₀ hX) (S.filter fun q => ¬q.2 = 0) fun q hq => by
    obtain ⟨hq, hB⟩ := Finset.mem_filter.mp hq
    exact measure_condition_of_large_cubic_term (hS q hq).1 (h_ne_zero_861 q hq) hB (hS q hq).2.1 (hS q hq).2.2.1
      (hS q hq).2.2.2
  have ten_101 : X ^ ((1 : ℝ) / 2 + ε) ≤ X ^ ((2 : ℝ) / 3 + ε) :=
    rpow_le_rpow_of_exponent_le hX (by norm_num)
  have h_loc_22950 : C n * X ^ (1 + ε) * (X ^ 2) ^ (-(1 : ℝ) / 6) = C n * X ^ ((2 : ℝ) / 3 + ε) := by
    rw [mul_assoc, ← rpow_natCast X 2, ← rpow_mul h_loc_24386.le, ← rpow_add h_loc_24386]
    congr 2
    push_cast
    ring
  rw [← Finset.card_filter_add_card_filter_not (s := S) fun q : ℤ × ℤ => q.2 = 0]
  push_cast
  calc _ ≤ (measure_partition_size n : ℝ) * X ^ ((1 : ℝ) / 2 + ε) + C n * X ^ ((2 : ℝ) / 3 + ε) :=
        add_le_add h_loc_21657 (h_loc_22950 ▸ h_le_6125)
    _ ≤ _ := by
      rw [add_mul]
      gcongr

end Corollaries_1.ConductorCount_1
