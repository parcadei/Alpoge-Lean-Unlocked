module
public import P.NumberFieldExtensionProperty_M49231

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3

private theorem integer_pair_modulus_le (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) :
    integer_pair_modulus A B ≤ integer_pair_bound_1 f A B :=
  Nat.le_mul_of_pos_left _ (by positivity)

private theorem finite_of_card_le {s : Set (ℤ × ℤ)} (c : ℝ)
    (h : ∀ t : Finset (ℤ × ℤ), ↑t ⊆ s → (t.card : ℝ) ≤ c) : s.Finite := by
  by_contra hs
  obtain ⟨t, polynomial_criterion_of_level_bounds, ht⟩ := Set.Infinite.exists_subset_card_eq hs (⌊c⌋₊ + 1)
  have hc := h t polynomial_criterion_of_level_bounds
  rw [ht] at hc
  push_cast at hc
  linarith [Nat.lt_floor_add_one c]

private theorem rpow_fourteen_mul_two_thirds {X : ℝ} (hX : 0 < X) :
    (X ^ ((1 : ℝ) / 90)) ^ 14 * X ^ ((2 : ℝ) / 3) = X ^ ((37 : ℝ) / 45) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le, ← Real.rpow_add hX]
  norm_num

private theorem rpow_ninetieth_neg_thirty_sixth {X : ℝ} (hX : 0 ≤ X) :
    (X ^ ((1 : ℝ) / 90)) ^ (-(1 : ℝ) / 36) = X ^ (-(1 : ℝ) / 3240) := by
  rw [← Real.rpow_mul hX]
  norm_num

theorem prime_finset_comparison : prime_weight_condition_9 := by
  intro h_loc_6431 h_loc_13026 C₁ C₂ h_arg_14038 h_loc_2340 h_loc_18119 f hf n X hX
  classical
  have h_le_5730 : (0 : ℝ) < X := by linarith
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hsub : ∀ q ∈ bounded_integer_pairs_1 f X, szpiro_pair_condition q.1 q.2 ∧ weierstrass_invariant q.1 q.2 ≠ 0 ∧
      (integer_pair_modulus q.1 q.2 : ℝ) ≤ X := fun q ⟨hr, hd, hc⟩ =>
    ⟨hr, hd, le_trans (by exact_mod_cast integer_pair_modulus_le f q.1 q.2) hc⟩
  have hfin : (bounded_integer_pairs_1 f X).Finite :=
    finite_of_card_le _ fun t ht => h_arg_14038 0 X hX t fun q hq => hsub q (ht hq)
  refine ⟨hfin, ?_⟩
  let low : ℤ × ℤ → Prop := fun q => ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2
  have hcard : ((bounded_integer_pairs_1 f X).ncard : ℝ) =
      (hfin.toFinset.filter low).card + (hfin.toFinset.filter fun q => ¬ low q).card := by
    rw [Set.ncard_eq_toFinset_card _ hfin,
      ← Finset.card_filter_add_card_filter_not (s := hfin.toFinset) low]
    push_cast
    rfl
  set Y : ℝ := X ^ ((1 : ℝ) / 90) with h_loc_21456
  have hY : 1 ≤ Y := Real.one_le_rpow hX (by norm_num)
  have hYX : Y ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (1 : ℝ) / 90 ≤ 1)).trans_eq
      (Real.rpow_one X)
  have hei_109 := h_loc_18119 f hf (3 * n + 2) X Y hY hYX (hfin.toFinset.filter low) fun q => by
    simp [low]
  have h_loc_13721 := h_loc_2340 n X hX (hfin.toFinset.filter fun q => ¬ low q) fun q hq => by
    obtain ⟨h_mem_1460, hq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hr, hd, hc⟩ := hsub q (hfin.mem_toFinset.mp h_mem_1460)
    exact ⟨hr, hd, hc, not_le.mp hq⟩
  have htail := (h_loc_6431 f hf).2 Y hY
  obtain ⟨-, hA₁, h_arg_9928, -⟩ := h_loc_13026 1 (Or.inl rfl)
  obtain ⟨-, hA₂, h_arg_2861, -⟩ := h_loc_13026 (-1) (Or.inr rfl)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (5 : ℝ) / 6 + 3 / (((3 * n + 2 : ℕ) : ℝ) + 1) = 5 / 6 + 1 / ((n : ℝ) + 1) := by
    push_cast
    field_simp
    ring
  set E : ℝ := X ^ ((5 : ℝ) / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1))
  have hle : ∀ a : ℝ, a ≤ 5 / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1) → X ^ a ≤ E :=
    fun a ha => Real.rpow_le_rpow_of_exponent_le hX ha
  have h_loc_2391 : Y ^ 14 * X ^ ((2 : ℝ) / 3) ≤ E := by
    rw [h_loc_21456, rpow_fourteen_mul_two_thirds h_le_5730]
    exact hle _ (by linarith)
  have h_loc_17930 : X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) = E := by
    rw [h_loc_21456, rpow_ninetieth_neg_thirty_sixth h_le_5730.le, ← Real.rpow_add h_le_5730]
    congr 1
    ring
  have hhead : Y ^ (-(1 : ℝ) / 36) * X ^ ((5 : ℝ) / 6) ≤ E := by
    rw [h_loc_21456, rpow_ninetieth_neg_thirty_sixth h_le_5730.le, ← Real.rpow_add h_le_5730]
    exact hle _ (by linarith)
  have h_loc_11894 : X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) ≤ E := hle _ (by linarith)
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, mul_assoc _ (X ^ _) (Y ^ _), h_loc_17930] at hei_109
  have hmid : |sum_weights_at_one_and_neg_one * ((∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, arithmetic_count_weight f m) -
      ∏' p : Nat.Primes, local_polynomial_weight f p) * X ^ ((5 : ℝ) / 6)| ≤ 2 * prime_threshold * E := by
    have hT : 0 ≤ sum_weights_at_one_and_neg_one := by unfold sum_weights_at_one_and_neg_one; linarith
    rw [abs_mul, abs_mul, abs_of_nonneg hT, abs_of_nonneg (Real.rpow_nonneg h_le_5730.le _)]
    calc sum_weights_at_one_and_neg_one * |(∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, arithmetic_count_weight f m) -
          ∏' p : Nat.Primes, local_polynomial_weight f p| * X ^ ((5 : ℝ) / 6)
        ≤ 2 * (prime_threshold * Y ^ (-(1 : ℝ) / 36)) * X ^ ((5 : ℝ) / 6) := by
          gcongr
          unfold sum_weights_at_one_and_neg_one
          linarith
      _ = 2 * prime_threshold * (Y ^ (-(1 : ℝ) / 36) * X ^ ((5 : ℝ) / 6)) := by ring
      _ ≤ 2 * prime_threshold * E := mul_le_mul_of_nonneg_left hhead (by positivity)
  have h_loc_17914 := h_loc_13721.trans (mul_le_mul_of_nonneg_left h_loc_11894 (by positivity))
  rw [hcard, height_iteration_bound]
  push_cast [combined_prime_bound]
  rw [abs_le] at hei_109 hmid ⊢
  constructor <;> nlinarith [hei_109.1, hei_109.2, hmid.1, hmid.2, h_loc_17914, h_loc_2391,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((Finset.filter (fun q => ¬ low q) hfin.toFinset).card : ℝ))]

end Corollaries_1.ConductorCount_1
