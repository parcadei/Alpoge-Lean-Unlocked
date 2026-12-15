import P.AdmissibleSubobjectAction_M14858

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

theorem modular_independence_bound : modular_basis_hypothesis := by
  intro n r d g s O tendsto_inv_pow_at_top_zero weighted_product_pos_and_bound d0 dg card norm_sq_mul_pow_le_sum_of_squares low two sig
  rcases le_or_gt n (d * r) with h | h
  · have h1 := Nat.div_mul_le_self (n - 1) r
    have h2 := Nat.lt_div_mul_add (a := n - 1) tendsto_inv_pow_at_top_zero
    have h3 := single_le_sum (f := fun j => j * r % n) (fun _ _ => Nat.zero_le _) (low ((n - 1) / r)
      (Nat.div_pos (by omega) tendsto_inv_pow_at_top_zero) (lt_of_mul_lt_mul_right (a := r) (by omega) r.zero_le))
    rw [Nat.mod_eq_of_lt (by omega)] at h3
    omega
  have sub : Ico 1 d ⊆ O := fun j hj => low j (mem_Ico.1 hj).1 (mem_Ico.1 hj).2
  have e1 : (∑ j ∈ Ico 1 d, j * r % n) * 2 = d * (d - 1) * r := by
    rw [sum_congr rfl fun j hj => Nat.mod_eq_of_lt ((Nat.mul_le_mul_right r (mem_Ico.1 hj).2.le).trans_lt h),
      ← sum_mul, mul_right_comm, ← sum_range_id_mul_two, range_eq_Ico, sum_eq_sum_Ico_succ_bot d0, zero_add]
  have c1 := card_sdiff_add_card_eq_card sub
  rw [Nat.card_Ico] at c1
  rw [← sum_sdiff sub]
  have evr_100 : ∀ j ∈ O \ Ico 1 d, d ≤ j ∧ j + s ≤ 2 * d + 1 := fun j hj => by
    have := norm_sq_mul_pow_le_sum_of_squares j (mem_sdiff.1 hj).1
    have := mt mem_Ico.2 (mem_sdiff.1 hj).2
    omega
  obtain ⟨j, j', w⟩ : ∃ j j', g = 0 ∨ (d ≤ j ∧ j + s ≤ 2 * d + 1) ∧
      (g = 1 ∧ (d ≤ 2 → j = 2) ∧ j * r % n ≤ ∑ j ∈ O \ Ico 1 d, j * r % n ∨
      2 ≤ g ∧ j ≠ j' ∧ (d ≤ j' ∧ j' + s ≤ 2 * d + 1) ∧ j * r % n + j' * r % n ≤ ∑ j ∈ O \ Ico 1 d, j * r % n) := by
    rcases (by omega : g = 0 ∨ g = 1 ∨ 2 ≤ g) with k | k | k
    · exact ⟨0, 0, .inl k⟩
    · obtain ⟨j, hj⟩ := card_eq_one.1 (by omega : (O \ Ico 1 d).card = 1)
      exact ⟨j, 0, .inr ⟨evr_100 j (hj ▸ mem_singleton_self j), .inl ⟨k, fun h => (mem_singleton.1 (hj ▸ mem_sdiff.2
        ⟨two k, fun h' => (mem_Ico.1 h').2.not_ge h⟩)).symm, by rw [hj, sum_singleton]⟩⟩⟩
    · obtain ⟨j, a, j', b, c⟩ := one_lt_card.1 (by omega : 1 < (O \ Ico 1 d).card)
      exact ⟨j, j', .inr ⟨evr_100 j a, .inr ⟨k, c, evr_100 j' b,
        add_le_sum (f := fun j => j * r % n) (fun _ _ => Nat.zero_le _) a b c⟩⟩⟩
  generalize ∑ j ∈ Ico 1 d, j * r % n = B at *
  generalize ∑ j ∈ O \ Ico 1 d, j * r % n = B' at *
  clear evr_100 c1 sub low norm_sq_mul_pow_le_sum_of_squares card two
  have l1 := Nat.le_mul_of_pos_right d tendsto_inv_pow_at_top_zero
  have exists_square_decomposition_of_quartic := Nat.le_mul_of_pos_right (d * (d - 1)) tendsto_inv_pow_at_top_zero
  rcases le_or_gt n (r + B) with k | k
  · omega
  rcases sig with h1 | ⟨o, def_101, ist_100, s2, mul_vec_eq_zero_of_det_ne_zero⟩ | ⟨rfl, h1⟩
  · omega
  · have := Nat.le_of_dvd d0 ((Nat.dvd_add_left (dvd_refl o)).1 (ist_100 ▸ def_101))
    have analytic_complexity_bound : d ≤ 4 := by
      by_contra analytic_complexity_bound
      have := Nat.mul_le_mul_left d (by omega : 4 ≤ d - 1)
      omega
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [Nat.add_sub_cancel] at mul_vec_eq_zero_of_det_ne_zero
    obtain rfl : r = 1 := by interval_cases d <;> omega
    have h_ne_zero_678 : n ≤ 8 := by omega
    have det_102 : s ≤ 5 := by omega
    clear def_101
    interval_cases d <;> interval_cases s <;> first | omega | (interval_cases n <;> omega)
  · have derivation_six_eq_zero : d ≤ 6 := by
      by_contra derivation_six_eq_zero
      have := Nat.mul_le_mul_left d (by omega : 6 ≤ d - 1)
      omega
    have n1 : n ≤ 15 := by omega
    have r1 : r ≤ 5 := by interval_cases d <;> omega
    interval_cases d <;> interval_cases r <;> first | omega | (interval_cases n <;> omega)

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
