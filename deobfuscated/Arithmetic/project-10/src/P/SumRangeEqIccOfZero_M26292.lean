module

public import P.NumberFieldExtensionProperty_M49231

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Finset

private theorem sum_range_eq_icc_of_zero {g : ℕ → ℝ} (h₀ : g 0 = 0) (N : ℕ) :
    ∑ n ∈ range (N + 1), g n = ∑ n ∈ Icc 1 N, g n := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot N.succ_pos, h₀, zero_add]
  rfl

private theorem weighted_tsum_le {c : ℕ → ℝ} {M : ℝ} (hc₀ : c 0 = 0)
    (h_loc_24109 : ∀ N : ℕ, ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M) :
    Summable (fun n : ℕ => |c n| * (n : ℝ) ^ ((1 : ℝ) / 36)) ∧
      ∑' n : ℕ, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M := by
  have house_nonneg_1 (n : ℕ) : 0 ≤ |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) := by positivity
  have hrange (N : ℕ) : ∑ n ∈ range N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M := by
    calc _ ≤ ∑ n ∈ range (N + 1), |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 N.le_succ) fun n _ _ =>
            house_nonneg_1 n
      _ = ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) :=
          sum_range_eq_icc_of_zero (by simp [hc₀]) N
      _ ≤ M := h_loc_24109 N
  exact ⟨summable_of_sum_range_le house_nonneg_1 hrange, Real.tsum_le_of_sum_range_le house_nonneg_1 hrange⟩

private theorem summable_abs_of_weighted_bound {c : ℕ → ℝ} {M : ℝ} (hc₀ : c 0 = 0)
    (h_loc_24109 : ∀ N : ℕ, ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M) :
    Summable fun n => |c n| := by
  refine (weighted_tsum_le hc₀ h_loc_24109).1.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [hc₀]
  · exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_rpow (Nat.one_le_cast.2 hn) (by norm_num))

private theorem abs_partial_sum_sub_tsum_le_power {c : ℕ → ℝ} {M : ℝ} (hc₀ : c 0 = 0)
    (h_loc_24109 : ∀ N : ℕ, ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M) {Y : ℝ}
    (hY : 1 ≤ Y) :
    |∑ n ∈ Icc 1 ⌊Y⌋₊, c n - ∑' n, c n| ≤ M * Y ^ (-(1 : ℝ) / 36) := by
  obtain ⟨hg, h_le_8841⟩ := weighted_tsum_le hc₀ h_loc_24109
  have habs := summable_abs_of_weighted_bound hc₀ h_loc_24109
  have h_mem_2286 : 0 < Y := one_pos.trans_le hY
  set N := ⌊Y⌋₊
  set g : ℕ → ℝ := fun n => |c n| * (n : ℝ) ^ ((1 : ℝ) / 36)
  rw [← sum_range_eq_icc_of_zero hc₀, ← habs.of_abs.sum_add_tsum_nat_add (N + 1),
    sub_add_cancel_left, abs_neg]
  have htail (k : ℕ) : |c (k + (N + 1))| ≤ g (k + (N + 1)) * Y ^ (-(1 : ℝ) / 36) := by
    have hlt : Y < ((k + (N + 1) : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.lt_floor_add_one Y, (k.cast_nonneg : (0 : ℝ) ≤ k)]
    have ten_101 : Y ^ ((1 : ℝ) / 36) ≤ ((k + (N + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 36) :=
      Real.rpow_le_rpow h_mem_2286.le hlt.le (by norm_num)
    rw [neg_div, Real.rpow_neg h_mem_2286.le, mul_assoc]
    refine le_mul_of_one_le_right (abs_nonneg _) ?_
    rwa [← div_eq_mul_inv, one_le_div (by positivity)]
  have h_loc_9183 : Summable fun k => |c (k + (N + 1))| := (summable_nat_add_iff _).2 habs
  have h_loc_528 : Summable fun k => g (k + (N + 1)) := (summable_nat_add_iff _).2 hg
  calc |∑' k, c (k + (N + 1))| ≤ ∑' k, |c (k + (N + 1))| := by
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun k => c (k + (N + 1))) h_loc_9183
      _ ≤ ∑' k, g (k + (N + 1)) * Y ^ (-(1 : ℝ) / 36) :=
        Summable.tsum_le_tsum htail h_loc_9183 (h_loc_528.mul_right _)
      _ = (∑' k, g (k + (N + 1))) * Y ^ (-(1 : ℝ) / 36) := tsum_mul_right
      _ ≤ M * Y ^ (-(1 : ℝ) / 36) := by
        gcongr
        calc ∑' k, g (k + (N + 1)) ≤ ∑' n, g n := by
              rw [← hg.sum_add_tsum_nat_add (N + 1)]
              exact le_add_of_nonneg_left (sum_nonneg fun n _ => by positivity)
          _ ≤ M := h_le_8841

theorem prime_sum_tail_estimate : prime_sum_tail_condition := by
  intro hmul h_loc_24109 h_loc_3113 h_mem_1045 f hf
  obtain ⟨hc₀, hc₁, h_loc_18593⟩ := hmul f hf
  have habs := summable_abs_of_weighted_bound hc₀ (h_loc_24109 f hf)
  have hlocal (p : Nat.Primes) : ∑' e, arithmetic_count_weight f (p ^ e) = local_polynomial_weight f p := by
    unfold local_polynomial_weight
    split_ifs with hp
    · have h23 : (p : ℕ) = 2 ∨ (p : ℕ) = 3 := by
        have h₂ := p.2.two_le
        have h₄ : (p : ℕ) ≠ 4 := fun h => absurd (h ▸ p.2) (by norm_num)
        omega
      exact (h_mem_1045 f p h23).1.tsum_eq
    · exact (h_loc_3113 f p p.2 (not_lt.1 hp)).1.tsum_eq
  have height_bound_prod : HasProd (fun p : Nat.Primes => local_polynomial_weight f p) (∑' n, arithmetic_count_weight f n) := by
    simpa only [hlocal] using EulerProduct.eulerProduct_hasProd hc₁
      (fun {m n} h => h_loc_18593 m n h) (by simpa only [Real.norm_eq_abs] using habs) hc₀
  refine ⟨height_bound_prod.multipliable, fun Y hY => ?_⟩
  rw [height_bound_prod.tprod_eq]
  exact abs_partial_sum_sub_tsum_le_power hc₀ (h_loc_24109 f hf) hY

end Corollaries_1.ConductorCount_1
