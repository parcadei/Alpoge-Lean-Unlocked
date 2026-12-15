import P.NumberFieldCoordinateConditions_M09847

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 Polynomial Val
open scoped NNReal Classical

theorem abs_coeff_le_pow (v : AbsoluteValue base_field ℝ) (p : ℕ → base_field) (n : ℕ) (t : ℝ)
    (hp : ∀ i < n, v (p (i + 1)) ≤ t ^ (i + 1)) (k : ℕ) (val_151 : 1 ≤ k) (analytic_bound_of_normalizer_reduction : k ≤ n) :
    v (p k) ≤ t ^ k := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  exact hp i (by omega)

theorem abs_factorial_antitone (v : AbsoluteValue base_field ℝ) (wed_100 : IsNonarchimedean v) {a b : ℕ}
    (hab : a ≤ b) : v (b.factorial : base_field) ≤ v (a.factorial : base_field) := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hab
  have h1 : v (c : base_field) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) wed_100
  rw [hc, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (v.nonneg _) h1

theorem newton_recurrence_absolute_bound (v : AbsoluteValue base_field ℝ) (e p : ℕ → base_field) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (he0 : e 0 = 1) (hN : ∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * p (j - i))
    (hp : ∀ i < n, v (p (i + 1)) ≤ t ^ (i + 1)) (wed_100 : ∀ j : ℕ, v j = j) :
    ∀ j ≤ n, v (e j) ≤ t ^ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjn
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [he0]
    · have hsum : (j : ℝ) * v (e j) ≤ ∑ _i ∈ Finset.range j, t ^ j := by
        rw [← wed_100 j, ← map_mul, hN j, AbsoluteValue.map_neg]
        refine (v.sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hi' := Finset.mem_range.mp hi
        rw [map_mul]
        calc v (e i) * v (p (j - i)) ≤ t ^ i * t ^ (j - i) :=
              mul_le_mul (ih i hi' (by omega)) (abs_coeff_le_pow v p n t hp _ (by omega) (by omega))
                (v.nonneg _) (pow_nonneg ht _)
          _ = t ^ j := by rw [← pow_add]; congr 1; omega
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have h_lt_753 : (0 : ℝ) < j := by exact_mod_cast hj
      exact le_of_mul_le_mul_left hsum h_lt_753

theorem newton_recurrence_nonarchimedean_bound (v : AbsoluteValue base_field ℝ) (e p : ℕ → base_field) (n : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (he0 : e 0 = 1)
    (hN : ∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * p (j - i))
    (hp : ∀ i < n, v (p (i + 1)) ≤ t ^ (i + 1)) (wed_100 : IsNonarchimedean v) :
    ∀ j ≤ n, v (j.factorial : base_field) * v (e j) ≤ t ^ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjn
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [he0]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      obtain ⟨i, hi, hle⟩ := wed_100.finset_image_add_of_nonempty
        (fun i => e i * p (k + 1 - i)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k))
      have hi' := Finset.mem_range.mp hi
      have h1 : v ((k + 1 : ℕ) : base_field) * v (e (k + 1)) ≤ v (e i) * v (p (k + 1 - i)) := by
        have h2 : v (((k + 1 : ℕ) : base_field) * e (k + 1)) =
            v (∑ i ∈ Finset.range (k + 1), e i * p (k + 1 - i)) := by
          rw [hN, AbsoluteValue.map_neg]
        rw [map_mul] at h2
        rw [h2, ← map_mul]
        exact hle
      have hf : v (k.factorial : base_field) ≤ v (i.factorial : base_field) :=
        abs_factorial_antitone v wed_100 (by omega)
      calc v ((k + 1).factorial : base_field) * v (e (k + 1))
          = v (k.factorial : base_field) * (v ((k + 1 : ℕ) : base_field) * v (e (k + 1))) := by
            rw [Nat.factorial_succ, Nat.cast_mul, map_mul]; ring
        _ ≤ v (k.factorial : base_field) * (v (e i) * v (p (k + 1 - i))) :=
            mul_le_mul_of_nonneg_left h1 (v.nonneg _)
        _ ≤ v (i.factorial : base_field) * v (e i) * v (p (k + 1 - i)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hf (v.nonneg _)) (v.nonneg _)
        _ ≤ t ^ i * t ^ (k + 1 - i) :=
            mul_le_mul (ih i (by omega) (by omega))
              (abs_coeff_le_pow v p n t hp _ (by omega) (by omega))
              (v.nonneg _) (pow_nonneg ht _)
        _ = t ^ (k + 1) := by rw [← pow_add]; congr 1; omega

theorem absolute_value_bound_48 : absolute_height_lower_bound := by
  intro v e p n z t ht he0 hN scaled_root_bound hp
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [he0] at scaled_root_bound
    · exact h
  have hS : z ^ n = -∑ j ∈ Finset.range n, e (j + 1) * z ^ (n - (j + 1)) := by
    rw [Finset.sum_range_succ', he0, Nat.sub_zero, one_mul] at scaled_root_bound
    linear_combination scaled_root_bound
  have hw : v z ^ n = v (∑ j ∈ Finset.range n, e (j + 1) * z ^ (n - (j + 1))) := by
    rw [← map_pow, hS, AbsoluteValue.map_neg]
  have hsplit : ∀ j < n, v z ^ n = v z ^ (j + 1) * v z ^ (n - (j + 1)) := fun j hj => by
    rw [← pow_add]; congr 1; omega
  refine ⟨fun wed_100 => ?_, fun hna => ?_⟩
  · have hb := newton_recurrence_absolute_bound v e p n t ht he0 hN hp wed_100
    by_contra hlt
    rw [not_le] at hlt
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlo_166 : t ≤ v z := le_trans (le_mul_of_one_le_left ht hn1) hlt.le
    have h_loc_10126 : 0 < v z := lt_of_le_of_lt (by positivity) hlt
    have hle : v z ^ n ≤ n * t * v z ^ (n - 1) := by
      rw [hw]
      refine (v.sum_le _ _).trans ?_
      calc ∑ j ∈ Finset.range n, v (e (j + 1) * z ^ (n - (j + 1)))
          ≤ ∑ _j ∈ Finset.range n, t * v z ^ (n - 1) := Finset.sum_le_sum fun j hj => by
            have hj' := Finset.mem_range.mp hj
            rw [map_mul, map_pow]
            calc v (e (j + 1)) * v z ^ (n - (j + 1)) ≤ t ^ (j + 1) * v z ^ (n - (j + 1)) :=
                  mul_le_mul_of_nonneg_right (hb _ (by omega)) (by positivity)
              _ = t * (t ^ j * v z ^ (n - (j + 1))) := by ring
              _ ≤ t * (v z ^ j * v z ^ (n - (j + 1))) := by gcongr
              _ = t * v z ^ (n - 1) := by rw [← pow_add]; congr 2; omega
        _ = n * t * v z ^ (n - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hsucc : v z ^ n = v z * v z ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hsucc] at hle
    have := le_of_mul_le_mul_right hle (pow_pos h_loc_10126 _)
    linarith
  · have hb := newton_recurrence_nonarchimedean_bound v e p n t ht he0 hN hp hna
    by_contra hlt
    rw [not_le] at hlt
    have harnack_imaginary_part : v (n.factorial : base_field) ≤ 1 :=
      IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
    have hpos : 0 < v (n.factorial : base_field) * v z := lt_of_le_of_lt ht hlt
    have h_lt_942 : 0 < v (n.factorial : base_field) := by
      rcases (v.nonneg (n.factorial : base_field)).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
    have h_loc_10126 : 0 < v z := by
      rcases (v.nonneg z).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)
    obtain ⟨j, hj, hle⟩ := hna.finset_image_add_of_nonempty
      (fun j => e (j + 1) * z ^ (n - (j + 1))) (Finset.nonempty_range_iff.mpr hn.ne')
    have hj' := Finset.mem_range.mp hj
    rw [← hw, map_mul, map_pow] at hle
    have hf : v (n.factorial : base_field) ≤ v ((j + 1).factorial : base_field) :=
      abs_factorial_antitone v hna (by omega)
    have hlo_148 : 0 < v z ^ (n - (j + 1)) := pow_pos h_loc_10126 _
    have key : v (n.factorial : base_field) * v z ^ n < v (n.factorial : base_field) * v z ^ n := by
      calc v (n.factorial : base_field) * v z ^ n
          ≤ v (n.factorial : base_field) * (v (e (j + 1)) * v z ^ (n - (j + 1))) :=
            mul_le_mul_of_nonneg_left hle h_lt_942.le
        _ ≤ v ((j + 1).factorial : base_field) * v (e (j + 1)) * v z ^ (n - (j + 1)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hf (v.nonneg _)) hlo_148.le
        _ ≤ t ^ (j + 1) * v z ^ (n - (j + 1)) :=
            mul_le_mul_of_nonneg_right (hb _ (by omega)) hlo_148.le
        _ < (v (n.factorial : base_field) * v z) ^ (j + 1) * v z ^ (n - (j + 1)) :=
            mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt ht (by omega)) hlo_148
        _ = v (n.factorial : base_field) ^ (j + 1) * v z ^ n := by
            rw [mul_pow, mul_assoc, ← hsplit j hj']
        _ ≤ v (n.factorial : base_field) * v z ^ n :=
            mul_le_mul_of_nonneg_right (pow_le_of_le_one h_lt_942.le harnack_imaginary_part (by omega))
              (pow_nonneg (v.nonneg _) _)
    exact lt_irrefl _ key

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
