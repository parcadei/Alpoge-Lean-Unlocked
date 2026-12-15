import P.AbsPowerBound_M23956

namespace ExplicitBounds_1

def finite_sum_bound_2 : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → AbsPowerBound Q x w → w ≤ w' →
  AbsPowerBound Q x w'

def finite_weight_condition_9 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [AbsPowerBound Q x w]
  [AbsPowerBound Q y w'], AbsPowerBound Q (x * y) (w + w')

def real_sum_comparison : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [AbsPowerBound Q x w]
  [AbsPowerBound Q y w'], AbsPowerBound Q (x + y) (max w w' + 1)

def finite_average_condition : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [AbsPowerBound Q x w],
  AbsPowerBound Q (x ^ k) (k * w)

def weighted_sum_condition_2 : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [AbsPowerBound Q x w],
  AbsPowerBound Q (√x) ((w + 1) / 2)

def real_family_bound : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], AbsPowerBound Q (k : ℝ) k

def finite_sum_condition_2 : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ),
  1 ≤ Q → (s.card : ℝ) ≤ Q ^ k → (∀ i ∈ s, AbsPowerBound Q (f i) w) → AbsPowerBound Q (∑ i ∈ s, f i) (k + w)

theorem finite_sum_real_bound : finite_sum_bound_2 := fun _ _ _ _ hQ hx hw =>
  ⟨hx.abs_le.trans (zpow_le_zpow_right₀ hQ hw)⟩

theorem finite_sum_real_estimate : finite_weight_condition_9 := by
  intro Q x y w w' hQ hx hy
  have h_ne_zero_368 : 0 < Q := zero_lt_one.trans_le hQ.out
  refine ⟨?_⟩
  rw [abs_mul, zpow_add₀ h_ne_zero_368.ne']
  exact mul_le_mul hx.abs_le hy.abs_le (abs_nonneg _) (zpow_nonneg h_ne_zero_368.le _)

theorem finite_real_condition_2 : real_sum_comparison := by
  intro Q x y w w' hQ hx hy
  have h_le_3344 : (2 : ℝ) ≤ Q := hQ.out
  have h_loc_3705 : (1 : ℝ) ≤ Q := by linarith
  have h1 := hx.abs_le.trans (zpow_le_zpow_right₀ h_loc_3705 (le_max_left w w'))
  have h2 := hy.abs_le.trans (zpow_le_zpow_right₀ h_loc_3705 (le_max_right w w'))
  have h3 : 0 ≤ Q ^ max w w' := zpow_nonneg (by linarith) _
  refine ⟨?_⟩
  rw [zpow_add_one₀ (by linarith)]
  nlinarith [abs_add_le x y]

theorem finite_real_comparison : finite_average_condition := by
  intro Q x w k hQ hx
  refine ⟨?_⟩
  rw [abs_pow, mul_comm, zpow_mul, zpow_natCast]
  gcongr
  exact hx.abs_le

theorem finite_sum_real_inequality : weighted_sum_condition_2 := by
  intro Q x w hQ hx
  have h_loc_3705 : (1 : ℝ) ≤ Q := hQ.out
  have h_ne_zero_368 : 0 < Q := zero_lt_one.trans_le h_loc_3705
  set m : ℤ := (w + 1) / 2
  have hx' : x ≤ Q ^ m * Q ^ m := by
    rw [← zpow_add₀ h_ne_zero_368.ne']
    exact (le_abs_self x).trans (hx.abs_le.trans (zpow_le_zpow_right₀ h_loc_3705 (by omega)))
  refine ⟨?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg x)]
  exact (Real.sqrt_le_sqrt hx').trans_eq (Real.sqrt_mul_self (zpow_nonneg h_ne_zero_368.le m))

theorem finite_real_parameter_bound : real_family_bound := by
  intro Q k hQ
  refine ⟨?_⟩
  rw [zpow_natCast, Nat.abs_cast]
  calc (k : ℝ) ≤ 2 ^ k := mod_cast Nat.lt_two_pow_self.le
    _ ≤ Q ^ k := by gcongr; exact hQ.out

theorem finite_set_condition_1 : finite_sum_condition_2 := by
  intro ι Q s f w k hQ hcard hf
  have h_ne_zero_368 : 0 < Q := zero_lt_one.trans_le hQ
  refine ⟨?_⟩
  calc |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ _i ∈ s, Q ^ w := Finset.sum_le_sum fun i hi => (hf i hi).abs_le
    _ = s.card * Q ^ w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Q ^ k * Q ^ w := by gcongr
    _ = Q ^ ((k : ℤ) + w) := by rw [zpow_add₀ h_ne_zero_368.ne', zpow_natCast]

end ExplicitBounds_1
