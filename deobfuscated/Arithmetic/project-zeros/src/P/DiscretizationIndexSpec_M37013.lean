module
public import Mathlib

@[expose] public section

noncomputable section
namespace com_125.Field.Quantitative_1.subspace_bound_condition

open Classical in
def prime_cutoff_index (P : ℕ) (x : ℝ) : ℕ := if h : ∃ k : ℕ, x ≤ (P : ℝ) ^ k then Nat.find h else 0

def discretization_index (P : ℕ) (x : ℝ) : ℕ := P ^ prime_cutoff_index P x

def scale_index (P : ℕ) (x : ℝ) (n : ℕ) : ℕ := discretization_index P x ^ (n + 3)

def scale_discretization_index (P : ℕ) (x : ℝ) (n q j : ℕ) : ℕ := scale_index P x n * (q / (scale_index P x n * discretization_index P x ^ j))

def natural_cutoff (P : ℕ) (x : ℝ) (n : ℕ) : ℕ := scale_index P x n * discretization_index P x

theorem discretization_index_spec {P : ℕ} (hP : 2 ≤ P) {x : ℝ} (hx : 1 < x) :
    x ≤ discretization_index P x ∧ (discretization_index P x : ℝ) < P * x ∧ P ∣ discretization_index P x := by
  have hP1 : (1 : ℝ) < P := by exact_mod_cast (show 1 < P by omega)
  have h : ∃ k : ℕ, x ≤ (P : ℝ) ^ k := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x hP1
    exact ⟨n, hn.le⟩
  have key : x ≤ (P : ℝ) ^ prime_cutoff_index P x ∧ 0 < prime_cutoff_index P x ∧
      (P : ℝ) ^ (prime_cutoff_index P x - 1) < x := by
    unfold prime_cutoff_index
    simp only [h, ↓reduceDIte]
    have hpos : 0 < Nat.find h := (Nat.find_pos h).2 (by rw [pow_zero]; exact not_le.2 hx)
    exact ⟨Nat.find_spec h, hpos, not_le.1 (Nat.find_min h (Nat.sub_lt hpos one_pos))⟩
  obtain ⟨h1, hpos, h3⟩ := key
  unfold discretization_index
  refine ⟨by push_cast; exact h1, ?_, dvd_pow_self P hpos.ne'⟩
  push_cast
  rw [← Nat.sub_add_cancel (show 1 ≤ prime_cutoff_index P x by omega), pow_succ']
  exact mul_lt_mul_of_pos_left h3 (by positivity)

private theorem discretization_index_pos (P : ℕ) (x : ℝ) : 0 < discretization_index P x := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · have h0 : prime_cutoff_index 0 x = 0 := by
      unfold prime_cutoff_index
      split_ifs with h
      · rw [Nat.find_eq_zero]
        obtain ⟨k, hk⟩ := h
        rw [pow_zero]
        refine hk.trans ?_
        rcases k with _ | k
        · simp
        · simp
      · rfl
    simp [discretization_index, h0]
  · unfold discretization_index
    exact pow_pos hP _

theorem scale_index_dvd_bounds (P : ℕ) (x : ℝ) (n q j : ℕ) :
    scale_index P x n ∣ scale_discretization_index P x n q j ∧ scale_index P x n ∣ natural_cutoff P x n ∧ discretization_index P x ∣ scale_index P x n := by
  unfold scale_discretization_index natural_cutoff scale_index
  exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_pow_self _ (by omega)⟩

theorem discretization_power_mul_le (P : ℕ) (x : ℝ) (n q j : ℕ) :
    scale_discretization_index P x n q j * discretization_index P x ^ j ≤ q ∧
      (q : ℝ) - scale_index P x n * discretization_index P x ^ j ≤ scale_discretization_index P x n q j * discretization_index P x ^ j := by
  have hΓ := discretization_index_pos P x
  have hs : 0 < scale_index P x n := by unfold scale_index; exact pow_pos hΓ _
  have hsG : 0 < scale_index P x n * discretization_index P x ^ j := Nat.mul_pos hs (pow_pos hΓ _)
  have e : scale_discretization_index P x n q j * discretization_index P x ^ j
      = q / (scale_index P x n * discretization_index P x ^ j) * (scale_index P x n * discretization_index P x ^ j) := by
    unfold scale_discretization_index; ring
  refine ⟨by rw [e]; exact Nat.div_mul_le_self _ _, ?_⟩
  have h3 : q < scale_discretization_index P x n q j * discretization_index P x ^ j + scale_index P x n * discretization_index P x ^ j := by
    rw [e]; exact Nat.lt_div_mul_add hsG
  have h4 : (q : ℝ) < (scale_discretization_index P x n q j : ℝ) * (discretization_index P x : ℝ) ^ j
      + (scale_index P x n : ℝ) * (discretization_index P x : ℝ) ^ j := by exact_mod_cast h3
  linarith

theorem scale_index_succ_mul_le (P : ℕ) (x : ℝ) (n q j : ℕ) :
    scale_discretization_index P x n q (j + 1) * discretization_index P x ≤ scale_discretization_index P x n q j := by
  unfold scale_discretization_index
  rw [pow_succ, ← mul_assoc (scale_index P x n),
    ← Nat.div_div_eq_div_mul q (scale_index P x n * discretization_index P x ^ j) (discretization_index P x),
    mul_assoc (scale_index P x n)]
  exact Nat.mul_le_mul le_rfl (Nat.div_mul_le_self _ _)

theorem refined_scale_index_bounds {P : ℕ} (hP : 2 ≤ P) {x : ℝ} (hx : 1 < x) (n q j : ℕ)
    (hq : scale_index P x n * discretization_index P x ^ j ≤ q) : scale_index P x n ≤ scale_discretization_index P x n q j ∧ 0 < scale_discretization_index P x n q j := by
  have hΓ := discretization_index_pos P x
  have hs : 0 < scale_index P x n := by unfold scale_index; exact pow_pos hΓ _
  have hsG : 0 < scale_index P x n * discretization_index P x ^ j := Nat.mul_pos hs (pow_pos hΓ _)
  have ht : 0 < q / (scale_index P x n * discretization_index P x ^ j) := Nat.div_pos hq hsG
  unfold scale_discretization_index
  exact ⟨le_mul_of_one_le_right (Nat.zero_le _) ht, Nat.mul_pos hs ht⟩

end com_125.Field.Quantitative_1.subspace_bound_condition
