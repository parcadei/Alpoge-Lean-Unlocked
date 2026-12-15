module
public import Mathlib

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.Order.FiniteNonnegativeSums

def combined_weight (x y s t : ℝ≥0) : ℝ≥0 := min y t - max x s

theorem weight_pair_comm (x y s t : ℝ≥0) : combined_weight x y s t = combined_weight s t x y := by
  simp only [combined_weight, min_comm, max_comm]

theorem coe_interval_increment {x y s t : ℝ≥0} (hst : s ≤ t) :
    (combined_weight x y s t : ℝ) = ((min y t - x : ℝ≥0) : ℝ) - ((min y s - x : ℝ≥0) : ℝ) := by
  simp only [combined_weight, NNReal.coe_sub_def, NNReal.coe_min, NNReal.coe_max]
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  have hx := x.2
  have hs := s.2
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem interval_overlap_eq_zero_of_le {x y s t : ℝ≥0} (h : y ≤ s) : combined_weight x y s t = 0 := by
  unfold combined_weight
  exact tsub_eq_zero_of_le ((min_le_left y t).trans (h.trans (le_max_right x s)))

theorem sum_overlap_eq_sub {u v : ℕ → ℝ≥0} (hu : Antitone u) (wed_100 : Antitone v) (h0 : u 0 = v 0) {N : ℕ}
    (hN : v N = 0) (j : ℕ) :
    ∑ j' ∈ Finset.range N, combined_weight (u (j + 1)) (u j) (v (j' + 1)) (v j') = u j - u (j + 1) := by
  apply NNReal.coe_injective
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun j' _ => coe_interval_increment (wed_100 (Nat.le_succ j')),
    Finset.sum_range_sub' (fun k => ((min (u j) (v k) - u (j + 1) : ℝ≥0) : ℝ)) N, hN, ← h0,
    min_eq_left (hu (Nat.zero_le j))]
  simp

theorem sum_interval_overlap_eq_sub {u v : ℕ → ℝ≥0} (hu : Antitone u) (wed_100 : Antitone v) (h0 : u 0 = v 0) {N : ℕ}
    (hN : u N = 0) (j' : ℕ) :
    ∑ j ∈ Finset.range N, combined_weight (u (j + 1)) (u j) (v (j' + 1)) (v j') = v j' - v (j' + 1) := by
  simp only [weight_pair_comm (u _)]
  exact sum_overlap_eq_sub wed_100 hu h0.symm hN j'

end com_125.Cone.Order.FiniteNonnegativeSums
