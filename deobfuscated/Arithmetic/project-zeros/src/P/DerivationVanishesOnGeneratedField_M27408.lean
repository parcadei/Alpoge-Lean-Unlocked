module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness.IntermediateFieldLog

theorem derivation_vanishes_on_generated_field {β h_arg_738 B C' x Y : ℝ} {n r G' eq eq₁ w : ℕ} (hβ : 0 < β) (h_arg_9136 : 0 < h_arg_738)
    (hPL : 3 * |B| + |C'| + h_arg_738 + 300 / β + 30 ≤ Real.log x) (exponential_coordinates : 10 ^ 4 ≤ Real.log x)
    (hn : 1 ≤ n) (hrn : r ≤ n) (hw : (w : ℝ) ≤ 60 * n / β + 1) (hG : (G' : ℝ) ≤ |C'| * Real.log x)
    (heq : (n : ℝ) * Real.log x ^ 3 / 2 ≤ eq) (h_arg_3235 : eq₁ ≤ eq) (h_arg_5714 : (eq : ℝ) - eq₁ ≤ h_arg_738 * n)
    (hY : Real.log Y ≤ B * Real.log x) :
    3 * (n : ℝ) * Real.log Y + (h_arg_738 + 20) * n + 4 * w ≤ eq * Real.log 2 ∧
      6 * n + (G' + 1) * r + 3 * n ≤ eq₁ - 3 * w - 9 * n ∧
      3 * (n : ℝ) * Real.log Y + n ≤ ((eq₁ - 3 * w - 9 * n : ℕ) : ℝ) * Real.log 2 := by
  set L := Real.log x
  have analytic_polynomial_condition_of_special_linear : 0 ≤ 300 / β := by positivity
  have h_le_6021 := abs_nonneg B
  have h_mem_1968 := abs_nonneg C'
  have h_lt_325 : (0 : ℝ) < L := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := by linarith
  have h_loc_19079 : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hne_106 : (0 : ℝ) ≤ G' := Nat.cast_nonneg G'
  have h_loc_24718 : (0 : ℝ) ≤ eq := Nat.cast_nonneg eq
  have hw' : (w : ℝ) ≤ n * L / 5 + n := by
    have h1 : 60 * (n : ℝ) / β = n * (300 / β) / 5 := by ring
    have h2 : (n : ℝ) * (300 / β) ≤ n * L := mul_le_mul_of_nonneg_left (by linarith) form_nonneg_of_mem
    linarith
  have e1 : (n : ℝ) * 10 ^ 4 ≤ n * L := mul_le_mul_of_nonneg_left exponential_coordinates form_nonneg_of_mem
  have e2 : (n : ℝ) * (L * 10 ^ 4) ≤ n * (L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left exponential_coordinates h_lt_325.le) form_nonneg_of_mem
  have spe_100 : (n : ℝ) * (L * L * 10 ^ 4) ≤ n * (L * L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left exponential_coordinates (by positivity)) form_nonneg_of_mem
  have h_loc_24771 : (n : ℝ) * Real.log Y ≤ n * (|B| * L) := by
    apply mul_le_mul_of_nonneg_left _ form_nonneg_of_mem
    exact hY.trans (mul_le_mul_of_nonneg_right (le_abs_self B) h_lt_325.le)
  have hnB : (n : ℝ) * (L * (3 * |B|)) ≤ n * (L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) h_lt_325.le) form_nonneg_of_mem
  have h_loc_18296 : (n : ℝ) * h_arg_738 ≤ n * L := mul_le_mul_of_nonneg_left (by linarith) form_nonneg_of_mem
  have h_loc_3591 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    linarith
  have h_loc_16193 : (eq : ℝ) * (1 / 2) ≤ eq * Real.log 2 := mul_le_mul_of_nonneg_left h_loc_3591 h_loc_24718
  have ha : 3 * (n : ℝ) * Real.log Y + (h_arg_738 + 20) * n + 4 * w ≤ eq * Real.log 2 := by
    linarith
  have h_mem_2016 : ((G' : ℝ) + 1) * r ≤ (|C'| * L + 1) * n :=
    mul_le_mul (by linarith) h_loc_19079 hr0 (by positivity)
  have twice_const_le : (n : ℝ) * (L * |C'|) ≤ n * (L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) h_lt_325.le) form_nonneg_of_mem
  have h_loc_17422 : (6 * n + (G' + 1) * r + 3 * n + (3 * w + 9 * n) : ℝ) ≤ eq₁ := by
    linarith
  have log_height_nat_cast_le_finrank_mul : 6 * n + (G' + 1) * r + 3 * n + (3 * w + 9 * n) ≤ eq₁ := by exact_mod_cast h_loc_17422
  have hle : 3 * w + 9 * n ≤ eq₁ := le_trans (Nat.le_add_left _ _) log_height_nat_cast_le_finrank_mul
  have hb : 6 * n + (G' + 1) * r + 3 * n ≤ eq₁ - 3 * w - 9 * n := by
    rw [Nat.sub_sub]
    exact Nat.le_sub_of_add_le log_height_nat_cast_le_finrank_mul
  have hcast : ((eq₁ - 3 * w - 9 * n : ℕ) : ℝ) = eq₁ - (3 * w + 9 * n) := by
    rw [Nat.sub_sub, Nat.cast_sub hle]
    push_cast
    ring
  have hle' : (3 * w + 9 * n : ℝ) ≤ eq₁ := by exact_mod_cast hle
  have hD0 : (0 : ℝ) ≤ eq₁ - (3 * w + 9 * n) := by linarith
  have hD : ((eq₁ : ℝ) - (3 * w + 9 * n)) * (1 / 2) ≤ (eq₁ - (3 * w + 9 * n)) * Real.log 2 :=
    mul_le_mul_of_nonneg_left h_loc_3591 hD0
  refine ⟨ha, hb, ?_⟩
  rw [hcast]
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness.IntermediateFieldLog
