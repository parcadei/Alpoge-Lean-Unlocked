import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.A.FiniteCombinatorics

theorem log_ratio_le_twice_log_inv (θ κ ρ η : ℝ) (hκ : 1 ≤ κ) (hθ : 0 < θ) (h_le_5931 : θ ≤ 1 / (16 * κ)) (hρ : 0 < ρ)
    (hη : 0 < η) (hX : 1 ≤ Real.log (1 / η)) :
    max (Real.log (θ * ρ / 2) - Real.log (η * ρ / (4 * κ))) 0 / Real.log 2 ≤
      2 * Real.log (1 / η) := by
  have h_loc_8506 : 0 < κ := by linarith
  have h_lt_780 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have e : Real.log (η * ρ / (4 * κ)) = Real.log (ρ / (4 * κ)) - Real.log (1 / η) := by
    rw [show η * ρ / (4 * κ) = (ρ / (4 * κ)) / (1 / η) by field_simp,
      Real.log_div (by positivity) (by positivity)]
  have h1 : Real.log (θ * ρ / 2) ≤ Real.log (ρ / (4 * κ)) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : θ * (16 * κ) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at h_le_5931
      linarith
    nlinarith
  rw [e, div_le_iff₀ (by linarith)]
  refine max_le ?_ (by nlinarith)
  nlinarith

theorem log_interval_length_le (μ : ℕ) (η L a : ℝ) (hη : 0 < η) (coefficient_norm_4 : 1 ≤ L) (h_loc_16413 : L = 2 * ((μ : ℝ) + 1) / η)
    (hX : 1 ≤ Real.log (1 / η)) :
    max (a + Real.log L - (a - Real.log L)) 0 / Real.log 2 + 2 ≤
      (8 * μ + 14) * Real.log (1 / η) := by
  have h_lt_780 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have e : a + Real.log L - (a - Real.log L) = 2 * Real.log L := by ring
  have h_lt_325 : 0 ≤ Real.log L := Real.log_nonneg coefficient_norm_4
  rw [e, max_eq_left (by positivity)]
  have h_le_7995 : Real.log L ≤ 2 * ((μ : ℝ) + 1) - 1 + Real.log (1 / η) := by
    have e2 : L = (2 * ((μ : ℝ) + 1)) * (1 / η) := by rw [h_loc_16413]; ring
    rw [e2, Real.log_mul (by positivity) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * ((μ : ℝ) + 1) by positivity)]
  have h3 : 2 * Real.log L / Real.log 2 ≤ 4 * Real.log L := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ
  nlinarith

theorem card_union_biunion_le (field_absolute_value : Finset ℤ) {K : Type} [Fintype K] (h_mem_1850 : K → Finset ℤ)
    (A B : ℝ) (hI0 : (field_absolute_value.card : ℝ) ≤ A) (h_loc_6593 : ∀ x, ((h_mem_1850 x).card : ℝ) ≤ B) :
    ((field_absolute_value ∪ Finset.univ.biUnion h_mem_1850).card : ℝ) ≤ A + Fintype.card K * B := by
  have h1 : (Finset.univ.biUnion h_mem_1850).card ≤ ∑ x, (h_mem_1850 x).card := Finset.card_biUnion_le
  have h2 : (((Finset.univ.biUnion h_mem_1850).card : ℕ) : ℝ) ≤ ∑ x, (((h_mem_1850 x).card : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h3 : ∑ x, (((h_mem_1850 x).card : ℕ) : ℝ) ≤ Fintype.card K * B := by
    refine (Finset.sum_le_sum fun x _ => h_loc_6593 x).trans ?_
    simp
  have h4 := Finset.card_union_le field_absolute_value (Finset.univ.biUnion h_mem_1850)
  have h5 : (((field_absolute_value ∪ Finset.univ.biUnion h_mem_1850).card : ℕ) : ℝ) ≤
      (field_absolute_value.card : ℝ) + ((Finset.univ.biUnion h_mem_1850).card : ℝ) := by exact_mod_cast h4
  linarith

end EllipticFunctionArithmetic.A.FiniteCombinatorics
