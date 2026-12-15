module
public import P.FiniteEvaluationCondition_M00949

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1

private lemma sum_neg_rpow_ioc_le {s : ℝ} (hs : 1 < s) {Y Z : ℕ} (hY : 1 ≤ Y) (h_loc_1991 : Y ≤ Z) :
    ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-s) ≤ (Y : ℝ) ^ (1 - s) / (s - 1) := by
  have h_mem_1528 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Icc (Y : ℝ) Z) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le h_mem_1528 hx.1) hxy (by linarith)
  have hsum := hanti.sum_le_integral_Ico h_loc_1991
  have h_mem_1093 : ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-s) = ∑ i ∈ Finset.Ico Y Z, ((i + 1 : ℕ) : ℝ) ^ (-s) := by
    rw [Finset.sum_Ico_add' (fun d : ℕ => (d : ℝ) ^ (-s)), Finset.Ico_add_one_add_one_eq_Ioc]
  have hint : ∫ x in (Y : ℝ)..(Z : ℝ), x ^ (-s) = ((Z : ℝ) ^ (1 - s) - (Y : ℝ) ^ (1 - s)) / (1 - s) := by
    rw [integral_rpow]
    · ring_nf
    · right
      refine ⟨by linarith, fun h0 => ?_⟩
      rw [Set.uIcc_of_le (by exact_mod_cast h_loc_1991)] at h0
      linarith [h0.1]
  rw [h_mem_1093]
  refine hsum.trans (le_of_eq_of_le hint ?_)
  have int_109 : 0 ≤ (Z : ℝ) ^ (1 - s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h1 : ((Z : ℝ) ^ (1 - s) - (Y : ℝ) ^ (1 - s)) / (1 - s) =
      ((Y : ℝ) ^ (1 - s) - (Z : ℝ) ^ (1 - s)) / (s - 1) := by
    rw [← neg_sub, ← neg_sub s 1, neg_div_neg_eq]
  rw [h1]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

private lemma one_div_sub_one_le {M : ℕ} {s : ℝ} (hM : 1 ≤ M) (hs : 1 + 1 / (M : ℝ) ≤ s) :
    1 / (s - 1) ≤ (M : ℝ) := by
  have first_period_eq : (0 : ℝ) < M := by exact_mod_cast hM
  have hinv : 0 < 1 / (M : ℝ) := by positivity
  rw [div_le_iff₀ (by linarith)]
  have h : 1 / (M : ℝ) * M = 1 := by field_simp
  nlinarith

theorem finite_set_estimate_8 : finite_rpow_tail_bound := by
  intro M s hM hs Y Z hY
  have first_period_eq : (0 : ℝ) < M := by exact_mod_cast hM
  have hs1 : 1 < s := by linarith [show (0 : ℝ) < 1 / (M : ℝ) by positivity]
  have h_mem_1290 : 0 ≤ (Y : ℝ) ^ (1 - s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases le_total Y Z with h_loc_1991 | h_le_5853
  · refine (sum_neg_rpow_ioc_le hs1 hY h_loc_1991).trans ?_
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (one_div_sub_one_le hM hs) h_mem_1290
  · rw [Finset.Ioc_eq_empty_of_le h_le_5853, Finset.sum_empty]
    positivity

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
