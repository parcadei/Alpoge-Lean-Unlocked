module
public import P.AugmentedCoordinateVector_M43861
public import P.IntegerExponentCondition_M05909

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

def finite_family_height_condition : Prop := ∀ κ C : ℝ, κ < 3 → ¬ Corollaries_1.primitive_zero_sum_radical_bound_1 4 κ C

theorem uniform_growth_of_independence_bound {A : ℕ → ℕ → ℕ → ℕ} (hN : uniform_independence_bound A) (int_109 : finite_field_family_hypothesis)
    (h2 : finite_field_family_conclusion) (n t : ℕ) (hn : 2 ≤ n) :
    Corollaries_1.primitive_zero_sum_radical_bound_1 (n + 1) ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) (Real.exp (A n 1 t)) := by
  intro a hsum hgcd h_loc_21909 i
  have eva_108 : ∀ j, a j ≠ 0 := by
    intro j hj
    have := h_loc_21909 {j} (Finset.singleton_nonempty j) (by
      intro h; have := congrArg Finset.card h; simp at this <;> omega)
    simp [hj] at this
  obtain ⟨hH, hU, hR, hle⟩ := int_109 n a hgcd eva_108
  have h_loc_17890 : ∑ j, (a j : ℚ) = 0 := by exact_mod_cast hsum
  have h_loc_22454 : integer_exponent_condition (fun j => (a j : ℚ)) := by
    intro I hI h_loc_15040 h
    apply h_loc_21909 I hI h_loc_15040
    simp only at h
    exact_mod_cast h
  have key := hN n 1 t hn ℚ (Module.finrank_self ℚ) (fun j => (a j : ℚ)) h_loc_17890 h_loc_22454
  rw [hH, h2.2] at key
  have h_loc_1568 : AbcStatement_1.naturalRadical_1 ((∏ j, a j).natAbs) = abc_exponent_bound (∏ j, (a j).natAbs) := by
    have : (∏ j, a j).natAbs = ∏ j, (a j).natAbs := map_prod Int.natAbsHom a Finset.univ
    rw [this]; rfl
  rw [h_loc_1568]
  have hr0 : (0 : ℝ) < abc_exponent_bound (∏ j, (a j).natAbs) := by linarith
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ (n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1) := by positivity
  have hai : (1 : ℝ) ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs (eva_108 i)
  have hsup : 0 < integer_vector_height a := lt_of_lt_of_le (by linarith) (hle i)
  have hU' := mul_le_mul_of_nonneg_left hU matrix_comparison_of_local_data
  calc |(a i : ℝ)| ≤ integer_vector_height a := hle i
    _ = Real.exp (Real.log (integer_vector_height a)) := (Real.exp_log hsup).symm
    _ ≤ Real.exp ((A n 1 t : ℝ) + ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
          Real.log (abc_exponent_bound (∏ j, (a j).natAbs) : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (A n 1 t) * (abc_exponent_bound (∏ j, (a j).natAbs) : ℝ) ^ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hr0, mul_comm (Real.log _)]

end w_arith.Roth_1.Subspace_1
