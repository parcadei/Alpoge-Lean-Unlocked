module
public import P.PeriodicCountError_M04600
public import P.FiniteMatrixExponentEstimate_M35764

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

namespace squarefree_gap_frequency_cauchy

theorem periodic_count_error_bound_1 (hper : periodic_count_error) (h_loc_2391 : real_estimate_condition_2)
    (hdiff : real_estimate_condition) {g j z N : ℕ} (hg : 1 ≤ g) (hz : z = 8 * (g + 1) * (j + 1) + 1)
    (hMN : 128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g ≤ N) (h_loc_10654 : 8 * (j + 1) * z.factorial ^ 2 ≤ N) :
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ prime_cutoff_1 m = g}.ncard : ℝ) / N -
        ({m : ℕ | m < z.factorial ^ 2 ∧ prime_selection_condition_1 z g m}.ncard : ℝ) / (z.factorial ^ 2 : ℕ)| ≤
      1 / (2 * ((j : ℝ) + 1)) := by
  have tan_101 : 0 < z.factorial ^ 2 := by positivity
  have h_le_1119 : (0 : ℝ) < N := by
    have : 0 < N := lt_of_lt_of_le (by positivity) h_loc_10654
    exact_mod_cast this
  have h_loc_8029 : 8 * ((j : ℝ) + 1) * ((z.factorial ^ 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast h_loc_10654
  have h_mem_1236 : (z : ℝ) = 8 * ((g : ℝ) + 1) * ((j : ℝ) + 1) + 1 := by rw [hz]; push_cast; ring
  have hcb := exists_squarefree_gap_density_1.finite_matrix_exponent_estimate (g := g) (z := z) (M := 128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1)
    (N := N) (η := 1 / (4 * ((j : ℝ) + 1))) (by positivity)
    (by rw [h_mem_1236]; field_simp; nlinarith)
    (by push_cast; field_simp; nlinarith) hMN
  have module_condition_of_valuation_and_aut := hdiff z g N (by omega) hg
  have hpc := hper (prime_selection_condition_1 z g) _ tan_101 (fun m => h_loc_2391 z g m) N
  have h_monic_15 : (0 : ℝ) < ((z.factorial ^ 2 : ℕ) : ℝ) := by exact_mod_cast tan_101
  generalize ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ prime_cutoff_1 m = g}.ncard : ℝ) = a at *
  generalize ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ prime_selection_condition_1 z g m}.ncard : ℝ) = b at *
  generalize ({m : ℕ | m < z.factorial ^ 2 ∧ prime_selection_condition_1 z g m}.ncard : ℝ) = c at *
  generalize ((z.factorial ^ 2 : ℕ) : ℝ) = q at *
  have h_loc_24483 : 2 * q ≤ 1 / (4 * ((j : ℝ) + 1)) * N := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; nlinarith
  have h_le_3987 : |a - c / q * N| ≤ 1 / (2 * ((j : ℝ) + 1)) * N := by
    calc |a - c / q * N| ≤ |a - b| + |b - c / q * N| := abs_sub_le a b _
      _ ≤ 1 / (4 * ((j : ℝ) + 1)) * N + 1 / (4 * ((j : ℝ) + 1)) * N := by linarith
      _ = 1 / (2 * ((j : ℝ) + 1)) * N := by field_simp; ring
  have e : a / N - c / q = (a - c / q * N) / N := by field_simp
  rw [e, abs_div, abs_of_pos h_le_1119, div_le_iff₀ h_le_1119]
  exact h_le_3987

end squarefree_gap_frequency_cauchy

open squarefree_gap_frequency_cauchy in
theorem cauchy_squarefree_gap_frequency : squarefree_gap_frequency_cauchy := by
  intro hper h_loc_2391 hdiff g hg j N N' hN hN'
  have hM : ∀ {N}, prime_index_bound_1 g j ≤ N → 128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g ≤ N :=
    fun h => by unfold prime_index_bound_1 at h; omega
  have hq : ∀ {N}, prime_index_bound_1 g j ≤ N → 8 * (j + 1) * (8 * (g + 1) * (j + 1) + 1).factorial ^ 2 ≤ N :=
    fun h => by unfold prime_index_bound_1 at h; omega
  have h1 := periodic_count_error_bound_1 hper h_loc_2391 hdiff hg rfl (hM hN) (hq hN)
  have h2 := periodic_count_error_bound_1 hper h_loc_2391 hdiff hg rfl (hM hN') (hq hN')
  calc _ ≤ _ := abs_sub_le _ _ _
    _ ≤ 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) := by
        rw [abs_sub_comm] at h2; exact add_le_add h1 h2
    _ = 1 / ((j : ℝ) + 1) := by field_simp; ring

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
