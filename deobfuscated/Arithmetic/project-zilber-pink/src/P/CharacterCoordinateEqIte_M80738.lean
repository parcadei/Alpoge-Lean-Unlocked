module

public import P.RationalUltrascale_M69931

@[expose] public section

open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.UltrafilterConeEstimates

variable {n : ℕ} (o : Fin n)

theorem sum_single_weight_mul (t : ℝ≥0) (f : Fin n → ℝ) : ∑ j, (exists_character_of_lie_compatibility o t j : ℝ) * f j = t * f o := by
  rw [Finset.sum_eq_single o (fun j _ hj => by simp [exists_character_of_lie_compatibility, hj]) (by simp)]
  simp [exists_character_of_lie_compatibility]

theorem character_coordinate_eq_ite (t : ℝ≥0) (l : ℕ) : norm_kronecker_eq_mul (exists_character_of_lie_compatibility o t) l = if l ≤ (o : ℕ) then t else 0 := by
  rw [norm_kronecker_eq_mul, Finset.sum_eq_single o (fun j _ hj => by simp [exists_character_of_lie_compatibility, hj]) (by simp)]
  simp [exists_character_of_lie_compatibility]

theorem transition_weight_succ (i : ℕ) : transition_weight o (i + 1) = transition_weight o i + exists_character_of_lie_compatibility o 1 := by
  funext j
  simp only [transition_weight, exists_character_of_lie_compatibility, Pi.add_apply]
  split_ifs <;> simp

theorem transition_weight_vanishes (i : ℕ) {l : ℕ} (h : (o : ℕ) < l) : norm_kronecker_eq_mul (transition_weight o i) l = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [transition_weight, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | rfl | omega

theorem coordinate_difference_eq_indicator (i : ℕ) (j : Fin n) :
    (transition_weight o i j : ℝ) - exists_character_of_lie_compatibility o i j = if (j : ℕ) < o then 1 else 0 := by
  by_cases hj : j = o
  · subst hj; simp [transition_weight, exists_character_of_lie_compatibility]
  · simp only [transition_weight, exists_character_of_lie_compatibility, hj, ite_false, Fin.lt_def]
    split_ifs <;> simp

private theorem nonarchimedean_sum_lt_1 (f : ℕ → ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < o then f j else 0) = ∑ j ∈ Finset.range o, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < (o : ℕ) then f j else 0) n, ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  have := o.isLt
  omega

theorem weighted_difference_le_1 (i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((transition_weight o i j : ℝ) - exists_character_of_lie_compatibility o i j) * (transition_weight o i j' - exists_character_of_lie_compatibility o i j') * (min (j : ℕ) j' + 1)
      ≤ (o : ℕ) ^ 2 * n / 2 := by
  have hT : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j : ℝ) + 1) = m * (m + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have h : ((o : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast o.isLt
  calc _ ≤ ∑ j : Fin n, ∑ j' : Fin n,
        (if (j : ℕ) < o then 1 else 0) * (if (j' : ℕ) < o then (j' : ℝ) + 1 else 0) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
        rw [coordinate_difference_eq_indicator, coordinate_difference_eq_indicator]
        split_ifs <;> norm_num
    _ ≤ (o : ℕ) ^ 2 * n / 2 := by
        rw [← Finset.sum_mul_sum, nonarchimedean_sum_lt_1 o fun _ => 1, nonarchimedean_sum_lt_1 o fun j => (j : ℝ) + 1, hT]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        nlinarith [mul_nonneg (sq_nonneg ((o : ℕ) : ℝ)) (sub_nonneg.2 h)]

end Ari_102.number_field_zeta_condition.UltrafilterConeEstimates
