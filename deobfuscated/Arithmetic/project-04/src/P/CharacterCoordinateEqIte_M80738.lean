module

public import P.RationalUltrascale_M69931

@[expose] public section

open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.UltrafilterConeEstimates

variable {n : ℕ} (o : Fin n)

theorem sum_single_weight_mul (t : ℝ≥0) (f : Fin n → ℝ) : ∑ j, (exists_character_of_lie_compatibility o t j : ℝ) * f j = t * f o := by
  simp [exists_character_of_lie_compatibility, apply_ite NNReal.toReal]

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
  split_ifs <;> first | omega | rfl

theorem coordinate_difference_eq_indicator (i : ℕ) (j : Fin n) : (transition_weight o i j : ℝ) - exists_character_of_lie_compatibility o i j = if (j : ℕ) < o then 1 else 0 := by
  simp only [transition_weight, exists_character_of_lie_compatibility, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | omega | simp

private theorem nonarchimedean_sum_lt_1 (f : ℕ → ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < o then f j else 0) = ∑ j ∈ Finset.range o, f j := by
  rw [Fin.sum_univ_eq_sum_range fun j => if j < (o : ℕ) then f j else 0, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem weighted_difference_le_1 (i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((transition_weight o i j : ℝ) - exists_character_of_lie_compatibility o i j) * (transition_weight o i j' - exists_character_of_lie_compatibility o i j') * (min (j : ℕ) j' + 1) ≤ (o : ℕ) ^ 2 * n / 2 := by
  have inner : ∀ j : Fin n, ∑ j' : Fin n,
      ((transition_weight o i j : ℝ) - exists_character_of_lie_compatibility o i j) * (transition_weight o i j' - exists_character_of_lie_compatibility o i j') * (min (j : ℕ) j' + 1) =
      if (j : ℕ) < o then ∑ j' ∈ Finset.range o, ((min (j : ℕ) j' : ℕ) + 1 : ℝ) else 0 := fun j => by
    rw [← nonarchimedean_sum_lt_1]
    simp only [coordinate_difference_eq_indicator]
    split_ifs <;> simp
  simp only [inner]
  rw [nonarchimedean_sum_lt_1 o fun j => ∑ j' ∈ Finset.range o, ((min j j' : ℕ) + 1 : ℝ), sum_min_succ_eq_sum_squares]
  have hn : ((o : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast o.2
  rcases (o : ℕ).eq_zero_or_pos with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ (o : ℕ) := by exact_mod_cast h
    have h₂ : ((o : ℕ) : ℝ) ^ 2 * ((o : ℕ) + 1) ≤ (o : ℕ) ^ 2 * n := by gcongr
    have h₃ : 0 ≤ ((o : ℕ) : ℝ) * ((o : ℕ) + 1) * ((o : ℕ) - 1) := by
      have := sub_nonneg.2 h1
      positivity
    linarith

end Ari_102.number_field_zeta_condition.UltrafilterConeEstimates
