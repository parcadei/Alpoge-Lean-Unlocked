import P.DerivedBoundOfGrowth_M34751
import P.PrimrecNatPow_M02821
import P.TowerGrowthEstimate_M21872
import P.HeightErrorBound_M47004

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

def recursive_majorant (n : ℕ) : ℕ := AbcStatement_1.tower_1 3 (36 * n + 180)

def computation_bound (q t : ℕ) : ℕ := AbcStatement_1.tower_1 3 (4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)))

theorem recursive_natural_bound_spec : growth_bound_condition recursive_majorant := fun n => w_arith.abc_log_estimate_1 n

theorem computable_bound_spec : uniform_table_bound computation_bound := fun _ t hq =>
  w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart.tower_growth_estimate hq 1 t

private theorem primrec_pow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computable_recursive_natural_bound : Computable recursive_majorant :=
  (computability_statement.comp (Computable.const 3)
    (Primrec.to_comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 36) Primrec.id)
      (Primrec.const 180)))).of_eq fun _ => rfl

theorem computable_binary_bound : Computable₂ computation_bound := by
  have hp : Primrec₂ fun q t : ℕ => 4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)) :=
    Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 50)
        (primrec_pow.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 6)) (Primrec.const 2)))
        (Primrec.nat_add.comp Primrec.snd (Primrec.const 2))))
  exact (computability_statement.comp (Computable.const 3) hp.to_comp).of_eq fun _ => rfl

theorem natural_bound_properties :
    topological_bound_condition (iterated_bound computation_bound) ∧ prime_counting_bound (iterated_index_bound_1 computation_bound) ∧
      computable_growth_condition (iterated_computable_bound recursive_majorant) ∧ computation_bound_condition (computation_bound_1 recursive_majorant) ∧
      consecutive_pair_first_entry_bound (uniform_threshold recursive_majorant) ∧
      log_threshold_condition (logarithmic_size_bound (recursive_majorant 0)) ∧
      uniform_log_threshold (scaled_logarithmic_bound (recursive_majorant 0)) ∧ polynomial_prime_threshold (height_iteration_bound_1 computation_bound) ∧
      log_growth_condition_2 (iterated_size_bound_1 recursive_majorant) ∧
      log_le_scaled_fibonacci_prime_count 10 (pow_two_prime_log_cutoff_bound (recursive_majorant 63)) :=
  auxiliary_bounds_of_core_condition recursive_natural_bound_spec computable_bound_spec

theorem computable_natural_bounds :
    Computable₂ (prime_iteration_bound (iterated_bound computation_bound)) ∧ Computable₂ (iterated_index_bound_1 computation_bound) ∧
      Computable (iterated_computable_bound recursive_majorant) ∧ Computable (logarithmic_size_bound (recursive_majorant 0)) ∧
      Computable₂ (scaled_logarithmic_bound (recursive_majorant 0)) ∧
      Computable (fun x : ℕ × ℕ × ℕ => height_iteration_bound_1 computation_bound x.1 x.2.1 x.2.2) ∧
      Computable (iterated_size_bound_1 recursive_majorant) ∧ Computable pow_two_prime_log_cutoff_bound :=
  computable_auxiliary_log_bounds computable_recursive_natural_bound computable_binary_bound

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
