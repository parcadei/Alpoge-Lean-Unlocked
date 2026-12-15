module
public import P.ComputableMajorantOfGrowth_M43031
public import P.ComputablePrimeLogBound_M83965
public import P.ComputableAuxiliaryBounds_M29790
public import P.RealLogBoundOfGrowth_M97612
public import P.EventualBoundOfFiniteEstimate_M55810
public import P.FiniteCountSpecOfParameterBounds_M59710
public import P.ConsecutivePairFirstEntryBound_M20965
public import P.PeriodQuadraticExpansion_M04016

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

theorem derived_bound_of_growth {K : ℕ → ℕ} (hK : growth_bound_condition K) :
    consecutive_pair_first_entry_bound (uniform_threshold K) := by
  have h' := hK 9
  have he : (1 : ℝ) / (((9 : ℕ) : ℝ) + 1) = 1 / 10 := by norm_num
  rw [he] at h'
  exact auxiliary_integer_condition (K 9) (Corollaries_1.integer_inequality_of_natural_1 (by norm_num) h')

theorem auxiliary_bounds_of_core_condition {K : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hK : growth_bound_condition K) (hT : uniform_table_bound T) :
    topological_bound_condition (iterated_bound T) ∧ prime_counting_bound (iterated_index_bound_1 T) ∧
      computable_growth_condition (iterated_computable_bound K) ∧ computation_bound_condition (computation_bound_1 K) ∧
      consecutive_pair_first_entry_bound (uniform_threshold K) ∧
      log_threshold_condition (logarithmic_size_bound (K 0)) ∧
      uniform_log_threshold (scaled_logarithmic_bound (K 0)) ∧ polynomial_prime_threshold (height_iteration_bound_1 T) ∧
      log_growth_condition_2 (iterated_size_bound_1 K) ∧ log_le_scaled_fibonacci_prime_count 10 (pow_two_prime_log_cutoff_bound (K 63)) :=
  ⟨eventual_bound_of_finite_estimate (finite_selection_of_threshold hT), finite_sieve_of_threshold hT,
    computable_majorant_of_growth hK, computable_threshold_of_growth hK, derived_bound_of_growth hK, 
    real_log_bound_of_growth hK, finite_log_bound_of_growth hK, prime_sieve_of_threshold hT, finite_majorant_of_growth hK,
    (computable_prime_log_bound hK).1⟩

theorem computable_auxiliary_log_bounds {K : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hK : Computable K) (hT : Computable₂ T) :
    Computable₂ (prime_iteration_bound (iterated_bound T)) ∧ Computable₂ (iterated_index_bound_1 T) ∧
      Computable (iterated_computable_bound K) ∧ Computable (logarithmic_size_bound (K 0)) ∧
      Computable₂ (scaled_logarithmic_bound (K 0)) ∧
      Computable (fun x : ℕ × ℕ × ℕ => height_iteration_bound_1 T x.1 x.2.1 x.2.2) ∧
      Computable (iterated_size_bound_1 K) ∧ Computable pow_two_prime_log_cutoff_bound :=
  have hR := computable_auxiliary_bounds_3 hT
  have hP := joint_computability_of_bounds hK
  ⟨computable_finite_transform hR.2.1, hR.2.2.1, computable_majorant hK, hP.1, hP.2.1, hR.2.2.2, hP.2.2,
    prime_log_estimate_2⟩

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
