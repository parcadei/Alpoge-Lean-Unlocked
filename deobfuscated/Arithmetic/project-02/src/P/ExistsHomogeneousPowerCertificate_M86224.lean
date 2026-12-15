import P.LaurentSeriesConditionPow_M98008

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance.NatCastField

open LaurentSeriesSupport

variable {k : Type} [Field k]

theorem exists_homogeneous_power_certificate {g : ℕ} (hn : ∀ n : ℕ, 0 < n → n ≤ 4 * g + 1 → (n : k) ≠ 0) (Y : ℕ → k⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), laurent_series_condition j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g), Y (j + 1) ^ j = Y j ^ (j + 1)) :
    ∃ T : k⸨X⸩, laurent_series_condition 1 T ∧ ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), T ^ j = Y j := by
  have h0 : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
  have h1 : 2 * g + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
  have h_mem_1528 := hY _ h0
  have h_le_6454 := hY _ h1
  have h_ne_zero_954 : Y (2 * g) ≠ 0 := (laurent_condition_iff.mp h_mem_1528).1
  set T := Y (2 * g + 1) * (Y (2 * g))⁻¹ with h_arg_14208
  have hT : T * Y (2 * g) = Y (2 * g + 1) := by rw [h_arg_14208, mul_assoc, inv_mul_cancel₀ h_ne_zero_954, mul_one]
  have hTm : laurent_series_condition 1 T := by
    have := laurent_condition_of_mul (a := 2 * g + 1) (b := 2 * g) (by omega) (hT ▸ h_le_6454) h_mem_1528
    simpa using this
  have adj_101 : T ≠ 0 := (laurent_condition_iff.mp hTm).1
  have polynomial_relation_iff : T ^ (2 * g) = Y (2 * g) := by
    have e := hrel _ ⟨le_rfl, by omega⟩
    have : T ^ (2 * g) * Y (2 * g) ^ (2 * g) = Y (2 * g) * Y (2 * g) ^ (2 * g) := by
      rw [← mul_pow, hT, e, pow_succ, mul_comm]
    exact mul_right_cancel₀ (pow_ne_zero _ h_ne_zero_954) this
  have combined_bound_eq : T ^ (2 * g + 1) = Y (2 * g + 1) := by rw [pow_succ, polynomial_relation_iff, mul_comm, hT]
  have step : ∀ j, 2 * g + 1 ≤ j → j ≤ 4 * g + 1 → T ^ j = Y j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; exact combined_bound_eq
    | succ j hj ih =>
      intro hj'
      have ih := ih (by omega)
      have h_monic_17 := hY (j + 1) ⟨by omega, hj'⟩
      have h_loc_547 : laurent_series_condition (j + 1) (T ^ (j + 1)) := by simpa using laurent_series_condition_pow hTm (j + 1)
      have h_ne_zero_1082 : T ^ (j + 1) ≠ 0 := pow_ne_zero _ adj_101
      set e := Y (j + 1) * (T ^ (j + 1))⁻¹ with h_arg_11472
      have he : e * T ^ (j + 1) = Y (j + 1) := by rw [h_arg_11472, mul_assoc, inv_mul_cancel₀ h_ne_zero_1082, mul_one]
      have hem : laurent_series_condition 0 e := by
        have := laurent_condition_of_mul (a := j + 1) (b := j + 1) le_rfl (he ▸ h_monic_17) h_loc_547
        simpa using this
      have ten_101 : e ^ j = 1 := by
        have h := hrel j ⟨by omega, by omega⟩
        rw [← he, ← ih, mul_pow, ← pow_mul, ← pow_mul, mul_comm (j + 1) j] at h
        exact (mul_eq_right₀ (pow_ne_zero _ adj_101)).mp h
      rw [← he, root_eq_one_of_positive_order hem (hn j (by omega) (by omega)) ten_101, one_mul]
  refine ⟨T, hTm, fun j hj => ?_⟩
  rcases Nat.eq_or_lt_of_le hj.1 with h | h
  · rw [← h]; exact polynomial_relation_iff
  · exact step j h hj.2

theorem subalgebra_fiber_estimate {g : ℕ} (A : Subalgebra k k⸨X⸩) (hn : ∀ n : ℕ, 0 < n → n ≤ 4 * g + 1 → (n : k) ≠ 0)
    (Y : ℕ → k⸨X⸩) (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ A ∧ laurent_series_condition j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g), Y (j + 1) ^ j = Y j ^ (j + 1)) :
    ∃ T : k⸨X⸩, laurent_series_condition 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ A := by
  obtain ⟨T, hT, hTY⟩ := exists_homogeneous_power_certificate hn Y (fun j hj => (hY j hj).2) hrel
  refine ⟨T, hT, fun j hj => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj' : j ≤ 4 * g + 1
    · rw [hTY j ⟨hj, hj'⟩]; exact (hY j ⟨hj, hj'⟩).1
    · have e : j = (2 * g + 1) + (j - (2 * g + 1)) := by omega
      rw [e, pow_add]
      exact A.mul_mem (by rw [hTY _ ⟨by omega, by omega⟩]; exact (hY _ ⟨by omega, by omega⟩).1)
        (ih _ (by omega) (by omega))

end w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance.NatCastField
