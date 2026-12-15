import P.FilteredModelLiftZero_M15024
import P.CoreDegreeBoundSpec_M21545
import P.SkolemParameterBound_M85133

namespace w_arith.Roth_1.Subspace_1
open w_arith.E

def skolemExplicit_1 (N M : ℕ) : ℕ :=
  let F := N.factorial
  let P := ((2 * F) ^ (F + 1)).factorial
  let R := N ^ 2 * (M + 1) ^ P * (2 * P) ^ N * (F * (N ^ N * (M + 1) ^ N) ^ N)
  let T := (N + 1) * ((F + 1) * 2 ^ 2 ^ AbcStatement_1.tower_1 4 (N + N + F + 440)) *
      (1 + P * (M + 1) + N * R + (N + 1) * ((F + 1) * (2 * F ^ 3)) * (M + 2)) + R + 1
  (N + 1) * (P * (T + 1)) + N + P

namespace ExplicitConstantsForm_1

theorem sum_range_le_mul_bound {f : ℕ → ℕ} {m c : ℕ} (h : ∀ i ≤ m, f i ≤ c) :
    ∑ i ∈ Finset.range (m + 1), f i ≤ (m + 1) * c := by
  have := Finset.sum_le_card_nsmul (Finset.range (m + 1)) f c fun i hi =>
    h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  simpa using this

theorem nat_pow_le_pow_of_le {a b m n : ℕ} (hab : a ≤ b) (hmn : m ≤ n) (hb : 0 < b) :
    a ^ m ≤ b ^ n :=
  (Nat.pow_le_pow_left hab m).trans (Nat.pow_le_pow_right hb hmn)

theorem self_pow_pos (N : ℕ) : 0 < N ^ N := by
  rcases N.eq_zero_or_pos with rfl | h
  · simp
  · exact pow_pos h N

theorem self_pow_mono {N' N : ℕ} (h : N' ≤ N) : N' ^ N' ≤ N ^ N := by
  rcases N'.eq_zero_or_pos with rfl | h'
  · rw [pow_zero]
    exact Nat.succ_le_of_lt (self_pow_pos N)
  · exact nat_pow_le_pow_of_le h h (h'.trans_le h)

theorem finite_combinatorial_bound_mono {n e d n' e' d' : ℕ} (hn : n ≤ n') (he : e ≤ e') (hd : d ≤ d') :
    exponent_count n e d ≤ exponent_count n' e' d' := by
  unfold exponent_count
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (finite_set_log_bound.tower_monotone 4 (by omega)))

theorem skolem_period_mono {N' N : ℕ} (h : N' ≤ N) : skolemPeriod_1 N' ≤ skolemPeriod_1 N := by
  unfold skolemPeriod_1 torsionBound_1
  exact Nat.factorial_le (nat_pow_le_pow_of_le (Nat.mul_le_mul_left 2 (Nat.factorial_le h))
    (Nat.add_le_add_right (Nat.factorial_le h) 1) (Nat.mul_pos two_pos (Nat.factorial_pos N)))

theorem integral_aux_bound_mono {N' N : ℕ} (M : ℕ) (h : N' ≤ N) :
    recurrence_length_bound N' M ≤ recurrence_length_bound N M := by
  unfold recurrence_length_bound
  exact Nat.mul_le_mul (Nat.factorial_le h) (nat_pow_le_pow_of_le
    (Nat.mul_le_mul (self_pow_mono h) (Nat.pow_le_pow_right (Nat.succ_pos M) h)) h
    (Nat.mul_pos (self_pow_pos N) (pow_pos (Nat.succ_pos M) N)))

theorem integral_bound_mono_2 {N' N : ℕ} (M : ℕ) (h : N' ≤ N) :
    recurrence_height_bound N' M ≤ recurrence_height_bound N M := by
  unfold recurrence_height_bound auxiliary_dimension
  have hL := skolem_period_mono h
  have h_lt_325 : 0 < 2 * skolemPeriod_1 N := Nat.mul_pos two_pos (Nat.factorial_pos _)
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h 2)
    (Nat.pow_le_pow_right (Nat.succ_pos M) hL))
    (nat_pow_le_pow_of_le (Nat.mul_le_mul_left 2 hL) h h_lt_325)) (integral_aux_bound_mono M h)

theorem factorial_combinatorial_estimate {N' N : ℕ} (h : N' ≤ N) :
    skolem_factorial_range_sum exponent_count N' ≤ (N + 1) * ((N.factorial + 1) * exponent_count N N N.factorial) := by
  unfold skolem_factorial_range_sum
  have hF := Nat.factorial_le h
  calc ∑ n ∈ Finset.range (N' + 1), ∑ d ∈ Finset.range (N'.factorial + 1), exponent_count n N' d
      ≤ (N' + 1) * ((N'.factorial + 1) * exponent_count N N N.factorial) :=
        sum_range_le_mul_bound fun n hn => sum_range_le_mul_bound fun d hd =>
          finite_combinatorial_bound_mono (hn.trans h) h (hd.trans hF)
    _ ≤ (N + 1) * ((N.factorial + 1) * exponent_count N N N.factorial) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))

theorem factorial_cubic_estimate {N' N : ℕ} (h : N' ≤ N) :
    auxiliary_size_bound_3 core_degree_bound N' ≤ (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) := by
  unfold auxiliary_size_bound_3
  have hF := Nat.factorial_le h
  calc ∑ n ∈ Finset.range (N' + 1), ∑ d ∈ Finset.range (N'.factorial + 1), core_degree_bound n d
      ≤ (N' + 1) * ((N'.factorial + 1) * (2 * N.factorial ^ 3)) :=
        sum_range_le_mul_bound fun n _ => sum_range_le_mul_bound fun d hd =>
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (hd.trans hF) 3)
    _ ≤ (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))

theorem integral_factorial_estimate {N' N : ℕ} (M : ℕ) (h : N' ≤ N) :
    skolem_bound_2 exponent_count core_degree_bound N' M ≤
      (N + 1) * ((N.factorial + 1) * exponent_count N N N.factorial) *
        (1 + skolemPeriod_1 N * (M + 1) + N * recurrence_height_bound N M +
          (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) * (M + 2)) +
        recurrence_height_bound N M + 1 := by
  unfold skolem_bound_2
  have h1 := factorial_combinatorial_estimate h
  have h2 := factorial_cubic_estimate h
  have h3 := skolem_period_mono h
  have h4 := integral_bound_mono_2 M h
  gcongr

theorem skolem_core_le_explicit (N M : ℕ) :
    combined_degree_bound_of_two_parameters exponent_count core_degree_bound N M ≤ skolemExplicit_1 N M := by
  have hs : combined_parameter_bound_1 exponent_count core_degree_bound N M ≤
      (N + 1) * (skolemPeriod_1 N * ((N + 1) * ((N.factorial + 1) * exponent_count N N N.factorial) *
        (1 + skolemPeriod_1 N * (M + 1) + N * recurrence_height_bound N M +
          (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) * (M + 2)) +
        recurrence_height_bound N M + 1 + 1)) + N := by
    unfold combined_parameter_bound_1
    exact Nat.add_le_add_right (sum_range_le_mul_bound fun N' hN' =>
      Nat.mul_le_mul (skolem_period_mono hN') (Nat.add_le_add_right (integral_factorial_estimate M hN') 1)) N
  unfold combined_degree_bound_of_two_parameters
  exact Nat.add_le_add_right hs _

end ExplicitConstantsForm_1

theorem skolem_bound_explicit : SkolemBound_1 skolemExplicit_1 := fun N M c u0 hc hu hz => by
  obtain ⟨k, hk, h⟩ := skolem_period_condition_holds exponent_count core_degree_bound abc_bound_exponent_count core_degree_bound_spec_1
    N M c u0 hc hu hz
  exact ⟨k, hk.trans (ExplicitConstantsForm_1.skolem_core_le_explicit N M), h⟩

end w_arith.Roth_1.Subspace_1
