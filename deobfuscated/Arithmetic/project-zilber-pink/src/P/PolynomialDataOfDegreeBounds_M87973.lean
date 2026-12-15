import P.ExistsValuationAdaptedCoordinates_M85424
import P.IntegerRingOfBounds_M38145

set_option autoImplicit false

namespace FiniteMatrixOperators
open NumberFieldEmbeddings_1 NumberField Module

def polynomial_data_type : Prop :=
  ∀ g, ∃ M₀ B : ℕ, M₀ ≠ 0 ∧ 8 ∣ M₀ ∧ ∀ M, M ≠ 0 → M₀ ∣ M → ∃ A : ℕ, period_log_height_discriminant_bound g M fun d => A * d ^ B

theorem polynomial_data_of_degree_bounds {G : ℕ → ℕ} (h : NumberFieldPolynomials_2.degree_coefficient_bounds G fun n d => G n * d ^ (G n + 1)) : polynomial_data_type := fun g => by
  obtain ⟨N, c, -, -, hN⟩ := exists_computable_polynomial_bounds
  obtain ⟨is_compatible_lie_extension, MatrixSpan, hI, hH⟩ := hN g
  obtain ⟨m, s, k⟩ : ∃ m s : ℕ, ∀ M, M ≠ 0 → N g * m.factorial ∣ M → period_log_height_discriminant_bound g M fun d =>
      s * (c g M + 1) * d + ∑ n ∈ Finset.range s, G n * d ^ (G n + 1) :=
    ⟨_, _, fun M M0 hM => field_bound_of_factorial_dvd h mv_polynomial_property_holds polynomial_specialization_condition_holds_9 arithmetic_height_condition_holds
      (arithmetic_system_of_density mv_polynomial_property_holds polynomial_specialization_condition_holds_9 arithmetic_height_condition_holds) (even_iff_two_dvd.2 (dvd_trans (by norm_num) MatrixSpan)) hI M0
      hM (hH M M0 ((dvd_mul_right _ _).trans hM))⟩
  refine ⟨_, ∑ n ∈ Finset.range s, G n + 1, mul_ne_zero is_compatible_lie_extension m.factorial_ne_zero, MatrixSpan.mul_right _, fun M M0 hM =>
    ⟨s * (c g M + 1) + ∑ n ∈ Finset.range s, G n, fun L _ _ z => (k M M0 hM L z).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ?_) (add_nonneg zero_le_one
        (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero L)))))⟩⟩
  beta_reduce
  rw [add_mul, Finset.sum_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) _))
    (Finset.sum_le_sum fun n hn => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right finrank_pos
      (Nat.succ_le_succ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn))))

theorem exists_polynomial_data : polynomial_data_type := polynomial_data_of_degree_bounds polynomial_bound_of_size

end FiniteMatrixOperators
