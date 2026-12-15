import P.ExistsPlanarDistanceRepresentation_M90715
import P.PeriodMatrixNormBound_M82744
import P.FiveLeOfMatrixBound_M80576
import P.PeriodExponentialDecay_M88327
import P.ExistsUniformTraceBound_M57288

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex

theorem matrix_dimension_error_lt (g : ℕ) : 4 ^ Fintype.card (Fin g) * (4 * Real.pi * (g + 1) * g ^ 2 / (matrix_dimension_bound_1 g : ℝ) ^ 2) <
    Real.pi / (32 * (g + 1).factorial) := by
  have k : (g + 1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.self_le_factorial (g + 1)
  have e : (matrix_dimension_bound_1 g : ℝ) ^ 2 = 4 ^ g * (256 * (g + 2) ^ 2 * (g + 1).factorial ^ 2) := by
    rw [matrix_dimension_bound_1, Nat.factorial_succ (g + 1), show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    push_cast
    ring
  have p := Real.pi_pos
  rw [e, Fintype.card_fin, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  generalize ((g + 1).factorial : ℝ) = K at k
  have symmetric_shear_conjugation : (0 : ℝ) ≤ g := by positivity
  have K0 : 0 < K := by linarith
  calc 4 * Real.pi * (g + 1) * g ^ 2 * (32 * K) ≤ 4 * Real.pi * K * (g + 2) ^ 2 * (32 * K) := by
        gcongr
        linarith
    _ < _ := by nlinarith [show 0 < Real.pi * ((g + 2) ^ 2 * K ^ 2) by positivity]

theorem reduced_period_matrix_domain (g : ℕ) : MatrixReductionDomain (matrix_dimension_bound_1 g) (4 * (g + 1).factorial)
    {Ω : Matrix (Fin g) (Fin g) ℂ | Med_100 Ω} := by
  have tr (Ω : Matrix (Fin g) (Fin g) ℂ) : Ω.trace.im = period_matrix_bound Ω := by simp [trace, period_matrix_bound]
  refine ⟨fun Ω h => h.exi_130, fun Ω h => integral_scaling_avoid_primes h, fun Ω h x => ?_, fun r =>
    ⟨_, is_compact_bounded_period_matrices g r, fun Ω h => h.1.exi_130, fun Ω h k => ⟨h, tr Ω ▸ k⟩⟩,
    fun Ω h => h.exists_theta_norm_ge_half_1 le_rfl, ⟨1 / (2 * (matrix_dimension_bound_1 g : ℝ) ^ g), _, _, _, ?_,
      matrix_dimension_error_lt g, fun Ω h => ⟨fun a => ?_, torsion_card_le_degree_pow 4 (1, 0), ⟨_, sub_zero _⟩,
        fun a ha => (h.period_exponential_decay ha).trans_eq (by rw [tr, ← neg_mul])⟩⟩,
    fun Ω h c Z int_109 k => h.period_variation_of_differentiability le_rfl int_109 k⟩
  · have := h.exists_field_extension_of_integral x
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    simp only [period_quadratic_value, sq] at this
    push_cast at this ⊢
    rw [dotProduct]
    linarith
  · unfold matrix_dimension_bound_1
    positivity
  · refine (h.period_matrix_norm_bound le_rfl a).imp fun I k => ?_
    rwa [tr, neg_mul, one_div, inv_mul_le_iff₀ (by unfold matrix_dimension_bound_1; positivity)]

theorem valuation_reduction_in_tower : ResidueFieldSpecialization :=
  ⟨matrix_dimension_bound_1, fun g => 4 * (g + 1).factorial, by unfold matrix_dimension_bound_1; fun_prop, by fun_prop, fun g =>
    ⟨by unfold matrix_dimension_bound_1; positivity, Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _, by positivity,
      _, reduced_period_matrix_domain g⟩⟩

end NumberFieldEmbeddings_1
