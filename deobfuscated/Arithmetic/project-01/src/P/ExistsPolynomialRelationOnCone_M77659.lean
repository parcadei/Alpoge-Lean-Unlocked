import P.SymplecticTransformFormula_M78616
import P.TaylorSubstitutionOfScaledCoordinates_M64288
import P.SymplecticPeriodTransform_M03288

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem SiegelGeneratorStep.exi_130 (s : SiegelGeneratorStep Ω W) (h : Adj_101 Ω) : Adj_101 W := by
  cases s with
  | translate S hS => exact orbit_approximation_add_symmetric_integral h hS
  | rotate U hU => exact orbit_approximation_unimodular_congruence h hU
  | invert i => exact siegel_period_transform h i

theorem exists_norm_eq_of_translate (h : Adj_101 Ω) (S : Matrix ν ν ℤ) (hS : S.IsSymm) (c : V ν) :
    ∃ a, ‖EvenAutomorphicFunctionConditions (Ω + S.map (↑)) c‖ = ‖EvenAutomorphicFunctionConditions Ω a‖ := by
  obtain ⟨T, hT⟩ := symplectic_period_relation_translation hS
  obtain ⟨a, ha⟩ := (hT Ω h).exists_projective_relation c
  exact ⟨a, by simp [ha]⟩

theorem exists_norm_eq_of_congruence (h : Adj_101 Ω) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) (c : V ν) :
    ∃ a, ‖EvenAutomorphicFunctionConditions ((U.map (↑))ᵀ * Ω * U.map (↑)) c‖ = ‖EvenAutomorphicFunctionConditions Ω a‖ := by
  obtain ⟨T, hT⟩ := symplectic_period_relation_congruence hU
  obtain ⟨a, ha⟩ := (hT Ω h).exists_projective_relation c
  exact ⟨a, by simp [ha]⟩

theorem norm_sq_partial_inversion (h : Adj_101 Ω) (i : ν) (c : V ν) :
    ∃ a, ‖EvenAutomorphicFunctionConditions (period_matrix_first_pivot_transform i Ω) c‖ ^ 2 = ‖Ω i i‖ * ‖EvenAutomorphicFunctionConditions Ω a‖ ^ 2 := by
  obtain ⟨a, ha⟩ := (symplectic_period_transform_1 h i).exists_projective_relation c
  have h0 : Ω i i ≠ 0 := fun e => by simpa [e] using diagonal_imaginary_part_positive h i
  have h1 : ‖(-I * Ω i i) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖Ω i i‖ := by
    rw [← norm_pow, one_div, cpow_ofNat_inv_pow]
    simp
  refine ⟨a, ?_⟩
  rw [ha, mul_pow, norm_div, div_pow, h1, norm_one, one_pow, ← mul_assoc, mul_one_div_cancel (norm_ne_zero_iff.2 h0),
    one_mul]

end NumberFieldEmbeddings_1
