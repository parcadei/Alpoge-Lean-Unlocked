module
public import P.ExistsMatrixWithPrescribedFactor_M17554
public import P.RootRelationSubgroupCyclic_M06348

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma matrix_factor_int_smul (k : ℤ) (X : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) :
    matrix_factor (k • X) τ = k * matrix_factor X τ := by
  unfold matrix_factor
  rw [Matrix.det_smul]
  simp only [Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow]
  rw [show (k : ℂ) * X 1 0 * τ + k * X 1 1 = k * (X 1 0 * τ + X 1 1) by ring, mul_div_mul_comm, sq,
    mul_self_div_self]

private lemma prescribed_local_factors_smul {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (hX : PrescribedLocalFactors X τ₁ τ₂) {k : ℤ}
    (hk : k ≠ 0) : PrescribedLocalFactors (k • X) τ₁ τ₂ := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_pos (by positivity) hX.1
  · simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
    linear_combination (k : ℂ) * hX.2

private lemma prescribed_local_factors_refl (τ : ℍ) : PrescribedLocalFactors 1 τ τ :=
  ⟨by simp, by simp⟩

theorem exists_cyclic_generator_of_non_cm {τ₁ τ₂ : ℍ}
    (commute_adjoin_of_commute_pow : ∀ α : ℂ, (∀ ω ∈ (period_pair_of_tau τ₁).lattice, α * ω ∈ (period_pair_of_tau τ₁).lattice) → ∃ n : ℤ, α = n)
    (h : ∃ X, PrescribedLocalFactors X τ₁ τ₂) :
    ∃ X₀, PrescribedLocalFactors X₀ τ₁ τ₂ ∧ ∀ X, PrescribedLocalFactors X τ₁ τ₂ → ∃ k : ℤ, X = k • X₀ := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨β₀, hβ₀, h_arg_8225, hgen⟩ := root_relation_subgroup_cyclic commute_adjoin_of_commute_pow
    (period_mem_root_relation hX) (matrix_factor_ne_zero hX)
  obtain ⟨X₀, h_le_5730, hμ₀⟩ := exists_matrix_with_prescribed_factor hβ₀ h_arg_8225
  refine ⟨X₀, h_le_5730, fun Y hY ↦ ?_⟩
  obtain ⟨k, hk⟩ := hgen _ (period_mem_root_relation hY)
  have matrix_comparison_of_local_data : k ≠ 0 := by
    rintro rfl
    exact matrix_factor_ne_zero hY (by simpa using hk)
  refine ⟨k, matrix_factor_injective hY (prescribed_local_factors_smul h_le_5730 matrix_comparison_of_local_data) ?_⟩
  rw [matrix_factor_int_smul, hμ₀, hk]

theorem period_endomorphism_eq_scalar {τ : ℍ}
    (commute_adjoin_of_commute_pow : ∀ α : ℂ, (∀ ω ∈ (period_pair_of_tau τ).lattice, α * ω ∈ (period_pair_of_tau τ).lattice) → ∃ n : ℤ, α = n)
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : PrescribedLocalFactors X τ τ) : ∃ c : ℤ, X = c • 1 := by
  obtain ⟨c, hc⟩ := commute_adjoin_of_commute_pow _ (period_mem_root_relation hX)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact matrix_factor_ne_zero hX (by simpa using hc)
  refine ⟨c, matrix_factor_injective hX (prescribed_local_factors_smul (prescribed_local_factors_refl τ) hc0) ?_⟩
  rw [matrix_factor_int_smul, hc]
  simp [matrix_factor]

end Corollaries_1.SubspaceDegree
