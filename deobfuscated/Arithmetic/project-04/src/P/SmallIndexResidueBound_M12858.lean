module
public import P.WeierstrassLevelStructure_M66912

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem small_index_residue_bound {p : ℕ} [Fact p.Prime] {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hψ : ψ.det ≠ 0) (hlo_156 : ψ 1 0 = 0) {n₁ n₂ k : ℕ}
    (h_loc_8965 : ψ 0 0 * n₁ = ψ 1 1 * n₂) (hk : 0 < k) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (analytic_bound_of_normalizer_reduction : k * n₂ < p) (dif_105 : (k ^ 2 * n₁ * n₂) ^ 2 ≤ p ^ 3) :
    is_matrix_lift ψ !![((k * n₂ : ℕ) : ℤ), ((((k * n₂ : ℕ) : ZMod p) / ψ 0 0 * ψ 0 1).val : ℤ);
      0, ((k * n₁ : ℕ) : ℤ)] := by
  have h_loc_19828 : ψ 0 0 ≠ 0 := by
    intro h
    apply hψ
    simp [Matrix.det_fin_two, h, hlo_156]
  have hkn0 : ((k * n₂ : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact absurd (Nat.le_of_dvd (by positivity) hdvd) (not_le.2 analytic_bound_of_normalizer_reduction)
  refine ⟨?_, ?_, Or.inr ⟨⟨((k * n₂ : ℕ) : ZMod p) / ψ 0 0, ?_⟩, ?_⟩⟩
  · intro h
    have := congrFun (congrFun h 0) 0
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.zero_apply, Int.cast_natCast] at this
    exact hkn0 this
  · rw [Matrix.det_fin_two_of]
    simp only [mul_zero, sub_zero]
    push_cast
    positivity
  · ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.smul_apply, div_mul_cancel₀ _ h_loc_19828]
    · simp [Matrix.smul_apply]
    · simp [Matrix.smul_apply, hlo_156]
    · simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      simp
      field_simp
      linear_combination (k : ZMod p) * h_loc_8965
  · rw [Matrix.det_fin_two_of]
    simp only [mul_zero, sub_zero]
    have : ((k * n₂ : ℕ) : ℤ) * ((k * n₁ : ℕ) : ℤ) = ((k ^ 2 * n₁ * n₂ : ℕ) : ℤ) := by
      push_cast; ring
    rw [this]
    exact_mod_cast dif_105

end Corollaries_1
