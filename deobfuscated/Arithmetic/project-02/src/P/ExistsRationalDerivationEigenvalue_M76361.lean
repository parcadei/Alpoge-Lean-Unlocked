module
public import P.FinitePlaceHeight_M52505
public import P.AevalSmulOfIsHomogeneous_M12999

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial PolynomialComposition_4 ValuationRestriction_14 w_arith.V.PolynomialFieldExtensions

namespace PolynomialComposition
variable {t : ℕ}

theorem exists_rational_derivation_eigenvalue (D : Derivation ℚ (rational_function_field_over_rat t) (rational_function_field_over_rat t))
    (hD : ∀ a, (filtered_piece_le_homogeneous_image ℚ t).value_1 a 0 (symmetric_index_map t) D ∈ (algebraMap ℚ (rational_function_field_over_rat t)).range)
    (l : Fin (t + t + 1)) : ∃ q : ℚ, D (symmetric_index_map t l) = algebraMap ℚ _ q * symmetric_index_map t l := by
  have com_102 : ∀ a, ∃ c : ℚ, D (period_variable t a : rational_function_field_over_rat t) = algebraMap ℚ _ c * period_variable t a := by
    intro a
    obtain ⟨c, hc⟩ := hD a
    rw [symmetric_index_map, point_derivation_restrict] at hc
    refine ⟨c, ?_⟩
    rw [hc, mul_comm _ (D _), mul_assoc, inv_mul_cancel₀ (period_variable t a).ne_zero, mul_one]
  rcases double_block_index_cases l with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨0, by simp [symmetric_index_map]⟩
  · obtain ⟨c, hc⟩ := com_102 a
    exact ⟨c, by simpa only [symmetric_index_map, retraction_block_index] using hc⟩
  · obtain ⟨c, hc⟩ := com_102 a
    refine ⟨-c, ?_⟩
    have h0 := (period_variable t a).ne_zero
    simp only [symmetric_index_map, retraction_double_index]
    rw [Derivation.leibniz_inv, hc, smul_eq_mul, map_neg]
    field_simp

theorem symmetric_index_map_ne_zero (l : Fin (t + t + 1)) : symmetric_index_map t l ≠ 0 := by
  rcases double_block_index_cases l with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    simp [symmetric_index_map, (period_variable t _).ne_zero]

end PolynomialComposition

open PolynomialComposition in
theorem symmetric_index_condition (t : ℕ) : (filtered_piece_le_homogeneous_image ℚ t).homogeneous_point_condition 0 (symmetric_index_map t) := by
  intro D hD b l
  obtain ⟨p, hp⟩ := exists_rational_derivation_eigenvalue D hD l
  obtain ⟨q, hq⟩ := exists_rational_derivation_eigenvalue D hD b
  have hb := symmetric_index_map_ne_zero (t := t) b
  have key : D (symmetric_index_map t l / symmetric_index_map t b) =
      algebraMap ℚ _ (p - q) * (symmetric_index_map t l / symmetric_index_map t b) := by
    rw [Derivation.leibniz_div, hp, hq, map_sub]
    simp only [smul_eq_mul]
    field_simp
  rw [key]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨l, rfl⟩)

end Corollaries_1.LogCotangent_1
