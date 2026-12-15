module
public import P.PolynomialAtlasIndexCondition_M01166

public section

namespace w_arith.scalar_extension_condition_1.FramePoleData

open Polynomial

theorem polynomial_ring_absolute_value_bound : local_absolute_value_condition := by
  intro h_loc_23921 h_loc_2113 p _ k _ b ρ hρ
  obtain ⟨b₀, hb⟩ : ∃ b₀, b.coeff 0 = b₀ := ⟨_, rfl⟩
  obtain ⟨ρ₀, h_le_1312⟩ : ∃ ρ₀, ρ.coeff 0 = ρ₀ := ⟨_, rfl⟩
  rw [h_le_1312] at hρ
  obtain ⟨x, hx⟩ : ∃ x : k[X], C ρ₀⁻¹ * (X - C b₀) = x := ⟨_, rfl⟩
  obtain ⟨is_unit_of_matrix_base_change, hsymm, aeval_smul_of_homogeneous_2, h_loc_19198, -⟩ := h_loc_23921 p Fact.out k[X]
  have hcomp : (compare_local_sections p (X - 1 : k[X]) 1).comp x = compare_local_sections p (x - 1) 1 := by
    have h := is_unit_of_matrix_base_change k[X] (compRingHom x) (X - 1) 1
    simp only [coe_compRingHom_apply] at h
    rwa [sub_comp, X_comp, one_comp] at h
  have eval_weighted_homogeneous_smul_1 : C ρ₀ * (x - 1) = X - C b₀ - C ρ₀ := by
    rw [← hx, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hρ, C_1, one_mul, mul_one]
  have key : compare_local_sections p (C ρ₀) (C b₀) + compare_local_sections p (X - C b₀ - C ρ₀) (C b₀ + C ρ₀) =
      compare_local_sections p (X - C b₀ - C ρ₀) (C ρ₀) + compare_local_sections p (X - C b₀) (C b₀) := by
    have h := h_loc_19198 (C ρ₀) (C b₀) (X - C b₀ - C ρ₀)
    rwa [add_comm (C ρ₀) (C b₀), sub_add_cancel] at h
  have hC : C (compare_local_sections p b₀ ρ₀) = compare_local_sections p (C ρ₀) (C b₀) := by
    rw [hsymm, ← (h_loc_23921 p Fact.out k).1 k[X] C]
  unfold witt_vector_polynomial witt_coordinate
  rw [WittVector.add_coeff_zero, (h_loc_2113 p k b ρ).1, hb, h_le_1312, hx, hcomp, mul_add, ← C_mul,
    mul_div_cancel₀ _ (pow_ne_zero p hρ), C_pow, ← aeval_smul_of_homogeneous_2, eval_weighted_homogeneous_smul_1, mul_one, C_add, C_add, hC,
    C_add, sub_add_eq_sub_sub X]
  linear_combination key

end w_arith.scalar_extension_condition_1.FramePoleData
