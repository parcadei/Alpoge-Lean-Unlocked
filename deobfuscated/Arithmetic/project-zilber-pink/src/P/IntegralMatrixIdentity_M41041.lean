module
public import P.PeriodFrameCoordinates_M57805

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

private lemma int_cast_mul_vec_complex {g : ℕ} (A : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    (fun j => (((A *ᵥ n) j : ℤ) : ℂ)) =
      A.map (Int.cast : ℤ → ℂ) *ᵥ fun j => (n j : ℂ) := by
  funext j
  simp [mulVec, dotProduct]

private lemma complex_cast_mul_vec_1 {g : ℕ} (A : Matrix (Fin g) (Fin g) ℝ) (x : Fin g → ℝ) :
    (fun j => (((A *ᵥ x) j : ℝ) : ℂ)) =
      A.map (Complex.ofReal : ℝ → ℂ) *ᵥ fun j => (x j : ℂ) := by
  funext j
  simp [mulVec, dotProduct]

private def unimodular_lattice_equiv {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    (Fin g → ℤ) ≃ (Fin g → ℤ) where
  toFun n := Uᵀ *ᵥ n
  invFun m := (U⁻¹)ᵀ *ᵥ m
  left_inv n := by
    show (U⁻¹)ᵀ *ᵥ (Uᵀ *ᵥ n) = n
    rw [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv U hU, transpose_one, one_mulVec]
  right_inv m := by
    show Uᵀ *ᵥ ((U⁻¹)ᵀ *ᵥ m) = m
    rw [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul U hU, transpose_one, one_mulVec]

theorem integral_matrix_identity : theta_characteristic_change_of_basis := by
  intro g τ _ U hU α β
  set h_loc_23708 := U.map (Int.cast : ℤ → ℝ) with h_loc_10601
  set ValuedSubmodule_1 := U.map (Int.cast : ℤ → ℂ) with h_ne_zero_1173
  have h_mem_2328 : h_loc_23708.map (Complex.ofReal : ℝ → ℂ) = ValuedSubmodule_1 := by
    simp [h_loc_10601, h_ne_zero_1173, Matrix.map_map, Function.comp_def]
  have dif_105 : IsUnit h_loc_23708.det := by
    have h := hU.map (Int.castRingHom ℝ)
    rw [RingHom.map_det] at h
    exact h
  have hβ : h_loc_23708 *ᵥ (h_loc_23708⁻¹ *ᵥ β) = β := by
    rw [mulVec_mulVec, mul_nonsing_inv h_loc_23708 dif_105, one_mulVec]
  unfold theta_characteristic_value
  conv_rhs => rw [← (unimodular_lattice_equiv U hU).tsum_eq]
  congr 1
  funext n
  set u : Fin g → ℂ := fun j => (n j : ℂ) + α j
  have hshift : (fun j => ((((unimodular_lattice_equiv U hU) n) j : ℤ) : ℂ) +
      (((h_loc_23708ᵀ *ᵥ α) j : ℝ) : ℂ)) = ValuedSubmodule_1ᵀ *ᵥ u := by
    have h1 := int_cast_mul_vec_complex Uᵀ n
    have h2 := complex_cast_mul_vec_1 h_loc_23708ᵀ α
    rw [transpose_map] at h1 h2
    rw [← h_ne_zero_1173] at h1
    rw [h_mem_2328] at h2
    change (fun j => (((Uᵀ *ᵥ n) j : ℤ) : ℂ) + (((h_loc_23708ᵀ *ᵥ α) j : ℝ) : ℂ)) = _
    funext j
    rw [congrFun h1 j, congrFun h2 j, ← Pi.add_apply, ← mulVec_add]
    rfl
  have coefficient_linear_map_3 : ValuedSubmodule_1 *ᵥ (fun j => (((h_loc_23708⁻¹ *ᵥ β) j : ℝ) : ℂ)) = fun j => (β j : ℂ) := by
    have h3 := complex_cast_mul_vec_1 h_loc_23708 (h_loc_23708⁻¹ *ᵥ β)
    rw [h_mem_2328, hβ] at h3
    exact h3.symm
  have hq : u ⬝ᵥ (ValuedSubmodule_1 * τ * ValuedSubmodule_1ᵀ) *ᵥ u = (ValuedSubmodule_1ᵀ *ᵥ u) ⬝ᵥ τ *ᵥ (ValuedSubmodule_1ᵀ *ᵥ u) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hl : (ValuedSubmodule_1ᵀ *ᵥ u) ⬝ᵥ (fun j => (((h_loc_23708⁻¹ *ᵥ β) j : ℝ) : ℂ)) =
      u ⬝ᵥ fun j => (β j : ℂ) := by
    rw [mulVec_transpose, ← dotProduct_mulVec, coefficient_linear_map_3]
  rw [hshift, hq, hl]

end w_arith.AbelianHeights_1
