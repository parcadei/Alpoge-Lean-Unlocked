module
public import P.ExistsAnnihilatorModPrincipal_M62182

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable def upper_half_plane_shift_div (h i : ℕ) (τ : ℍ) : ℍ := ofComplex (((τ : ℂ) + i) / h)

theorem coe_shift_div {h : ℕ} (hh : 0 < h) (i : ℕ) (τ : ℍ) :
    (upper_half_plane_shift_div h i τ : ℂ) = ((τ : ℂ) + i) / h := by
  have has_fderiv_at_im_of_has_deriv_at : 0 < (((τ : ℂ) + i) / h).im := by
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh
    simp only [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero, coe_im]
    exact div_pos τ.im_pos hh'
  simp [upper_half_plane_shift_div, ofComplex_apply_of_im_pos has_fderiv_at_im_of_has_deriv_at]

theorem fractional_transform_intertwines_action {h i j : ℕ} (hh : 0 < h) {γ δ : SL(2, ℤ)}
    (hm : !![1, (i : ℤ); 0, (h : ℤ)] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
      (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, (j : ℤ); 0, (h : ℤ)]) (τ : ℍ) :
    upper_half_plane_shift_div h i (γ • τ) = δ • upper_half_plane_shift_div h j τ := by
  have symplectic_entry_eq_dot_product := congrFun (congrFun hm 0) 0
  have h_loc_17818 := congrFun (congrFun hm 0) 1
  have frame_sub_ne_zero := congrFun (congrFun hm 1) 0
  have h_loc_8636 := congrFun (congrFun hm 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at symplectic_entry_eq_dot_product h_loc_17818 frame_sub_ne_zero h_loc_8636
  have hD : ((γ 1 0 : ℂ) * τ + γ 1 1) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
    simpa [UpperHalfPlane.denom] using this
  apply UpperHalfPlane.ext
  rw [coe_shift_div hh, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, coe_shift_div hh]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  have h_loc_20866 : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have h_loc_24256 : δ 1 1 = γ 1 1 - j * γ 1 0 := by
    apply mul_left_cancel₀ h_loc_20866
    linear_combination -h_loc_8636 + (j : ℤ) * frame_sub_ne_zero
  have h_le_1706 : ((δ 0 0 : ℤ) : ℂ) = γ 0 0 + i * γ 1 0 := by exact_mod_cast symplectic_entry_eq_dot_product.symm
  have rational_representation_exists : ((δ 1 0 : ℤ) : ℂ) = h * γ 1 0 := by exact_mod_cast frame_sub_ne_zero.symm
  have polynomial_degree_hypothesis_holds : ((δ 1 1 : ℤ) : ℂ) = γ 1 1 - j * γ 1 0 := by exact_mod_cast h_loc_24256
  have h_loc_24894 : (h : ℂ) * (δ 0 1 : ℤ) = γ 0 1 + i * γ 1 1 - (γ 0 0 + i * γ 1 0) * j := by
    rw [← symplectic_entry_eq_dot_product] at h_loc_17818
    exact_mod_cast (by linear_combination -h_loc_17818 : (h : ℤ) * δ 0 1 = γ 0 1 + i * γ 1 1 - (γ 0 0 + i * γ 1 0) * j)
  have hE : ((δ 1 0 : ℤ) : ℂ) * (((τ : ℂ) + j) / h) + (δ 1 1 : ℤ) = (γ 1 0 : ℂ) * τ + γ 1 1 := by
    rw [rational_representation_exists, polynomial_degree_hypothesis_holds]
    field_simp
    ring
  rw [hE, h_le_1706]
  have hD' : (τ : ℂ) * γ 1 0 + γ 1 1 ≠ 0 := by rwa [mul_comm]
  field_simp
  rw [h_loc_24894]
  field_simp
  ring

end Corollaries_1
