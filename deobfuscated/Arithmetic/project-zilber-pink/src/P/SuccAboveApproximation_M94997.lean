import P.FgAdjoinAndIsTranscendenceBasis_M03766

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.P
open SiegelGeometry Matrix Complex
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison weight_submonoid)
variable {g M : ℕ} {w w' : invariant_forms_submodule g → ℝ} {f f' : invariant_forms_submodule g → ℂ} {n n' a b c : ℤ} {F F' : invariant_forms_submodule g → WittCoordinateLift g} {v : invariant_forms_submodule g}

namespace double_block_equiv

theorem linear_le_matrix_bound (g : ℕ) : 2 * g + 16 ≤ o153732 g := le_trans (by nlinarith) Nat.lt_two_pow_self.le

theorem analytic_constant_lower_bounds (g : ℕ) : (2 : ℝ) * g ≤ o153732 g ∧ (16 : ℝ) ≤ o153732 g := by
  have := linear_le_matrix_bound g
  exact ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩

theorem mat_110 (h : RationalMatrixFamilyBounds g M) : exists_ring_maps_with_nilpotent_images 2 (g + 8) ≤ M / 2 ∧ o153732 g ^ 16 ≤ M / 2 := by
  have a : exists_ring_maps_with_nilpotent_images 2 (g + 8) ≤ M / 2 := (Nat.le_div_iff_mul_le two_pos).2 (le_trans
    (show 2 ^ (exists_ring_maps_with_nilpotent_images 1 (g + 8) + 1) ≤ _ from Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self) h.1)
  refine ⟨a, le_trans ?_ a⟩
  rw [o153732, ← pow_mul]
  refine Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ (g + 4 + 4) from (Nat.mul_le_mul_right 16 ?_).trans_eq
    (pow_add 2 _ 4).symm)
  clear a h
  induction g with
  | zero => norm_num
  | succ g ih => rw [add_right_comm, pow_succ 2]; exact le_trans (by ring_nf; omega) (Nat.mul_le_mul_right 2 ih)

theorem succ_above_approximation (v : invariant_forms_submodule g) (i j : Fin g) : sym v j i = sym v i j := by
  rcases lt_trichotomy i j with h | rfl | h
  exacts [by simp [sym, h.le, h.not_ge], rfl, by simp [sym, h.le, h.not_ge]]

def invariant_form_coordinates_1 : invariant_forms_submodule g →ₗ[ℂ] WittCoordinateLift g where
  toFun := sym
  map_add' x y := by ext i j; simp only [sym, of_apply, Matrix.add_apply]; split_ifs <;> rfl
  map_smul' z x := by ext i j; simp only [sym, of_apply, Matrix.smul_apply]; split_ifs <;> rfl

theorem diagonal_jet_bounds (wed_100 : v ∈ ReductionCompatible g) (i : Fin g) : 0 < analytic_jet_coordinates v i i ∧ 1 ≤ (o153732 g : ℝ) ^ (2 : ℤ) * analytic_jet_coordinates v i i ^ 2 := by
  have h := wed_100.1 i
  refine ⟨(mul_pos_iff_of_pos_left (by linarith [(analytic_constant_lower_bounds g).2])).1 (zero_lt_one.trans h), ?_⟩
  rw [zpow_ofNat, ← mul_pow]
  exact one_le_pow₀ h.le

end double_block_equiv
end PolynomialMatrix_4.P
