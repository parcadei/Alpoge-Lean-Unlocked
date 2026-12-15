import P.SuccAboveApproximation_M94997

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.P
open SiegelGeometry Matrix Complex
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison weight_submonoid)
variable {g M : ℕ} {w w' : invariant_forms_submodule g → ℝ} {f f' : invariant_forms_submodule g → ℂ} {n n' a b c : ℤ} {F F' : invariant_forms_submodule g → WittCoordinateLift g} {v : invariant_forms_submodule g}

namespace double_block_equiv

theorem det_invariant_form_ne_zero (wed_100 : v ∈ ReductionCompatible g) (hB : (transpose_pair_matrix_mul_self M v).det ≠ 0) (h : ∀ p, IsTerm (fun _ => 1 / (o153732 g : ℝ) ^ 4) fun v : invariant_forms_submodule g => exists_bounded_degree_map M v p) :
    (invariant_form_matrix M v).det ≠ 0 := fun z => by
  obtain ⟨x, x0, e⟩ := exists_vecMul_eq_zero_iff.2 z
  obtain ⟨N₁, N₂⟩ := analytic_constant_lower_bounds g
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = ∑ p, x p • vector_action_mul_apply M p v := ⟨_, rfl⟩
  have a : ∀ k, ‖Δ k‖ ≤ 1 / (o153732 g : ℝ) ^ 4 * (o153732 g ^ 2 * ∑ p, ‖Δ p‖) := fun k => by
    have b : Δ k + fderiv ℂ (exists_bounded_degree_map M) v Δ k = 0 := by
      simpa [hΔ, vecMul, dotProduct, invariant_form_matrix, mul_add, Finset.sum_add_distrib] using congrFun e k
    rw [eq_neg_of_add_eq_zero_left b, norm_neg, fderiv_pi fun p => (h p v wed_100).1.differentiableAt]
    refine ((h k v wed_100).2.2 Δ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rcases min_choice (analytic_jet_coordinates v p.1.1 p.1.1) (analytic_jet_coordinates v p.1.2 p.1.2) with m | m <;>
      rw [m, div_le_iff₀ (pow_pos (diagonal_jet_bounds wed_100 _).1 2), mul_right_comm] <;>
      exact le_mul_of_one_le_left (norm_nonneg _) (zpow_ofNat (o153732 g : ℝ) 2 ▸ (diagonal_jet_bounds wed_100 _).2)
  have s := Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => a k
  have s0 : 0 ≤ ∑ p, ‖Δ p‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have cd : ((Finset.univ : Finset (right_index_finset g)).card : ℝ) ≤ g * g := by
    exact_mod_cast (Fintype.card_subtype_le _).trans_eq (by simp)
  rw [nsmul_eq_mul, ← mul_assoc (1 / _), show 1 / (o153732 g : ℝ) ^ 4 * o153732 g ^ 2 = 1 / o153732 g ^ 2 by field_simp,
    one_div_mul_eq_div, ← mul_div_assoc, le_div_iff₀' (by positivity)] at s
  have s1 : ∑ p, ‖Δ p‖ = 0 := le_antisymm (not_lt.1 fun l => by
    nlinarith [le_of_mul_le_mul_right s l, g.cast_nonneg (α := ℝ)]) s0
  have t : Δ = scalar_tower_polynomial_comparison ((transpose_pair_matrix_mul_self M v)⁻¹ * sym x * (transpose_pair_matrix_mul_self M v)⁻¹ᵀ) := by
    have : sym x = ∑ p, x p • sym (Pi.single p 1) :=
      (congrArg invariant_form_coordinates_1 (pi_eq_sum_univ' x)).trans (by simp only [map_sum, _root_.map_smul]; rfl)
    rw [hΔ, this, Matrix.mul_sum, Matrix.sum_mul]
    ext p
    simp [vector_action_mul_apply, scalar_tower_polynomial_comparison, Matrix.sum_apply]
  have u : (transpose_pair_matrix_mul_self M v)⁻¹ * sym x * (transpose_pair_matrix_mul_self M v)⁻¹ᵀ = 0 := by
    have y : ((transpose_pair_matrix_mul_self M v)⁻¹ * sym x * (transpose_pair_matrix_mul_self M v)⁻¹ᵀ)ᵀ = (transpose_pair_matrix_mul_self M v)⁻¹ * sym x * (transpose_pair_matrix_mul_self M v)⁻¹ᵀ := by
      rw [transpose_mul, transpose_mul, transpose_transpose, show (sym x)ᵀ = sym x from Matrix.ext (succ_above_approximation x),
        Matrix.mul_assoc]
    have z := fun p => (congrFun t p).symm.trans (norm_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _).1 s1 p (Finset.mem_univ p)))
    ext i j
    exact (le_total i j).elim (fun l => z ⟨(i, j), l⟩) fun l => (congrFun₂ y j i).trans (z ⟨(j, i), l⟩)
  have i := isUnit_nonsing_inv_det _ (Ne.isUnit hB)
  rw [((isUnit_iff_isUnit_det _).2 (isUnit_det_transpose _ i)).mul_left_eq_zero,
    ((isUnit_iff_isUnit_det _).2 i).mul_right_eq_zero] at u
  exact x0 (funext fun p => by simpa [sym, p.2] using congrFun₂ u p.1.1 p.1.2)

end double_block_equiv
end PolynomialMatrix_4.P
