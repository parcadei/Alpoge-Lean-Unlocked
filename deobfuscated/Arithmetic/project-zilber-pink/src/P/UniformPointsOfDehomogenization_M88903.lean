import P.ExistsColumnChoiceForDetProduct_M15701
import P.DotProductSingletonWords_M27608

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace differentiable_function_integral_estimate.C.algebraic_dependence_condition_2
open SiegelGeometry PolynomialMatrix_4 PolynomialMatrix_4.AnalyticDegreeBounds Matrix Complex Finset
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison)
variable {g : ℕ}

theorem sym_of_symmetric {p : WittCoordinateLift g} (h : p.IsSymm) : sym (scalar_tower_polynomial_comparison p) = p := Matrix.ext fun i j =>
  (le_total i j).elim (fun l => norm_sym_entry_le _ l) fun l => (sym_comm _ i j).trans ((norm_sym_entry_le _ l).trans (h.apply i j))

theorem last_cases_symmetric_apply (τ : invariant_forms_submodule g) (z : Fin g → ℂ) (w : ℂ) : sym (affine_lie_morphism_of_torsion_fixed τ z w) = of fun i j =>
    Fin.lastCases (Fin.lastCases w z j) (fun i => Fin.lastCases (z i) (sym τ i) j) i :=
  sym_of_symmetric (IsSymm.ext fun i j => by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    exact sym_comm _ _ _)

theorem uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2 := by
  intro g τ z w α
  have e : sym (affine_lie_morphism_of_torsion_fixed τ z w) (Fin.last g) (Fin.last g) = w ∧ ∀ i, sym (affine_lie_morphism_of_torsion_fixed τ z w) i.castSucc (Fin.last g) = z i ∧
      sym (affine_lie_morphism_of_torsion_fixed τ z w) (Fin.last g) i.castSucc = z i ∧ ∀ j, sym (affine_lie_morphism_of_torsion_fixed τ z w) i.castSucc j.castSucc = sym τ i j := by
    simp only [last_cases_symmetric_apply, of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, implies_true, and_self]
  refine ⟨e, ?_⟩
  rintro ⟨-, s2, ν, d, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7⟩ h1 h2 h3 h4 h5
  have u : EquivariantThetaMap ν := ⟨a1, a2, fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
  have frame_residual : ∀ i j, (sym τ i j).im = matrix_mul_vec_eq_twice_component ν d i j := fun i j => (congrFun₂ a7 i j).trans (transpose_mul_diagonal_mul_apply ν d i j)
  have mixed_anticommutator_eq_scaled_delta : (sym τ).map im = of (matrix_mul_vec_eq_twice_component ν d) := Matrix.ext frame_residual
  have symmetric_shear_conjugation : (0 : ℝ) ≤ g := g.cast_nonneg
  have evr_100 : ∀ i, |α i| ≤ 1 := fun i => by nlinarith [h3 i, abs_nonneg (α i)]
  have q : α ⬝ᵥ of (matrix_mul_vec_eq_twice_component ν d) *ᵥ α ≤ ∑ i, ∑ j, |analytic_jet_coordinates τ i j| := by
    simp only [dotProduct, mulVec, of_apply, mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, analytic_jet_coordinates, frame_residual]
    exact (mul_le_of_le_one_left (by positivity) (evr_100 i)).trans (mul_le_of_le_one_right (abs_nonneg _) (evr_100 j))
  have S0 : 0 ≤ ∑ i, ∑ j, |analytic_jet_coordinates τ i j| := by positivity
  have weighted_characteristic_integral : ∀ i, d i ≤ ∑ i, ∑ j, |analytic_jet_coordinates τ i j| := fun i => (le_diagonal_of_pos u le_one_sub_inv_mul i).trans ((frame_residual i i).ge.trans ((le_abs_self _).trans
    ((single_le_sum (f := fun j => |analytic_jet_coordinates τ i j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
      (single_le_sum (f := fun i => ∑ j, |analytic_jet_coordinates τ i j|) (fun _ _ => by positivity) (mem_univ i)))))
  have c : ∀ i, (z i).im = ∑ k, d k * ν k i * ∑ j, ν k j * α j := fun i => by
    rw [show (z i).im = _ from congrFun h4 i, mixed_anticommutator_eq_scaled_delta]
    simp only [mulVec, dotProduct, of_apply, matrix_mul_vec_eq_twice_component, sum_mul, mul_sum]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc _ _ _)
  replace q := (gram_form_eq_quadratic_of_sum (ν := ν) (d := d) α).ge.trans q
  refine ⟨IsSymm.ext fun i j => sym_comm _ _ _, fun i j => ?_,
    of fun i j => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j) (fun i => Fin.lastCases (∑ j, ν i j * α j) (ν i) j) i,
    fun i => Fin.lastCases (w.im - ∑ k, d k * (∑ j, ν k j * α j) ^ 2) d i, fun i => ?_, fun i j l => ?_, fun i j l => ?_,
    fun i => ?_, fun i j l => ?_, fun i l => ?_, Matrix.ext fun i j => ?_⟩
  · induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp only [e.1, e.2]
    exacts [h2, h1 _, h1 _, s2 _ _]
  · induction i using Fin.lastCases <;> simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, a1]
  · induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [absurd l (lt_irrefl _), absurd l (Fin.le_last _).not_gt, a2 _ _ l]
  · induction i using Fin.lastCases with
    | last => exact absurd l (Fin.le_last _).not_gt
    | cast i =>
    induction j using Fin.lastCases <;> simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    · refine (abs_sum_le_dim_mul univ (η := 3 / 4 / (g + 1)) (by positivity) fun k _ => (abs_mul _ _).trans_le
        ((mul_le_of_le_one_left (abs_nonneg _) (u.le _ _)).trans ((le_div_iff₀' (by positivity)).2 (h3 k)))).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    · exact a3 _ _ l
  · induction i using Fin.lastCases <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [by linarith, le_one_sub_inv_mul _]
  · induction i using Fin.lastCases with
    | last => exact absurd j.2 (by rw [← l, Fin.val_last]; exact lt_irrefl _)
    | cast i =>
    induction j using Fin.lastCases <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [by linarith [weighted_characteristic_integral i], iterate_two_pow_le_ack _ _ l]
  · induction i using Fin.lastCases <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [by linarith, iterate_ack_le_higher_ack _ l]
  · refine (map_apply ..).trans (Eq.trans ?_ ((transpose_mul_diagonal_mul_apply _ _ i j).trans (Fin.sum_univ_castSucc _)).symm)
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [e.1, e.2, of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, mul_one, mul_zero, zero_mul, add_zero]
    · simp only [sq, mul_assoc, add_sub_cancel]
    · exact (c _).trans (sum_congr rfl fun _ _ => mul_right_comm _ _ _)
    · exact c _
    · exact frame_residual _ _

end differentiable_function_integral_estimate.C.algebraic_dependence_condition_2
