import Mathlib
import P.NumberFieldCoordinateConditions_M83901

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.I

open scoped MatrixGroups

namespace MatrixAction_1

theorem first_third_basis_product : exists_integral_commutator_expansion ![1, 0, 0] ![0, 0, 1] = (2 : ℚ) • ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [exists_integral_commutator_expansion]

theorem first_second_basis_product : exists_integral_commutator_expansion ![1, 0, 0] ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [exists_integral_commutator_expansion]

theorem scaled_coordinate_identity (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ)
    (h_loc_19016 : ∀ p r, θ (exists_integral_commutator_expansion p r) = exists_integral_commutator_expansion (θ p) (θ r)) (hl : 0 < lam)
    (h1 : θ ![1, 0, 0] = lam • sq_le_sum_norm_pow_sq a c) (h2 : θ ![0, 0, 1] = mu • sq_le_sum_norm_pow_sq a' c') :
    lam * mu * (c * a' - a * c') ^ 2 = 1 ∧
      θ ![0, 1, 0] = (c * a' - a * c')⁻¹ • linear_form_mul_matrix a c a' c' := by
  have int_109 : θ ![0, 1, 0] = (lam * mu * (c * a' - a * c')) • linear_form_mul_matrix a c a' c' := by
    have h_loc_11507 : (2 : ℚ) • θ ![0, 1, 0] = exists_integral_commutator_expansion (lam • sq_le_sum_norm_pow_sq a c) (mu • sq_le_sum_norm_pow_sq a' c') := by
      rw [← map_smul, ← first_third_basis_product, h_loc_19016, h1, h2]
    have e : θ ![0, 1, 0] = (1 / 2 : ℚ) • ((2 : ℚ) • θ ![0, 1, 0]) := by
      rw [smul_smul]; norm_num
    rw [e, h_loc_11507]
    ext j; fin_cases j <;> simp [exists_integral_commutator_expansion, sq_le_sum_norm_pow_sq, linear_form_mul_matrix] <;> ring
  have h3 : θ ![1, 0, 0] = exists_integral_commutator_expansion (θ ![1, 0, 0]) (θ ![0, 1, 0]) := by rw [← h_loc_19016, first_second_basis_product]
  rw [int_109, h1] at h3
  have eva_108 : θ ![1, 0, 0] ≠ 0 := by
    intro h
    have h' := θ.injective (h.trans (map_zero θ).symm)
    have := congrFun h' 0
    simp at this
  rw [h1] at eva_108
  have c0 := congrFun h3 0
  have c2 := congrFun h3 2
  simp only [exists_integral_commutator_expansion, sq_le_sum_norm_pow_sq, linear_form_mul_matrix, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at c0 c2
  have hac : a ≠ 0 ∨ c ≠ 0 := by
    by_contra hh
    rw [not_or, not_not, not_not] at hh
    apply eva_108
    rw [hh.1, hh.2]
    ext j; fin_cases j <;> simp [sq_le_sum_norm_pow_sq]
  have hW : lam * mu * (c * a' - a * c') ^ 2 = 1 := by
    rcases hac with ha | hc
    · have e : lam * a ^ 2 * (lam * mu * (c * a' - a * c') ^ 2 - 1) = 0 := by
        linear_combination -c0
      rcases mul_eq_zero.mp e with e | e
      · exfalso; exact (mul_ne_zero hl.ne' (pow_ne_zero 2 ha)) e
      · linarith
    · have e : lam * c ^ 2 * (lam * mu * (c * a' - a * c') ^ 2 - 1) = 0 := by
        linear_combination -c2
      rcases mul_eq_zero.mp e with e | e
      · exfalso; exact (mul_ne_zero hl.ne' (pow_ne_zero 2 hc)) e
      · linarith
  refine ⟨hW, ?_⟩
  rw [int_109]
  have h_ne_zero_699 : c * a' - a * c' ≠ 0 := by
    intro h0; rw [h0] at hW; simp at hW
  congr 1
  field_simp
  linear_combination hW

end MatrixAction_1

theorem finite_matrix_index_property : polynomial_differentiability_condition_3 := by
  intro θ lam mu a c a' c' h_loc_19016 hl _ h1 h2
  exact MatrixAction_1.scaled_coordinate_identity θ lam mu a c a' c' h_loc_19016 hl h1 h2

end EllipticFunctionArithmetic.I

namespace EllipticFunctionArithmetic.I

open scoped MatrixGroups

namespace MatrixAction_1

theorem single_zero_eq_first_basis : (Pi.single 0 1 : Fin 3 → ℚ) = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp
theorem single_one_eq_second_basis : (Pi.single 1 1 : Fin 3 → ℚ) = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp
theorem single_two_eq_third_basis : (Pi.single 2 1 : Fin 3 → ℚ) = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp

theorem theta_basis_expansion (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ)
    (h_loc_19016 : ∀ p r, θ (exists_integral_commutator_expansion p r) = exists_integral_commutator_expansion (θ p) (θ r)) (hl : 0 < lam)
    (h1 : θ ![1, 0, 0] = lam • sq_le_sum_norm_pow_sq a c) (h2 : θ ![0, 0, 1] = mu • sq_le_sum_norm_pow_sq a' c') (z w : ℂ) :
    subspace_weight θ z w =
      (lam : ℂ) * (((a' : ℂ) - (c' : ℂ) * w) / (((lam * (c * a' - a * c') : ℚ)) : ℂ) -
        z * ((a : ℂ) - (c : ℂ) * w)) ^ 2 := by
  obtain ⟨hW, int_109⟩ := scaled_coordinate_identity θ lam mu a c a' c' h_loc_19016 hl h1 h2
  have h_ne_zero_699 : c * a' - a * c' ≠ 0 := by
    intro h0; rw [h0] at hW; simp at hW
  have h_loc_24055 : mu = 1 / (lam * (c * a' - a * c') ^ 2) := by
    field_simp; linear_combination hW
  have h_cont_42 : ((c * a' - a * c' : ℚ) : ℂ) ≠ 0 := by exact_mod_cast h_ne_zero_699
  have hlc : ((lam : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  simp only [subspace_weight, quadratic_eval, complex_coordinate_transform_2, Fin.sum_univ_three, single_zero_eq_first_basis, single_one_eq_second_basis, single_two_eq_third_basis, h1, h2, int_109, h_loc_24055]
  simp only [sq_le_sum_norm_pow_sq, linear_form_mul_matrix, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast at h_cont_42 hlc ⊢
  field_simp
  ring

theorem commutator_push_eq_det_smul (g : SL(2, ℤ)) (p r : Fin 3 → ℚ) :
    exists_integral_commutator_expansion (push g p) (push g r) =
      ((g 0 0 : ℚ) * (g 1 1 : ℚ) - (g 0 1 : ℚ) * (g 1 0 : ℚ)) • push g (exists_integral_commutator_expansion p r) := by
  ext j; fin_cases j <;> simp [exists_integral_commutator_expansion, push] <;> ring

theorem sl_det_rat_eq_one (g : SL(2, ℤ)) : (g 0 0 : ℚ) * (g 1 1 : ℚ) - (g 0 1 : ℚ) * (g 1 0 : ℚ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  have h' : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ℚ) = 1 := by rw [h]; simp
  push_cast at h'
  exact h'

theorem push_mul (g h : SL(2, ℤ)) (p : Fin 3 → ℚ) : push (g * h) p = push g (push h p) := by
  ext j; fin_cases j <;> simp [push, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem push_one (p : Fin 3 → ℚ) : push 1 p = p := by
  ext j; fin_cases j <;> simp [push]

theorem push_action_mul {n : ℕ} (γ' γ : Fin n → SL(2, ℤ)) (P : FinitePadicDifferentialData n) (S0 : Finset (Fin n)) (k : S0) :
    push (γ' k) (rational_differential_coordinates γ P S0 k) = rational_differential_coordinates (γ' * γ) P S0 k := by
  ext j; fin_cases j <;> simp [push, rational_differential_coordinates, sq_le_sum_norm_pow_sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end MatrixAction_1

theorem finite_matrix_family_property_2 : differential_polynomial_relation := by
  intro θ lam mu a c a' c' h_loc_19016 hl _ h1 h2 z w
  exact MatrixAction_1.theta_basis_expansion θ lam mu a c a' c' h_loc_19016 hl h1 h2 z w

theorem finite_matrix_index_condition_1 : push_action_and_coordinate_equivariance := by
  refine ⟨fun g p r => ?_, MatrixAction_1.push_mul, MatrixAction_1.push_one,
    fun n γ' γ P S0 k => MatrixAction_1.push_action_mul γ' γ P S0 k⟩
  rw [MatrixAction_1.commutator_push_eq_det_smul, MatrixAction_1.sl_det_rat_eq_one, one_smul]

end EllipticFunctionArithmetic.I
