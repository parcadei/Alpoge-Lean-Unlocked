import Mathlib
import P.SmoothHomogeneousPresentation_M77948

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.M.IntegralGenerators_1

open Matrix

noncomputable section

def matrix_field_condition_3 : Prop :=
  ∀ (exists_integral_lift_of_integer K : Type) [Field exists_integral_lift_of_integer] [CharZero exists_integral_lift_of_integer] [Field K] [Algebra exists_integral_lift_of_integer K]
    (s : K) (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (l : K), SmoothHomogeneousPresentation s exists_continuous_polynomial_divided_difference l →
    ∀ r : K, 2 * l * (l - 1) * exists_continuous_polynomial_divided_difference r + exists_continuous_polynomial_divided_difference l * (l ^ 2 - l + r ^ 2) ≠ 0

section Field

variable {exists_integral_lift_of_integer K : Type*} [Field exists_integral_lift_of_integer] [Field K] [Algebra exists_integral_lift_of_integer K]

def exists_integral_commutator_expansion (n m : Fin 3 → K) : Fin 3 → K :=
  ![2 * (n 1 * m 0 - n 0 * m 1), n 2 * m 0 - n 0 * m 2, 2 * (n 2 * m 1 - n 1 * m 2)]

def invariant_tensor_determinant_identity (n m p : Fin 3 → K) : K :=
  n 0 * (m 1 * p 2 - m 2 * p 1) - n 1 * (m 0 * p 2 - m 2 * p 0) + n 2 * (m 0 * p 1 - m 1 * p 0)

theorem derivation_two (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) : exists_continuous_polynomial_divided_difference (2 : K) = 0 := by
  simpa using exists_continuous_polynomial_divided_difference.map_natCast 2

theorem derivation_coordinate_identity (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (l : K) (n : Fin 3 → K) :
    derivation_triple exists_continuous_polynomial_divided_difference l n 0 = exists_continuous_polynomial_divided_difference (n 0) - exists_continuous_polynomial_divided_difference l * (2 * residue_matrix_condition_6.a l * n 1) ∧
    derivation_triple exists_continuous_polynomial_divided_difference l n 1 = exists_continuous_polynomial_divided_difference (n 1) - exists_continuous_polynomial_divided_difference l * (-(1 / 2) * n 0 + residue_matrix_condition_6.a l * n 2) ∧
    derivation_triple exists_continuous_polynomial_divided_difference l n 2 = exists_continuous_polynomial_divided_difference (n 2) - exists_continuous_polynomial_divided_difference l * (-(2 * (1 / 2)) * n 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [derivation_triple, parameter_matrix_3, ternary_matrix_1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem derivation_triple_commutator (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (l : K) (n m : Fin 3 → K) :
    derivation_triple exists_continuous_polynomial_divided_difference l (exists_integral_commutator_expansion n m) = exists_integral_commutator_expansion (derivation_triple exists_continuous_polynomial_divided_difference l n) m + exists_integral_commutator_expansion n (derivation_triple exists_continuous_polynomial_divided_difference l m) := by
  obtain ⟨a0, a1, a2⟩ := derivation_coordinate_identity exists_continuous_polynomial_divided_difference l (exists_integral_commutator_expansion n m)
  obtain ⟨n0, n1, power_growth_estimate_of_le_pow⟩ := derivation_coordinate_identity exists_continuous_polynomial_divided_difference l n
  obtain ⟨m0, m1, dot_product_singleton_words⟩ := derivation_coordinate_identity exists_continuous_polynomial_divided_difference l m
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at a0 ⊢
    rw [a0]; simp only [exists_integral_commutator_expansion, Pi.add_apply, n0, n1, m0, m1]
    simp [Derivation.leibniz, derivation_two]; ring
  · simp only [Fin.mk_one, Fin.isValue] at a1 ⊢
    rw [a1]; simp only [exists_integral_commutator_expansion, Pi.add_apply, n0, n1, power_growth_estimate_of_le_pow, m0, m1, dot_product_singleton_words]
    simp [Derivation.leibniz, derivation_two]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue] at a2 ⊢
    rw [a2]; simp only [exists_integral_commutator_expansion, Pi.add_apply, n1, power_growth_estimate_of_le_pow, m1, dot_product_singleton_words]
    simp [Derivation.leibniz, derivation_two]; ring

theorem alternating_expression_self (n : Fin 3 → K) : exists_integral_commutator_expansion n n = 0 := by
  funext i; fin_cases i <;> simp [exists_integral_commutator_expansion, mul_comm]

theorem adjoint_bracket_annihilates (n m p : Fin 3 → K) : exists_integral_commutator_expansion (exists_integral_commutator_expansion n m) (exists_integral_commutator_expansion n p) = (-4 * invariant_tensor_determinant_identity n m p) • n := by
  funext i; fin_cases i <;> simp [exists_integral_commutator_expansion, invariant_tensor_determinant_identity] <;> ring

theorem exists_smul_of_cross_eq_zero [CharZero K] {n m : Fin 3 → K} (hn : n ≠ 0) (h : exists_integral_commutator_expansion n m = 0) : ∃ β : K, m = β • n := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [exists_integral_commutator_expansion] at h0 h1 h2
  by_cases e0 : n 0 = 0
  · by_cases e1 : n 1 = 0
    · have e2 : n 2 ≠ 0 := by
        intro e2; apply hn; funext i; fin_cases i <;> simp [e0, e1, e2]
      refine ⟨m 2 / n 2, ?_⟩
      funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)
    · refine ⟨m 1 / n 1, ?_⟩
      funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)
  · refine ⟨m 0 / n 0, ?_⟩
    funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)

theorem det_derivation_matrix (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (l : K) (n : Fin 3 → K) :
    (derivation_matrix_1 exists_continuous_polynomial_divided_difference l n).det = invariant_tensor_determinant_identity n (derivation_triple exists_continuous_polynomial_divided_difference l n) (derivation_triple exists_continuous_polynomial_divided_difference l (derivation_triple exists_continuous_polynomial_divided_difference l n)) := by
  simp [derivation_matrix_1, Matrix.det_fin_three, invariant_tensor_determinant_identity]; ring

theorem exists_eigenvector_of_det_eq_zero [CharZero K] (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (l : K) (n : Fin 3 → K) (hn : n ≠ 0)
    (hd : invariant_tensor_determinant_identity n (derivation_triple exists_continuous_polynomial_divided_difference l n) (derivation_triple exists_continuous_polynomial_divided_difference l (derivation_triple exists_continuous_polynomial_divided_difference l n)) = 0) :
    ∃ v : Fin 3 → K, v ≠ 0 ∧ ∃ β : K, derivation_triple exists_continuous_polynomial_divided_difference l v = β • v := by
  by_cases hc : exists_integral_commutator_expansion n (derivation_triple exists_continuous_polynomial_divided_difference l n) = 0
  · obtain ⟨β, hβ⟩ := exists_smul_of_cross_eq_zero hn hc
    exact ⟨n, hn, β, hβ⟩
  · refine ⟨_, hc, ?_⟩
    apply exists_smul_of_cross_eq_zero hc
    rw [derivation_triple_commutator, alternating_expression_self, zero_add, adjoint_bracket_annihilates, hd]; simp

end Field

section Main

variable {exists_integral_lift_of_integer K : Type*} [Field exists_integral_lift_of_integer] [Field K] [Algebra exists_integral_lift_of_integer K] [CharZero K]

theorem derivation_mul_three (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (x y z : K) :
    exists_continuous_polynomial_divided_difference (x * y * z) = exists_continuous_polynomial_divided_difference x * y * z + x * exists_continuous_polynomial_divided_difference y * z + x * y * exists_continuous_polynomial_divided_difference z := by
  simp [Derivation.leibniz]; ring

theorem derivation_inv_two (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) : exists_continuous_polynomial_divided_difference ((2 : K)⁻¹) = 0 := by
  rw [Derivation.leibniz_inv, derivation_two]; simp

theorem coordinate_differential_system (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (l β : K) (v : Fin 3 → K)
    (wed_100 : derivation_triple exists_continuous_polynomial_divided_difference l v = β • v) :
    exists_continuous_polynomial_divided_difference (v 0) = β * v 0 + exists_continuous_polynomial_divided_difference l * (2 * residue_matrix_condition_6.a l * v 1) ∧
    exists_continuous_polynomial_divided_difference (v 1) = β * v 1 + exists_continuous_polynomial_divided_difference l * (-(2⁻¹) * v 0 + residue_matrix_condition_6.a l * v 2) ∧
    exists_continuous_polynomial_divided_difference (v 2) = β * v 2 - exists_continuous_polynomial_divided_difference l * v 1 := by
  obtain ⟨e0, e1, e2⟩ := derivation_coordinate_identity exists_continuous_polynomial_divided_difference l v
  have h0 := congrFun wed_100 0
  have h1 := congrFun wed_100 1
  have h2 := congrFun wed_100 2
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h0 - e0
  · linear_combination h1 - e1
  · linear_combination h2 - e2

theorem modular_entry_ne_zero {l : K} (hlo_200 : l ≠ 0) (level_ne_one : l ≠ 1) : residue_matrix_condition_6.a l ≠ 0 := by
  have : l - 1 ≠ 0 := sub_ne_zero.mpr level_ne_one
  simp [residue_matrix_condition_6.a, hlo_200, this]

theorem mul_modular_coefficient_eq_one {l : K} (hlo_200 : l ≠ 0) (level_ne_one : l ≠ 1) : 2 * l * (l - 1) * residue_matrix_condition_6.a l = 1 := by
  have : l - 1 ≠ 0 := sub_ne_zero.mpr level_ne_one
  simp only [residue_matrix_condition_6.a]; field_simp

theorem derivation_eigenvector_first_ne_zero (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (l β : K) (v : Fin 3 → K) (hdl : exists_continuous_polynomial_divided_difference l ≠ 0)
    (hlo_200 : l ≠ 0) (level_ne_one : l ≠ 1) (height_cons_one_le_sum : v ≠ 0) (wed_100 : derivation_triple exists_continuous_polynomial_divided_difference l v = β • v) : v 0 ≠ 0 := by
  obtain ⟨h0, h1, _⟩ := coordinate_differential_system exists_continuous_polynomial_divided_difference l β v wed_100
  have ha := modular_entry_ne_zero hlo_200 level_ne_one
  intro e0
  rw [e0] at h0 h1
  simp only [map_zero, mul_zero, zero_add] at h0
  have e1 : v 1 = 0 := by
    rcases mul_eq_zero.mp h0.symm with h | h
    · exact absurd h hdl
    · simpa [ha] using h
  rw [e1] at h1
  simp only [map_zero, mul_zero, zero_add, neg_mul] at h1
  have e2 : v 2 = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact absurd h hdl
    · simpa [ha] using h
  apply height_cons_one_le_sum; funext i; fin_cases i <;> simp [e0, e1, e2]

theorem derivation_discriminant_of_eigenvector (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (l β : K) (v : Fin 3 → K) (wed_100 : derivation_triple exists_continuous_polynomial_divided_difference l v = β • v) :
    exists_continuous_polynomial_divided_difference (v 1 * v 1 - v 0 * v 2) = 2 * β * (v 1 * v 1 - v 0 * v 2) := by
  obtain ⟨h0, h1, h2⟩ := coordinate_differential_system exists_continuous_polynomial_divided_difference l β v wed_100
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, h0, h1, h2]; ring

theorem eigenvector_constraint_of_lie_words (hM2 : lie_word_functionals) (exists_integral_lift_of_integer K : Type) [Field exists_integral_lift_of_integer] [CharZero exists_integral_lift_of_integer] [Field K]
    [Algebra exists_integral_lift_of_integer K] (s : K) (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (l : K) (hS : SmoothHomogeneousPresentation s exists_continuous_polynomial_divided_difference l) (β : K)
    (v : Fin 3 → K) (height_cons_one_le_sum : v ≠ 0) (wed_100 : derivation_triple exists_continuous_polynomial_divided_difference l v = β • v)
    (hq : v 1 * v 1 - v 0 * v 2 ≠ 0) : False := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap exists_integral_lift_of_integer K).injective
  obtain ⟨trace_bound_of_entry_bounds, hfin, hdl, hlo_200, level_ne_one⟩ := hS
  have he := derivation_eigenvector_first_ne_zero exists_continuous_polynomial_divided_difference l β v hdl hlo_200 level_ne_one height_cons_one_le_sum wed_100
  obtain ⟨h0, h1, h2⟩ := coordinate_differential_system exists_continuous_polynomial_divided_difference l β v wed_100
  set real_coordinate := (v 1 * v 1 - v 0 * v 2)⁻¹ with h_mem_1918
  have h_loc_18462 : exists_continuous_polynomial_divided_difference real_coordinate = -2 * β * real_coordinate := by
    rw [h_mem_1918, Derivation.leibniz_inv, derivation_discriminant_of_eigenvector exists_continuous_polynomial_divided_difference l β v wed_100, smul_eq_mul]
    field_simp
  set w : Fin 3 → K := ![-(v 2) * 2⁻¹, v 1, -(v 0) * 2⁻¹] with hw
  let Ψ : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => v i * w j * real_coordinate
  have hΨ : Ψ.map exists_continuous_polynomial_divided_difference = exists_continuous_polynomial_divided_difference l • (parameter_matrix_3 l * Ψ) - exists_continuous_polynomial_divided_difference l • (Ψ * parameter_matrix_3 l) := by
    have h_loc_4737 : ∀ i j, Ψ i j = v i * w j * real_coordinate := fun _ _ => rfl
    have hw0 : w 0 = -(v 2) * 2⁻¹ := rfl
    have hw1 : w 1 = v 1 := rfl
    have exists_norm_reduction : w 2 = -(v 0) * 2⁻¹ := rfl
    ext i j
    rw [Matrix.map_apply, h_loc_4737]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, h_loc_4737,
      smul_eq_mul, derivation_mul_three]
    fin_cases i <;> fin_cases j <;>
      simp [parameter_matrix_3, ternary_matrix_1, hw0, hw1, exists_norm_reduction, Derivation.leibniz, derivation_inv_two, h0, h1, h2, h_loc_18462] <;> ring
  have := hM2 exists_integral_lift_of_integer K s exists_continuous_polynomial_divided_difference l l ⟨trace_bound_of_entry_bounds, hfin, hdl, hlo_200, level_ne_one⟩ hlo_200 level_ne_one Ψ hΨ
  have e : Ψ 0 2 = v 0 * (-(v 0) * 2⁻¹) * real_coordinate := rfl
  rw [e] at this
  have h_ne_zero_1211 : real_coordinate ≠ 0 := inv_ne_zero hq
  simp [he, h_ne_zero_1211] at this

theorem differential_identity_of_isotropic_eigenvector (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (l β : K) (v : Fin 3 → K)
    (hdl : exists_continuous_polynomial_divided_difference l ≠ 0) (hlo_200 : l ≠ 0) (level_ne_one : l ≠ 1) (height_cons_one_le_sum : v ≠ 0) (wed_100 : derivation_triple exists_continuous_polynomial_divided_difference l v = β • v)
    (hq : v 1 * v 1 - v 0 * v 2 = 0) :
    2 * l * (l - 1) * exists_continuous_polynomial_divided_difference (v 1 / v 0) + exists_continuous_polynomial_divided_difference l * (l ^ 2 - l + (v 1 / v 0) ^ 2) = 0 := by
  have he := derivation_eigenvector_first_ne_zero exists_continuous_polynomial_divided_difference l β v hdl hlo_200 level_ne_one height_cons_one_le_sum wed_100
  obtain ⟨h0, h1, _⟩ := coordinate_differential_system exists_continuous_polynomial_divided_difference l β v wed_100
  have harnack_imaginary_part := mul_modular_coefficient_eq_one (K := K) hlo_200 level_ne_one
  set r := v 1 / v 0 with hr0
  have rea_104 : r * v 0 = v 1 := by rw [hr0]; field_simp
  have hr : exists_continuous_polynomial_divided_difference r * v 0 ^ 2 = v 0 * exists_continuous_polynomial_divided_difference (v 1) - v 1 * exists_continuous_polynomial_divided_difference (v 0) := by
    rw [hr0, Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have key : (2 * l * (l - 1) * exists_continuous_polynomial_divided_difference r + exists_continuous_polynomial_divided_difference l * (l ^ 2 - l + r ^ 2)) * v 0 ^ 2 = 0 := by
    linear_combination 2 * l * (l - 1) * hr + exists_continuous_polynomial_divided_difference l * (r * v 0 + v 1) * rea_104
      + 2 * l * (l - 1) * v 0 * h1 - 2 * l * (l - 1) * v 1 * h0 - exists_continuous_polynomial_divided_difference l * hq
      + exists_continuous_polynomial_divided_difference l * (v 0 * v 2 - 2 * v 1 ^ 2) * harnack_imaginary_part
  rcases mul_eq_zero.mp key with h | h
  · exact h
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) he

theorem analytic_indices_of_field_criterion (hM2 : lie_word_functionals) (hR : matrix_field_condition_3) : lie_word_functional_list := by
  intro exists_integral_lift_of_integer K _ _ _ _ s exists_continuous_polynomial_divided_difference l hS n hn dif_105
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap exists_integral_lift_of_integer K).injective
  rw [det_derivation_matrix] at dif_105
  obtain ⟨v, height_cons_one_le_sum, β, wed_100⟩ := exists_eigenvector_of_det_eq_zero exists_continuous_polynomial_divided_difference l n hn dif_105
  by_cases hq : v 1 * v 1 - v 0 * v 2 = 0
  · obtain ⟨trace_bound_of_entry_bounds, hfin, hdl, hlo_200, level_ne_one⟩ := hS
    exact hR exists_integral_lift_of_integer K s exists_continuous_polynomial_divided_difference l ⟨trace_bound_of_entry_bounds, hfin, hdl, hlo_200, level_ne_one⟩ (v 1 / v 0)
      (differential_identity_of_isotropic_eigenvector exists_continuous_polynomial_divided_difference l β v hdl hlo_200 level_ne_one height_cons_one_le_sum wed_100 hq)
  · exact eigenvector_constraint_of_lie_words hM2 exists_integral_lift_of_integer K s exists_continuous_polynomial_divided_difference l hS β v height_cons_one_le_sum wed_100 hq

end Main

end

end residue_matrix_condition_6.M.IntegralGenerators_1
