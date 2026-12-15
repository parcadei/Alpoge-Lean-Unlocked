module
public import P.IntermediateFieldDegreeBound_M20973

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion.finite_feature_condition.FiniteMatrixSums_4
open Corollaries_1.Curves_1

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {M : Type} [DecidableEq M]
  (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (j : 𝓑.sta_100 ↪ M)

theorem pd_eval_inr (i : M) (u : K) : P.pd (.inr i) (P.x (.inr i) u) = P.x (.inr i) (𝓑.D u) := by
  rw [P.partial_coordinate, if_pos rfl]

theorem pd_inr_x_inr_of_ne {i l : M} (h : l ≠ i) (u : K) : P.pd (.inr i) (P.x (.inr l) u) = 0 := by
  rw [P.partial_coordinate, if_neg (by simpa [eq_comm] using h)]

theorem pd_right_coordinate_sub {i l : M} (h : l ≠ i) : P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) = 1 := by
  rw [map_sub, pd_eval_inr, pd_inr_x_inr_of_ne P h, 𝓑.derivation_eq, map_one, sub_zero]

theorem partial_matrix_coeff_eq_zero {i : M} (hi : i ∉ Set.range j) (a b : 𝓑.sta_100) : P.pd (.inr i) (complex_matrix_coefficient P j a b) = 0 := by
  classical
  set A : Matrix 𝓑.sta_100 𝓑.sta_100 P.L := Matrix.of fun b' c => exi_110 P (.inr (j c)) b' with h_arg_14139
  have hA : ∀ b' c, P.pd (.inr i) (A b' c) = 0 := fun b' c =>
    pd_inr_x_inr_of_ne P (fun h => hi ⟨c, h⟩) _
  show P.pd (.inr i) (A⁻¹ a b) = 0
  by_cases dif_105 : IsUnit A.det
  · set auxiliary_matrix_minor : Matrix 𝓑.sta_100 𝓑.sta_100 P.L := Matrix.of fun a b => P.pd (.inr i) (A⁻¹ a b)
    have hDA : auxiliary_matrix_minor * A = 0 := by
      ext a c
      have h1 := congrArg (P.pd (.inr i)) (congrFun (congrFun (Matrix.nonsing_inv_mul A dif_105) a) c)
      rw [Matrix.mul_apply, map_sum] at h1
      have h2 : P.pd (.inr i) ((1 : Matrix 𝓑.sta_100 𝓑.sta_100 P.L) a c) = 0 := by
        rw [Matrix.one_apply]
        split_ifs <;> simp
      rw [h2] at h1
      simp only [Derivation.leibniz, hA, smul_eq_mul, mul_zero, zero_add] at h1
      rw [Matrix.mul_apply, Matrix.zero_apply, ← h1]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hD : auxiliary_matrix_minor = 0 := by
      rw [← Matrix.mul_one auxiliary_matrix_minor, ← Matrix.mul_nonsing_inv A dif_105, ← Matrix.mul_assoc, hDA, Matrix.zero_mul]
    exact congrFun (congrFun hD a) b
  · rw [Matrix.nonsing_inv_apply_not_isUnit A dif_105]
    simp

theorem partial_dual_eval_eq_zero {i l : M} (hi : i ∉ Set.range j) (h : l ≠ i) (a : 𝓑.sta_100) :
    P.pd (.inr i) (dual_number_eval_1 P j a l) = 0 := by
  simp only [dual_number_eval_1, map_sum, Derivation.leibniz, partial_matrix_coeff_eq_zero P j hi, exi_110, pd_inr_x_inr_of_ne P h, smul_zero, add_zero,
    Finset.sum_const_zero]

theorem dual_eval_eq_sum_coordinates {i : M} (hi : i ∉ Set.range j) (a : 𝓑.sta_100) :
    P.pd (.inr i) (dual_number_eval_1 P j a i) = ∑ b, complex_matrix_coefficient P j a b * P.x (.inr i) (𝓑.D (𝓑.s b)) := by
  simp only [dual_number_eval_1, map_sum, Derivation.leibniz, partial_matrix_coeff_eq_zero P j hi, exi_110, pd_eval_inr, smul_eq_mul, mul_zero,
    add_zero]

theorem fiber_sum_eq_coordinate {o i : M} (a₀ a₁ : 𝓑.sta_100) (hi : i ∉ Set.range j) (h_loc_3846 : o ≠ i)
    (h_loc_20358 : dual_number_eval_1 P j a₀ i ≠ 0) (h_loc_11034 : dual_number_eval_1 P j a₀ o ≠ 0) (h_loc_4324 : dual_number_eval_1 P j a₁ o ≠ 0) :
    Corollaries_1.Curves_1.finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i = dual_number_eval_1 P j a₀ o / dual_number_eval_1 P j a₁ o *
      (dual_number_eval_1 P j a₀ i * P.pd (.inr i) (dual_number_eval_1 P j a₁ i) -
        dual_number_eval_1 P j a₁ i * P.pd (.inr i) (dual_number_eval_1 P j a₀ i)) / dual_number_eval_1 P j a₀ i ^ 3 := by
  have hr : tangent_minor_cross_identity P j o a₀ a₁ i =
      dual_number_eval_1 P j a₀ o / dual_number_eval_1 P j a₁ o * (dual_number_eval_1 P j a₁ i / dual_number_eval_1 P j a₀ i) := by
    unfold tangent_minor_cross_identity
    field_simp
  have hc : P.pd (.inr i) (dual_number_eval_1 P j a₀ o / dual_number_eval_1 P j a₁ o) = 0 := by
    rw [Derivation.leibniz_div, partial_dual_eval_eq_zero P j hi h_loc_3846, partial_dual_eval_eq_zero P j hi h_loc_3846]
    simp
  unfold Corollaries_1.Curves_1.finsum_over_fiber_eq_base_add_ite
  rw [hr, Derivation.leibniz, hc, smul_zero, add_zero, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  field_simp

end w_arith.tower_pairing_criterion.finite_feature_condition.FiniteMatrixSums_4
