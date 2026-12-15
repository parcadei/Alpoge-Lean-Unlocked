module
public import P.PoleBoundData_M70210

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.ridout_form_condition
open Ari_102 MvPolynomial
open Ari_102.Pri_101.PrimeSupport_2 (ex)

namespace relation_coeff_weight_filtration

variable {R : Type} [CommRing R]

theorem auxiliary_transform_mem (r : ℕ) (G : MvPolynomial (Fin 2) R) :
    padic_coordinate_eval R r G = rename ![SevenIndexConstraint.auxiliary_variable_polynomial_transform, SevenIndexConstraint.exists_common_polynomial_denominator] G := by
  rw [padic_coordinate_eval, rename_eq_aeval]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem total_degree_padic_coordinate_eval_le {q : ℕ} (r : ℕ) {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) :
    (padic_coordinate_eval R r G).totalDegree ≤ q := by
  rw [auxiliary_transform_mem]
  exact (totalDegree_rename_le _ G).trans hG.totalDegree_le

theorem weighted_log_sum_le_log {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have hs : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, hs]
  have hshift := Finset.sum_range_succ' (fun i => i) (r ^ 2)
  rw [add_zero] at hshift
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2), ← hshift]
  have hg := Finset.sum_range_id_mul_two (r ^ 2 + 1)
  simp only [Nat.add_sub_cancel] at hg
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by
    have : 4 ≤ r ^ 2 := by nlinarith
    nlinarith
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

theorem coordinate_polynomial_homogeneous (r : ℕ) : (seven_index_polynomial_1 R r).IsHomogeneous (∑ j, ex r j) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem seven_index_polynomial_homogeneous (r : ℕ) : (seven_index_polynomial R r).IsHomogeneous (∑ j, (ex r j - 1)) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem total_degree_mul_vars_le_two {σ : Type} (x y : σ) : (X x * X y : MvPolynomial σ R).totalDegree ≤ 2 :=
  ((isHomogeneous_X R x).mul (isHomogeneous_X R y)).totalDegree_le

end relation_coeff_weight_filtration

open relation_coeff_weight_filtration in
theorem polynomial_size_majorant : relation_coeff_weight_filtration := by
  intro R _ q r K' G s₀ n₀ M hr hG i
  have hF := total_degree_padic_coordinate_eval_le r hG
  have hS := weighted_log_sum_le_log hr
  have hS' : ∑ j, (ex r j - 1) ≤ r ^ 4 :=
    (Finset.sum_le_sum fun j _ => Nat.sub_le (ex r j) 1).trans hS
  have h_loc_20398 : r + 1 ≤ r ^ 4 + 1 := by
    have : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
    omega
  have h2 : 2 ≤ r ^ 4 := le_trans hr (Nat.le_self_pow (by norm_num) r)
  fin_cases i
  ·
    have hC : (C s₀ ^ r * padic_coordinate_eval R r G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by
        rw [← C_pow, totalDegree_C]
        omega)
    have hB : (X SevenIndexConstraint.beta ^ r * X SevenIndexConstraint.exists_quartic_duplication_matrix : MvPolynomial (SevenIndexConstraint r) R).totalDegree ≤ r + 1 :=
      ((isHomogeneous_X_pow SevenIndexConstraint.beta r).mul (isHomogeneous_X R SevenIndexConstraint.exists_quartic_duplication_matrix)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    have hC : (C n₀ * padic_coordinate_eval R r G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by
        rw [totalDegree_C]
        omega)
    have hP : (seven_index_polynomial_1 R r * X SevenIndexConstraint.com_108).totalDegree ≤ ∑ j, ex r j + 1 :=
      ((coordinate_polynomial_homogeneous r).mul (isHomogeneous_X R SevenIndexConstraint.com_108)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    exact (totalDegree_sub_C_le _ _).trans ((total_degree_mul_vars_le_two _ _).trans (by omega))
  ·
    have hL : (X SevenIndexConstraint.lead : MvPolynomial (SevenIndexConstraint r) R).totalDegree ≤ 1 :=
      (isHomogeneous_X R SevenIndexConstraint.lead).totalDegree_le
    have hP : (X SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ K' * seven_index_polynomial R r).totalDegree ≤ K' + ∑ j, (ex r j - 1) :=
      ((isHomogeneous_X_pow SevenIndexConstraint.auxiliary_variable_polynomial_transform K').mul (seven_index_polynomial_homogeneous r)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (total_degree_mul_vars_le_two _ _).trans (by omega)
    · exact (total_degree_mul_vars_le_two _ _).trans (by omega)

end w_arith.ridout_form_condition
