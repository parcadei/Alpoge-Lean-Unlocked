import P.Core_M46214
import P.WeightSingle_M81211
import P.HermitianPairingEqTwiceNormSq_M04901
import P.ExistsUniformTraceBound_M44118

open MvPolynomial
open Ari_102.Pri_101.PolynomialElimination_2

noncomputable section
namespace ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
open w_arith

private def interpolation_coordinate (r : ℕ) (v : Fin 3) (e : Fin r) : Fin 3 → MvPolynomial (bid_100 r) ℤ :=
  ![X (.inl (if v = 1 then 0 else 1)), X (.inr (.inr (v, e))),
    X (.inr (.inl v)) * ∏ e' ∈ Finset.univ.erase e, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)]

private theorem total_degree_le_sq_add_one (r : ℕ) (v : Fin 3) (e : Fin r) (l : Fin 3) :
    (interpolation_coordinate r v e l).totalDegree ≤ r ^ 2 + 1 := by
  have hX : ∀ x : bid_100 r, (X x : MvPolynomial (bid_100 r) ℤ).totalDegree ≤ r ^ 2 + 1
      := fun x => by
    rw [totalDegree_X]; omega
  have h2 : ∑ e' : Fin r, ((e' : ℕ) + 1) ≤ r ^ 2 := by
    calc ∑ e' : Fin r, ((e' : ℕ) + 1) ≤ ∑ h_arg_14645 : Fin r, r := Finset.sum_le_sum fun e' _ => e'.2
      _ = r ^ 2 := by simp [sq]
  fin_cases l
  · exact hX _
  · exact hX _
  · show (X _ * ∏ e' ∈ Finset.univ.erase e, _).totalDegree ≤ _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    have h1 : (∏ e' ∈ Finset.univ.erase e,
        (X (.inr (.inr (v, e'))) : MvPolynomial (bid_100 r) ℤ) ^ ((e' : ℕ) + 1)).totalDegree ≤
          ∑ e' : Fin r, ((e' : ℕ) + 1) := by
      refine (totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_sum fun e' _ => (totalDegree_X_pow _ _).le).trans ?_
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    omega

theorem polynomial_relation_condition_holds_5 : triple_witt_substitution_formula := by
  intro p _ K _ r m v e
  set U := exists_universal_support_polynomial p (fun _ : bid_100 r => m + 1) K
  set z : WittCoordinateLift p (Fin 3) (Pol_101 K fun _ : bid_100 r => m + 1) := fun l => aeval U
      (interpolation_coordinate r v e l) with hz
  refine ⟨ev K _ z, ?_, ?_, ?_⟩
  · rw [ev_variable]
    simp [hz, interpolation_coordinate, U, exists_universal_support_polynomial, relation_term_value]
  · intro γ Q _ hQ
    have hzI : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : bid_100 r => m + 1) K (m + 1) Finset.univ)
        ((r ^ 2 + 1 : ℕ) : ℤ) m (z l) := by
      intro l
      have hu : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : bid_100 r => m + 1) K
          (m + 1) Finset.univ) 1 m (U i) :=
        fun i => (witt_coeff_universal_support Finset.univ i m).ideal_morphism_transport (by simp)
      have h := number_field_polynomial_property.witt_coefficient_condition_aeval MultivariatePolynomials_1.polynomial_filtration_monotone_2 zero_le_one hu
          (total_degree_le_sq_add_one r v e l)
      simpa using h
    have := MultivariatePolynomials_1.witt_coefficient_weight_bound (fun _ => le_rfl) hzI hQ
    push_cast at this
    exact this
  · intro P
    refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun i => ?_) P
    have is_unit_of_matrix_base_change : ∀ l : Fin 3, WittVector.truncate (m + 1)
        (WittVector.map (ev K (exponent_vector 3 (m + 1)) z : Pol_101 K (exponent_vector 3 (m + 1)) →+* _)
            (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K l)) =
          WittVector.truncate (m + 1) (z l) := fun l => truncate_eval_universal_witt (K := K)
              (dep := exponent_vector 3 (m + 1)) z l
    have hR : aeval U ((X (.inr (.inl v)) : MvPolynomial (bid_100 r) ℤ) *
        ∏ e' : Fin r, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)) =
        z 1 ^ ((e : ℕ) + 1) * z 2 := by
      rw [show z 1 = aeval U (X (.inr (.inr (v, e)))) from rfl,
        show z 2 = aeval U ((X (.inr (.inl v)) : MvPolynomial (bid_100 r) ℤ) *
          ∏ e' ∈ Finset.univ.erase e, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)) from rfl,
        ← map_pow, ← map_mul, ← Finset.mul_prod_erase Finset.univ
          (fun e' : Fin r => (X (.inr (.inr (v, e'))) : MvPolynomial (bid_100 r) ℤ) ^
              ((e' : ℕ) + 1))
          (Finset.mem_univ e)]
      congr 1
      ring
    have hrel : WittVector.truncate (m + 1) (triple_witt_coordinates p K r m v) =
        WittVector.truncate (m + 1) (aeval U (gram_form_eq_quadratic_of_sum r v)) -
          WittVector.truncate (m + 1) (z 1) ^ ((e : ℕ) + 1) * WittVector.truncate
              (m + 1) (z 2) := by
      rw [← map_pow, ← map_mul, ← map_sub, ← hR, ← map_sub]
      rfl
    have h0 : z 0 = U (.inl (if v = 1 then 0 else 1)) := by
      simp [hz, interpolation_coordinate]
    show WittVector.truncate (m + 1) (U (.inl i)) = WittVector.truncate (m + 1) _
    simp only [Pi.add_apply, WittCoordinateLift.map, joint_or_coordinate_function]
    fin_cases v <;> fin_cases i <;> simp [Ari_102.Pri_101.sig] <;> simp only
        [is_unit_of_matrix_base_change, h0] <;> simp_all [gram_form_eq_quadratic_of_sum]

end ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
