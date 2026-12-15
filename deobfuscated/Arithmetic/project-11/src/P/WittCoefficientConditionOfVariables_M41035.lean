import P.Core_M46214
import P.WeightSingle_M81211
import P.HermitianPairingEqTwiceNormSq_M04901

namespace ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
open w_arith
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2

private theorem total_degree_rational_shadow_le (r : ℕ) (v : Fin 3) :
    (rational_shadow_estimate r v).totalDegree ≤ r ^ 2 + 1 := by
  have complex_function_pairing : (gram_form_eq_quadratic_of_sum r v).totalDegree ≤ 1 := by
    fin_cases v <;> simp only [gram_form_eq_quadratic_of_sum, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact (totalDegree_X _).le
    · exact (totalDegree_X _).le
    · exact (totalDegree_add _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  have height_bound_prod : (∏ e : Fin r, (X (.inr (.inr (v, e))) : MvPolynomial (bid_100 r) ℤ) ^
      ((e : ℕ) + 1)).totalDegree
      ≤ r ^ 2 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ e : Fin r, ((X (.inr (.inr (v, e))) : MvPolynomial (bid_100 r) ℤ) ^
        ((e : ℕ) + 1)).totalDegree
        ≤ ∑ _e : Fin r, r := Finset.sum_le_sum fun e _ => by
          rw [totalDegree_X_pow]
          exact e.2
      _ = r ^ 2 := by simp [sq]
  refine (totalDegree_sub _ _).trans (max_le (complex_function_pairing.trans (by omega)) ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  omega

section Prime
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

private theorem witt_coefficient_condition_of_variables {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (exists_universal_support_polynomial p (fun _ : ι => m + 1) K i) :=
  (witt_coeff_universal_support (p := p) (K := K) (dep := fun _ : ι => m + 1)
      (n := m + 1) Finset.univ i m).ideal_morphism_transport (by simp)

private theorem joint_coordinate_filtered (v : Fin 3) (e : ℕ) (l : Fin 2) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (exponent_vector 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
        (joint_or_coordinate_function p K m v e l) := by
  set z := exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K
  have hm := MultivariatePolynomials_1.polynomial_filtration_monotone_2 (p := p) (dep := exponent_vector 3 (m + 1)) (K := K) (n := m + 1)
      (T := Finset.univ)
  have hA : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (exponent_vector 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
      (z 1 ^ e * z 2) :=
    (((witt_coefficient_condition_of_variables p K m 1).pow e).mul (witt_coefficient_condition_of_variables p K m 2)).ideal_morphism_transport (by push_cast; ring)
  have hB : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (exponent_vector 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m (z 0) :=
    (witt_coefficient_condition_of_variables p K m 0).mono hm (by omega)
  have hC : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (exponent_vector 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
      (z 1 ^ e * z 2 - z 0) := by
    rw [sub_eq_add_neg]
    exact hA.add hB.exi_106
  have hxo : joint_or_coordinate_function p K m v e l = ![![z 1 ^ e * z 2, z 0, z 1 ^ e * z 2 - z 0] v,
      ![z 0, z 1 ^ e * z 2, z 0] v] l := rfl
  rw [hxo]
  fin_cases l <;> fin_cases v
  · exact hA
  · exact hB
  · exact hC
  · exact hB
  · exact hA
  · exact hB

private theorem triple_witt_coordinate_bound (r : ℕ) (v : Fin 3) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : bid_100 r => m + 1) K (m + 1) Finset.univ) ((r ^ 2 + 1 : ℕ) : ℤ) m
      (triple_witt_coordinates p K r m v) :=
  (number_field_polynomial_property.witt_coefficient_condition_aeval (MultivariatePolynomials_1.polynomial_filtration_monotone_2) zero_le_one (witt_coefficient_condition_of_variables p K m)
      (total_degree_rational_shadow_le r v)).ideal_morphism_transport
    (by push_cast; ring)

end Prime

theorem polynomial_gluing_condition_holds : polynomial_gluing_condition := by
  intro p _ K _ r m
  refine ⟨fun v e γ P _ hP => ?_, fun γ Q _ hQ => ?_⟩
  · have h := MultivariatePolynomials_1.witt_coefficient_weight_bound (fun _ => le_rfl) (fun l => joint_coordinate_filtered p K m v e l) hP
    simpa using h
  · have h := MultivariatePolynomials_1.witt_coefficient_weight_bound (fun _ => le_rfl) (fun l => triple_witt_coordinate_bound p K m r l) hQ
    simpa using h

end ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
