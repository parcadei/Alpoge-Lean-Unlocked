module
public import P.IsDedekindBound_M41487

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open Polynomial AbcStatement_1

theorem root_height_le_log_coeff_sum : dedekind_uniformity := by
  intro F L _ _ _ _ _ P n b ρ hP hn hb hρ
  set Q := P * C P.leadingCoeff⁻¹ with hQ
  have hmonic : Q.Monic := monic_mul_leadingCoeff_inv hP
  have scaled_root_bound : aeval ρ Q = 0 := by rw [hQ, map_mul, hρ, zero_mul]
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := (ht_nonneg_of_number_field _).trans (hb 0)
  have hcoeff (i : ℕ) : ht (Q.coeff i) ≤ 2 * b := by
    rw [hQ, coeff_mul_C]
    calc ht (P.coeff i * P.leadingCoeff⁻¹) ≤ ht (P.coeff i) + ht P.leadingCoeff⁻¹ := height_mul_le_2 _ _
      _ ≤ b + b := by rw [height_axioms_inv]; exact add_le_add (hb i) (hb _)
      _ = 2 * b := by ring
  have hsum : polynomial_height Q ≤ (n + 1) * (2 * b) := by
    calc polynomial_height Q ≤ ∑ _i ∈ Finset.range (Q.natDegree + 1), 2 * b :=
          Finset.sum_le_sum fun i _ ↦ hcoeff i
      _ = (Q.natDegree + 1) * (2 * b) := by simp
      _ ≤ (n + 1) * (2 * b) := by
          gcongr
          rw [hQ, natDegree_mul_leadingCoeff_inv _ hP]
          exact_mod_cast hn
  have exh_100 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  calc ht ρ ≤ polynomial_height Q + Real.log 2 := height_le_of_monic_root hmonic scaled_root_bound
    _ ≤ 2 * (n + 1) * b + 1 := by linarith

end Corollaries_1.NumberFieldPolynomials_4
