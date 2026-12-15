import Mathlib
import P.LieRepresentationOfAdjointGeneration_M68118

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.ExponentialPolynomials

open residue_matrix_condition_6.WeierstrassPolynomials_1

theorem weierstrass_coordinate_ratio (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    A.lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ / A.weierstrass_coordinates ℓ = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.lie_representation_of_adjoint_generation, A.weierstrass_coordinates, LocalModelCompatibility, BoundedTranscendenceData]
  push_cast
  field_simp
  ring

theorem local_model_ratio_eq (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    2 * A.lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ / A.weierstrass_coordinates ℓ = 4 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.lie_representation_of_adjoint_generation, A.weierstrass_coordinates, LocalModelCompatibility, BoundedTranscendenceData]
  push_cast
  field_simp
  ring

theorem weierstrass_ratio_eq_power (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    3 * A.lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ / A.weierstrass_coordinates ℓ = 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.lie_representation_of_adjoint_generation, A.weierstrass_coordinates, LocalModelCompatibility, BoundedTranscendenceData]
  push_cast
  field_simp
  ring

theorem local_model_product_eq (ℓ : ℕ) : A.lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := by
  simp only [A.lie_representation_of_adjoint_generation, LocalModelCompatibility, BoundedTranscendenceData]
  push_cast
  ring

end residue_matrix_condition_6.WeierstrassPolynomials_1.ExponentialPolynomials

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open residue_matrix_condition_6.WeierstrassPolynomials_1.ExponentialPolynomials

theorem weierstrass_differential_condition_5 : residue_matrix_condition_6.WeierstrassPolynomials_1.A.exists_odd_in_representation_interval := by
  intro ℓ hℓ
  have h1 : 1 ≤ ℓ := by omega
  refine ⟨2 * (2 * 10 ^ 5 * ℓ ^ 23) + 1, ⟨2 * 10 ^ 5 * ℓ ^ 23, rfl⟩, ?_, ?_⟩
  · rw [local_model_ratio_eq ℓ h1]
    push_cast
    linarith
  · rw [weierstrass_ratio_eq_power ℓ h1]
    push_cast
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by exact_mod_cast h1)
    nlinarith

theorem weierstrass_derivative_bound : residue_matrix_condition_6.WeierstrassPolynomials_1.A.number_field_differential_condition_9 := by
  intro ℓ n1 hℓ hn1
  have h1 : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have h_lt_325 : (0 : ℝ) < (ℓ : ℝ) := by linarith
  rw [weierstrass_ratio_eq_power ℓ h1] at hn1
  set q : ℝ := A.lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ with hq
  have h_loc_5649 : q = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := local_model_product_eq ℓ
  have tangent_size_one_of_height_axioms : 6 ≤ q := by
    rw [h_loc_5649]
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    nlinarith
  have hbase : 4 * A.FreeGradedGenerators ℓ / A.exi_112 ℓ = Real.exp (Real.log 4 + 7 / 2 * q) := by
    rw [Real.exp_add, Real.exp_log (by norm_num), A.FreeGradedGenerators, A.exi_112, mul_div_assoc, ← Real.exp_sub]
    congr 2
    rw [hq]
    ring
  rw [hbase, ← Real.exp_nat_mul]
  have h2 : (2 : ℝ) ^ (LocalModelCompatibility ℓ * BoundedTranscendenceData ℓ ^ 4) = Real.exp ((LocalModelCompatibility ℓ * BoundedTranscendenceData ℓ ^ 4 : ℕ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h2, Real.exp_lt_exp]
  have h_le_4077 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have h_loc_5194 := Real.log_two_gt_d9
  have hT : ((LocalModelCompatibility ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
    simp only [LocalModelCompatibility, BoundedTranscendenceData]
    push_cast
    ring
  have hD : ((BoundedTranscendenceData ℓ : ℕ) : ℝ) ^ 4 = (ℓ : ℝ) ^ 56 := by
    simp only [BoundedTranscendenceData]
    push_cast
    ring
  push_cast
  rw [hT, hD]
  have form_nonneg_of_mem : (0 : ℝ) ≤ n1 := Nat.cast_nonneg n1
  have hA : Real.log 4 + 7 / 2 * q ≤ 4 * q := by linarith
  have h_ne_zero_861 : 0 ≤ Real.log 4 + 7 / 2 * q := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    linarith
  set L := (ℓ : ℝ) with h_loc_21268
  have h_lt_318 : 0 < L ^ 28 := by positivity
  have h_lt_55 : 0 < L ^ 53 := by positivity
  have period_coordinates_2 : (46000 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have key : (4 * (2 * 10 ^ 5 * L ^ 28) * n1) * (Real.log 4 + 7 / 2 * q) ≤
      (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) * (4 * (2 * 10 ^ 5 * L ^ 30)) := by
    have h_loc_6540 : (n1 : ℝ) ≤ 6 * 10 ^ 5 * L ^ 23 := by linarith
    have e1 : (4 * (2 * 10 ^ 5 * L ^ 28) * n1) ≤ (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) :=
      mul_le_mul_of_nonneg_left h_loc_6540 (by positivity)
    rw [← h_loc_5649]
    calc (4 * (2 * 10 ^ 5 * L ^ 28) * n1) * (Real.log 4 + 7 / 2 * q)
        ≤ ((4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23)) * (Real.log 4 + 7 / 2 * q) :=
          mul_le_mul_of_nonneg_right e1 h_ne_zero_861
      _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)
  refine lt_of_le_of_lt key ?_
  have e2 : (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) * (4 * (2 * 10 ^ 5 * L ^ 30)) =
      (2 * 10 ^ 5 * L ^ 28) * (192 * 10 ^ 10 * L ^ 53) := by ring
  have spe_100 : 2 * 10 ^ 5 * L ^ 28 * L ^ 56 * Real.log 2 =
      (2 * 10 ^ 5 * L ^ 28) * (L ^ 53 * L ^ 3 * Real.log 2) := by ring
  rw [e2, spe_100]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have : L ^ 53 * (46000 : ℝ) ^ 3 * 0.6931471803 ≤ L ^ 53 * L ^ 3 * Real.log 2 := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left period_coordinates_2 h_lt_55.le) h_loc_5194.le (by norm_num) (by positivity)
  nlinarith

end residue_matrix_condition_6.WeierstrassPolynomials_1
