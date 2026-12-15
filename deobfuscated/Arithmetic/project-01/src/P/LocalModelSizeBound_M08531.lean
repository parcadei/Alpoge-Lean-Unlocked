import Mathlib
import P.LieRepresentationOfAdjointGeneration_M68118
import P.WeierstrassRatioEqPower_M74862
import P.ExistsComplexAbsoluteValue_M73401
import P.NumberFieldDifferentialConditionHolds_M49429
import P.PrimeQuotientSubstitutionRelations_M23739

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.ExponentialPolynomials

open residue_matrix_condition_6.WeierstrassPolynomials_1

theorem le_exp_of_polynomial_bound (ℓ : ℕ) (hℓ : 46000 ≤ ℓ) (x : ℝ) (hx : x ≤ 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23) :
    x ≤ Real.exp (A.lie_representation_of_adjoint_generation ℓ) := by
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have h0 : (0 : ℝ) ≤ (ℓ : ℝ) := by linarith
  have h := Real.pow_div_factorial_le_exp (A.lie_representation_of_adjoint_generation ℓ) (by unfold A.lie_representation_of_adjoint_generation; positivity) 20
  have hf : ((Nat.factorial 20 : ℕ) : ℝ) = 2432902008176640000 := by
    norm_num [Nat.factorial]
  rw [hf, A.lie_representation_of_adjoint_generation] at h
  have h_loc_7572 : (46000 : ℝ) ^ 17 ≤ (ℓ : ℝ) ^ 17 := pow_le_pow_left₀ (by norm_num) hL 17
  have h23 : 0 ≤ (ℓ : ℝ) ^ 23 := by positivity
  have e : ((ℓ : ℝ) ^ 2) ^ 20 = (ℓ : ℝ) ^ 23 * (ℓ : ℝ) ^ 17 := by ring
  rw [e] at h
  have : 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23 ≤ (ℓ : ℝ) ^ 23 * (ℓ : ℝ) ^ 17 / 2432902008176640000 := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left h_loc_7572 h23
    nlinarith
  unfold A.lie_representation_of_adjoint_generation
  linarith

theorem local_model_size_bound (ℓ n1 : ℕ) (hℓ : 46000 ≤ ℓ) (hlo : 2 * A.lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ / A.weierstrass_coordinates ℓ ≤ n1)
    (hhi : (n1 : ℝ) ≤ 3 * A.lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ / A.weierstrass_coordinates ℓ) :
    5 * ((2 * LocalModelCompatibility ℓ : ℕ) : ℝ) * (24 * n1 * A.exi_112 ℓ + 12 * (A.FreeGradedGenerators ℓ + n1 * A.exi_112 ℓ *
      Real.exp (Real.pi * n1 * A.weierstrass_coordinates ℓ)) / Real.sinh (Real.pi * n1 * A.weierstrass_coordinates ℓ)) +
      4 * A.FreeGradedGenerators ℓ * A.commute_or_bounded_common_multiple ℓ ^ (2 * LocalModelCompatibility ℓ) ≤ Real.exp (-(14 / 10 * A.lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ)) := by
  have h_le_7570 : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  rw [weierstrass_ratio_eq_power ℓ h_le_7570] at hhi
  have hY : 0 < A.weierstrass_coordinates ℓ := by unfold A.weierstrass_coordinates; positivity
  set q := A.lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ with hq
  have h_loc_5649 : q = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := local_model_product_eq ℓ
  have tan_101 : 0 ≤ q := by rw [h_loc_5649]; positivity
  have h_le_3675 : 2 * q ≤ n1 * A.weierstrass_coordinates ℓ := by
    have := (div_le_iff₀ hY).mp hlo
    rw [hq]; linarith
  set x := Real.pi * n1 * A.weierstrass_coordinates ℓ with hx
  have hx2 : 2 * Real.pi * q ≤ x := by
    rw [hx, mul_assoc]
    nlinarith [Real.pi_pos]
  have tangent_size_one_of_height_axioms : 1 ≤ q := by
    rw [h_loc_5649]
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    nlinarith
  have hx1 : 1 ≤ x := by nlinarith [Real.pi_gt_three]
  have hex : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hS : Real.exp x / 4 ≤ Real.sinh x := by
    rw [Real.sinh_eq]
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hS0 : 0 < Real.sinh x := by linarith [Real.exp_pos x]
  have form_nonneg_of_mem : (0 : ℝ) ≤ n1 := Nat.cast_nonneg n1
  have hε : A.exi_112 ℓ = Real.exp (-(3 * q)) := by rw [A.exi_112, hq]; ring_nf
  have h_le_2281 : A.FreeGradedGenerators ℓ * Real.exp (-x) ≤ Real.exp (-(3 * q)) := by
    rw [A.FreeGradedGenerators, ← Real.exp_add, Real.exp_le_exp, ← hq]
    nlinarith [Real.pi_gt_three]
  have number_field_polynomial_4 : 24 * n1 * A.exi_112 ℓ + 12 * (A.FreeGradedGenerators ℓ + n1 * A.exi_112 ℓ * Real.exp x) / Real.sinh x ≤
      (72 * n1 + 48) * Real.exp (-(3 * q)) := by
    have hinv : 1 / Real.sinh x ≤ 4 * Real.exp (-x) := by
      rw [div_le_iff₀ hS0, Real.exp_neg]
      have : Real.exp x * (Real.exp x)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos x).ne'
      nlinarith [Real.exp_pos x, inv_pos.mpr (Real.exp_pos x)]
    have hnum : 0 ≤ 12 * (A.FreeGradedGenerators ℓ + n1 * A.exi_112 ℓ * Real.exp x) := by
      have : 0 < A.FreeGradedGenerators ℓ := Real.exp_pos _
      have : 0 < A.exi_112 ℓ := Real.exp_pos _
      positivity
    have h1 : 12 * (A.FreeGradedGenerators ℓ + n1 * A.exi_112 ℓ * Real.exp x) / Real.sinh x ≤
        12 * (A.FreeGradedGenerators ℓ + n1 * A.exi_112 ℓ * Real.exp x) * (4 * Real.exp (-x)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv hnum
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have e : 12 * (A.FreeGradedGenerators ℓ + n1 * A.exi_112 ℓ * Real.exp x) * (4 * Real.exp (-x)) =
        48 * (A.FreeGradedGenerators ℓ * Real.exp (-x)) + 48 * n1 * A.exi_112 ℓ * (Real.exp x * Real.exp (-x)) := by ring
    rw [e, h2] at h1
    rw [hε] at h1 ⊢
    nlinarith [Real.exp_pos (-(3 * q))]
  have hMr : A.FreeGradedGenerators ℓ * A.commute_or_bounded_common_multiple ℓ ^ (2 * LocalModelCompatibility ℓ) = Real.exp (-(15 / 10 * q)) := by
    rw [A.FreeGradedGenerators, A.commute_or_bounded_common_multiple, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [hq]
    push_cast
    ring
  set X := Real.exp (-(14 / 10 * A.lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ)) with hX
  have h_loc_24386 : 0 < X := Real.exp_pos _
  have spe_100 : Real.exp (-(3 * q)) = X * Real.exp (-(16 / 10 * q)) := by
    rw [hX, ← Real.exp_add]; congr 1; rw [hq]; ring
  have h_loc_2938 : Real.exp (-(15 / 10 * q)) = X * Real.exp (-(1 / 10 * q)) := by
    rw [hX, ← Real.exp_add]; congr 1; rw [hq]; ring
  have hT : ((LocalModelCompatibility ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
    simp only [LocalModelCompatibility, BoundedTranscendenceData]; push_cast; ring
  have s1 : Real.exp (-(1 / 10 * q)) ≤ 1 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (1 / 10 * q)
    rw [h_loc_5649] at this ⊢
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    norm_num
    nlinarith
  have s2 : 10 * ((LocalModelCompatibility ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q)) ≤ 1 / 2 := by
    have rat_norm_inv_two_le_one := Real.quadratic_le_exp_of_nonneg tan_101
    have h_le_451 : Real.exp q ≤ Real.exp (16 / 10 * q) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have exists_mvpolynomial_of_bivariate : 10 * ((LocalModelCompatibility ℓ : ℕ) : ℝ) * (72 * n1 + 48) ≤ 1 / 2 * (q ^ 2 / 2) := by
      rw [hT, h_loc_5649]
      have h23 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by linarith)
      have hn : 72 * (n1 : ℝ) + 48 ≤ 43200048 * (ℓ : ℝ) ^ 23 := by nlinarith
      have h_loc_102 : (46000 : ℝ) ^ 9 ≤ (ℓ : ℝ) ^ 9 := pow_le_pow_left₀ (by norm_num) hL 9
      have h_loc_20446 : 0 ≤ (ℓ : ℝ) ^ 28 := by positivity
      have h_le_8005 : 0 ≤ (ℓ : ℝ) ^ 51 := by positivity
      calc 10 * (2 * 10 ^ 5 * (ℓ : ℝ) ^ 28) * (72 * n1 + 48)
          ≤ 10 * (2 * 10 ^ 5 * (ℓ : ℝ) ^ 28) * (43200048 * (ℓ : ℝ) ^ 23) :=
            mul_le_mul_of_nonneg_left hn (by positivity)
        _ = 86400096 * 10 ^ 6 * (ℓ : ℝ) ^ 51 := by ring
        _ ≤ 10 ^ 10 * 46000 ^ 9 * (ℓ : ℝ) ^ 51 :=
            mul_le_mul_of_nonneg_right (by norm_num) h_le_8005
        _ = 10 ^ 10 * ((ℓ : ℝ) ^ 51 * 46000 ^ 9) := by ring
        _ ≤ 10 ^ 10 * ((ℓ : ℝ) ^ 51 * (ℓ : ℝ) ^ 9) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_loc_102 h_le_8005) (by norm_num)
        _ = 1 / 2 * ((2 * 10 ^ 5 * (ℓ : ℝ) ^ 30) ^ 2 / 2) := by ring
    linarith
  have h_loc_13634 : ((2 * LocalModelCompatibility ℓ : ℕ) : ℝ) = 2 * ((LocalModelCompatibility ℓ : ℕ) : ℝ) := by push_cast; ring
  rw [h_loc_13634, mul_assoc 4, hMr, h_loc_2938]
  have h_loc_18580 : 0 ≤ ((LocalModelCompatibility ℓ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlhs : 5 * (2 * ((LocalModelCompatibility ℓ : ℕ) : ℝ)) *
      (24 * n1 * A.exi_112 ℓ + 12 * (A.FreeGradedGenerators ℓ + n1 * A.exi_112 ℓ * Real.exp x) / Real.sinh x) ≤
      X * (10 * ((LocalModelCompatibility ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) := by
    calc 5 * (2 * ((LocalModelCompatibility ℓ : ℕ) : ℝ)) *
          (24 * n1 * A.exi_112 ℓ + 12 * (A.FreeGradedGenerators ℓ + n1 * A.exi_112 ℓ * Real.exp x) / Real.sinh x)
        ≤ 5 * (2 * ((LocalModelCompatibility ℓ : ℕ) : ℝ)) * ((72 * n1 + 48) * Real.exp (-(3 * q))) :=
          mul_le_mul_of_nonneg_left number_field_polynomial_4 (by positivity)
      _ = X * (10 * ((LocalModelCompatibility ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) := by
          rw [spe_100]; ring
  have : X * (10 * ((LocalModelCompatibility ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) +
      4 * (X * Real.exp (-(1 / 10 * q))) ≤ X := by
    have a := mul_le_mul_of_nonneg_left s2 h_loc_24386.le
    have b := mul_le_mul_of_nonneg_left s1 h_loc_24386.le
    linarith
  linarith

theorem arithmetic_polynomial_bound_of_differential (h1s : A.number_field_differential_condition_15) (h_prime_12 : A.arithmetic_derivative_bound) (h3f : A.periodic_strip_evaluation_bounds) : A.four_variable_eval_exp_decay := by
  intro l Λ ℓ K1 _ _ ι l1 r H n1 hodd hlo hhi F exists_weighted_homogeneous_monic_relation h_loc_16179 hg t s ht hs
  have hℓ := H.large_degree
  have h_le_7570 : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  obtain ⟨hdt, hds, hper, noe_100⟩ := h3f l Λ ℓ K1 ι l1 r H F exists_weighted_homogeneous_monic_relation h_loc_16179
  have h_le_6454 : 1 ≤ A.weierstrass_coordinates ℓ := by
    unfold A.weierstrass_coordinates
    exact one_le_pow₀ (by linarith)
  have h_loc_22453 := hlo
  rw [local_model_ratio_eq ℓ h_le_7570] at h_loc_22453
  have h_loc_4268 := hhi
  rw [weierstrass_ratio_eq_power ℓ h_le_7570] at h_loc_4268
  have hn1 : (1 : ℝ) ≤ n1 := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by linarith)
    nlinarith
  have h_loc_18984 : 1 / (n1 : ℝ) ≤ A.weierstrass_coordinates ℓ := by
    have : 1 / (n1 : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn1
    linarith
  have h_lt_1281 : 0 < A.commute_or_bounded_common_multiple ℓ := Real.exp_pos _
  have h_loc_5812 : A.commute_or_bounded_common_multiple ℓ ≤ 1 / (n1 : ℝ) := by
    have h := le_exp_of_polynomial_bound ℓ hℓ n1 h_loc_4268
    rw [A.commute_or_bounded_common_multiple, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) h
  have hrr1 : A.commute_or_bounded_common_multiple ℓ ≤ 1 / 2 := by
    rw [A.commute_or_bounded_common_multiple]
    have hr1 : 1 ≤ A.lie_representation_of_adjoint_generation ℓ := by
      unfold A.lie_representation_of_adjoint_generation
      exact one_le_pow₀ (by linarith)
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h3 : Real.exp (-A.lie_representation_of_adjoint_generation ℓ) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h4 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num
      exact h2
    linarith
  have hε0 : 0 ≤ A.exi_112 ℓ := (Real.exp_pos _).le
  have hx0 : 0 < Real.pi * n1 * A.weierstrass_coordinates ℓ := by
    have := Real.pi_pos
    positivity
  have number_field_polynomial_4 : 0 ≤ 24 * n1 * A.exi_112 ℓ + 12 * (A.FreeGradedGenerators ℓ + n1 * A.exi_112 ℓ *
      Real.exp (Real.pi * n1 * A.weierstrass_coordinates ℓ)) / Real.sinh (Real.pi * n1 * A.weierstrass_coordinates ℓ) := by
    have hS := Real.sinh_pos_iff.mpr hx0
    have hM : 0 < A.FreeGradedGenerators ℓ := Real.exp_pos _
    apply add_nonneg (by positivity)
    apply div_nonneg _ hS.le
    positivity
  have rational_function_derivation_identity : ∀ k : ℕ, k < 2 * LocalModelCompatibility ℓ → ∀ t' : ℂ, |t'.im| ≤ 1 / (n1 : ℝ) →
      ‖A.eval_four_variable_polynomial Λ ℓ F t' ((A.commute_or_bounded_common_multiple ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
        ((2 * LocalModelCompatibility ℓ : ℕ) : ℂ)))‖ ≤
      24 * n1 * A.exi_112 ℓ + 12 * (A.FreeGradedGenerators ℓ + n1 * A.exi_112 ℓ * Real.exp (Real.pi * n1 * A.weierstrass_coordinates ℓ)) /
        Real.sinh (Real.pi * n1 * A.weierstrass_coordinates ℓ) := by
    intro k hk t' ht'
    have hsk := norm_scaled_root_of_unity_le_one_1 ℓ (2 * LocalModelCompatibility ℓ) k
    exact h1s (fun t => A.eval_four_variable_polynomial Λ ℓ F t ((A.commute_or_bounded_common_multiple ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) *
      Complex.I * (k : ℂ) / ((2 * LocalModelCompatibility ℓ : ℕ) : ℂ)))) (A.weierstrass_coordinates ℓ) (A.FreeGradedGenerators ℓ) (A.exi_112 ℓ) n1 hodd h_loc_18984 hε0
      (hdt _ hsk) (fun t _ => hper t _) (fun t ht => noe_100 t _ ht hsk)
      (fun j hj => hg j hj k hk) t' ht'
  have h_le_5640 : |t.im| ≤ 1 / (n1 : ℝ) := (Complex.abs_im_le_norm t).trans (ht.trans h_loc_5812)
  have htY : |t.im| ≤ A.weierstrass_coordinates ℓ := h_le_5640.trans h_loc_18984
  have adj_101 : 0 < 2 * LocalModelCompatibility ℓ := by unfold LocalModelCompatibility BoundedTranscendenceData; positivity
  have rat_func_derivation_identity := h_prime_12 (fun s => A.eval_four_variable_polynomial Λ ℓ F t s) (A.FreeGradedGenerators ℓ) _ (A.commute_or_bounded_common_multiple ℓ) (2 * LocalModelCompatibility ℓ) adj_101 h_lt_1281 hrr1 number_field_polynomial_4
    (hds t htY) (fun s hs => noe_100 t s htY hs) (fun j hj => rational_function_derivation_identity j hj t h_le_5640) s hs
  exact rat_func_derivation_identity.trans (local_model_size_bound ℓ n1 hℓ hlo hhi)

theorem arithmetic_polynomial_bound_1 (h3f : A.periodic_strip_evaluation_bounds) : A.four_variable_eval_exp_decay :=
  arithmetic_polynomial_bound_of_differential residue_matrix_condition_6.WeierstrassPolynomials_1.number_field_differential_condition_holds_3 residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_complex_differential_condition h3f

end residue_matrix_condition_6.WeierstrassPolynomials_1.ExponentialPolynomials
