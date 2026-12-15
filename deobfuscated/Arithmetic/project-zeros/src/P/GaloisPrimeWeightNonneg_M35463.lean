module

public import P.GaloisPrimeWeightEqOneOfPos_M11976

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisIntegers

open com_125 com_125.Field

section h_arg_12654

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

omit [IsGalois ℚ L] in
theorem galois_prime_weight_nonneg (c : L ≃ₐ[ℚ] L) (p : ℕ) : 0 ≤ galois_prime_weight L c p := by
  unfold galois_prime_weight
  split_ifs <;> positivity

omit [IsGalois ℚ L] in
theorem galois_prime_weight_le_one_1 (c : L ≃ₐ[ℚ] L) (p : ℕ) : galois_prime_weight L c p ≤ 1 := by
  unfold galois_prime_weight
  split_ifs
  · rcases finite_or_infinite
        {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L)} with hf | hf
    · apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
      have hinj := Nat.card_le_card_of_injective
        (fun x : {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L) ∧
            IsArithFrobAt ℤ c P} => (⟨x.1, x.2.1⟩ : {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L)}))
        (fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h))
      exact_mod_cast hinj
    · rw [Nat.card_eq_zero_of_infinite (α := {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L)})]
      simp
  · norm_num

end h_arg_12654

theorem eventually_prime_error_lt_div (n C : ℝ) (hn : 1 ≤ n) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 1 ≤ X ∧
    (Real.sqrt (2 * X) + 1) * (Real.log (2 * X) / Real.log 2) * (Real.log (2 * X) * n) +
      C * ((2 * X) ^ (9 / 10 : ℝ) + X ^ (9 / 10 : ℝ)) < X / n := by
  set M := 400 * n + 2 * |C| with hM
  have first_period_eq : 0 ≤ M := by positivity
  refine ⟨max 1 ((2 * M * n + 1) ^ (10 : ℝ)), fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have h_loc_24386 : 0 < X := by linarith
  refine ⟨hX1, ?_⟩
  have hy1 : 1 ≤ 2 * X := by linarith
  have hy0 : 0 < 2 * X := by linarith
  have ha0 : 0 ≤ (2 * X) ^ (1 / 10 : ℝ) := Real.rpow_nonneg hy0.le _
  have analytic_polynomial_condition_of_special_linear : 0 ≤ (2 * X) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hy0.le _
  have exh_100 : Real.log (2 * X) ≤ 10 * (2 * X) ^ (1 / 10 : ℝ) := by
    have := Real.log_le_rpow_div hy0.le (by norm_num : (0 : ℝ) < 1 / 10)
    have e : (2 * X) ^ (1 / 10 : ℝ) / (1 / 10) = 10 * (2 * X) ^ (1 / 10 : ℝ) := by ring
    linarith
  have hle_124 : 0 ≤ Real.log (2 * X) := Real.log_nonneg hy1
  have exc_100 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h_lt_262 : 0 < Real.log 2 := by linarith
  have height_ratio_le : Real.log (2 * X) / Real.log 2 ≤ 20 * (2 * X) ^ (1 / 10 : ℝ) := by
    rw [div_le_iff₀ h_lt_262]
    nlinarith [mul_nonneg (sub_nonneg.2 exc_100) ha0]
  have hsq : Real.sqrt (2 * X) + 1 ≤ 2 * (2 * X) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have := Real.one_le_rpow hy1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have h1 : (Real.sqrt (2 * X) + 1) * (Real.log (2 * X) / Real.log 2) ≤
      (2 * (2 * X) ^ (1 / 2 : ℝ)) * (20 * (2 * X) ^ (1 / 10 : ℝ)) :=
    mul_le_mul hsq height_ratio_le (div_nonneg hle_124 h_lt_262.le) (by positivity)
  have h2 : Real.log (2 * X) * n ≤ 10 * (2 * X) ^ (1 / 10 : ℝ) * n :=
    mul_le_mul_of_nonneg_right exh_100 (by linarith)
  have hR : (Real.sqrt (2 * X) + 1) * (Real.log (2 * X) / Real.log 2) * (Real.log (2 * X) * n) ≤
      (2 * (2 * X) ^ (1 / 2 : ℝ)) * (20 * (2 * X) ^ (1 / 10 : ℝ)) *
        (10 * (2 * X) ^ (1 / 10 : ℝ) * n) :=
    mul_le_mul h1 h2 (mul_nonneg hle_124 (by linarith)) (by positivity)
  have hba : (2 * X) ^ (1 / 2 : ℝ) * (2 * X) ^ (1 / 10 : ℝ) * (2 * X) ^ (1 / 10 : ℝ) =
      (2 * X) ^ (7 / 10 : ℝ) := by
    rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]
    norm_num
  have h_le_6609 : (2 * X) ^ (7 / 10 : ℝ) ≤ (2 * X) ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
  have hR' : (Real.sqrt (2 * X) + 1) * (Real.log (2 * X) / Real.log 2) * (Real.log (2 * X) * n) ≤
      400 * n * (2 * X) ^ (9 / 10 : ℝ) := by
    have e : (2 * (2 * X) ^ (1 / 2 : ℝ)) * (20 * (2 * X) ^ (1 / 10 : ℝ)) *
        (10 * (2 * X) ^ (1 / 10 : ℝ) * n) =
        400 * n * ((2 * X) ^ (1 / 2 : ℝ) * (2 * X) ^ (1 / 10 : ℝ) * (2 * X) ^ (1 / 10 : ℝ)) := by ring
    rw [e, hba] at hR
    nlinarith
  have h_loc_4533 : X ^ (9 / 10 : ℝ) ≤ (2 * X) ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow h_loc_24386.le (by linarith) (by norm_num)
  have h_le_2397 : 0 < X ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos h_loc_24386 _
  have hC : C * ((2 * X) ^ (9 / 10 : ℝ) + X ^ (9 / 10 : ℝ)) ≤ 2 * |C| * (2 * X) ^ (9 / 10 : ℝ) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self C)
      (by positivity : (0 : ℝ) ≤ (2 * X) ^ (9 / 10 : ℝ) + X ^ (9 / 10 : ℝ))
    nlinarith [abs_nonneg C]
  have h_loc_22349 : (2 * X) ^ (9 / 10 : ℝ) ≤ 2 * X ^ (9 / 10 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) h_loc_24386.le]
    have : (2 : ℝ) ^ (9 / 10 : ℝ) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (9 / 10 : ℝ) ≤ 1)
      simpa using this
    exact mul_le_mul_of_nonneg_right this h_le_2397.le
  have h_le_3987 : (Real.sqrt (2 * X) + 1) * (Real.log (2 * X) / Real.log 2) * (Real.log (2 * X) * n) +
      C * ((2 * X) ^ (9 / 10 : ℝ) + X ^ (9 / 10 : ℝ)) ≤ 2 * M * X ^ (9 / 10 : ℝ) := by
    have : (400 * n + 2 * |C|) * (2 * X) ^ (9 / 10 : ℝ) ≤ (400 * n + 2 * |C|) * (2 * X ^ (9 / 10 : ℝ)) :=
      mul_le_mul_of_nonneg_left h_loc_22349 (by positivity)
    rw [hM]
    nlinarith
  have scaled_root_bound : 2 * M * n + 1 ≤ X ^ (1 / 10 : ℝ) := by
    have hle : (2 * M * n + 1) ^ (10 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
    have := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [show (1 / 10 : ℝ) = (10 : ℝ)⁻¹ by norm_num,
      Real.rpow_rpow_inv (by positivity) (by norm_num)] at this
    rwa [show ((10 : ℝ)⁻¹) = 1 / 10 by norm_num] at this
  have hsplit : X = X ^ (1 / 10 : ℝ) * X ^ (9 / 10 : ℝ) := by
    rw [← Real.rpow_add h_loc_24386]
    norm_num
  have hlo_102 : 2 * M * n * X ^ (9 / 10 : ℝ) < X := by
    have := mul_le_mul_of_nonneg_right scaled_root_bound h_le_2397.le
    nlinarith
  have form_nonneg_of_mem : 0 < n := by linarith
  rw [lt_div_iff₀ form_nonneg_of_mem]
  nlinarith

end ExtendedRiemannHypothesis_1.GaloisIntegers
