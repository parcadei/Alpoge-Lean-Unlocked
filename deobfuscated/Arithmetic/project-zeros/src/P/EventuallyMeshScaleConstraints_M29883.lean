module

public import P.GaloisInfinitePlace_M35235

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisIntegers

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eventually_mesh_scale_constraints (a : ℝ) (ha : 0 ≤ a) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (η η' h Z : ℝ) (q₀ K₁ : ℕ) (hh : 0 < h)
    (hη : 0 < η') (hη₁ : η' ≤ 1 / 50), x ^ (-a) ≤ η → η * x ^ (-7 : ℝ) ≤ η' → (K₁ : ℝ) * η' = Real.log x → x ≤ q₀ →
    (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ Z →
    h * x / (Real.exp 1 * (q₀ : ℝ) ^ 2) ≤ (geometric_ball_data x η' h q₀ K₁ hh hη hη₁).β ∧
      (geometric_ball_data x η' h q₀ K₁ hh hη hη₁).β ≤ h * x / (q₀ : ℝ) ^ 2 ∧
      ((geometric_ball_data x η' h q₀ K₁ hh hη hη₁).K : ℝ) ≤ Z ∧
      Real.exp ((geometric_ball_data x η' h q₀ K₁ hh hη hη₁).K * (geometric_ball_data x η' h q₀ K₁ hh hη hη₁).η) ≤ Z := by
  refine ⟨3, ?_⟩
  intro x hx η η' h Z q₀ K₁ hh hη hη₁ h_le_3190 h_arg_14403 hK₁ hxq int_109
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hq3 : (3 : ℝ) ≤ q₀ := le_trans hx hxq
  have tan_101 : (0 : ℝ) < q₀ := by linarith
  have rat_norm_inv_two_le_one : (0 : ℝ) < (q₀ : ℝ) ^ 2 := by positivity
  have h_le_3588 : x ≤ (q₀ : ℝ) ^ 2 := by nlinarith
  set A := Real.log ((q₀ : ℝ) ^ 2 / x) with h_arg_14139
  have hA : 0 ≤ A := Real.log_nonneg ((one_le_div hx0).mpr h_le_3588)
  have h_le_6710 : Real.exp (-A) = x / (q₀ : ℝ) ^ 2 := by
    rw [Real.exp_neg, Real.exp_log (div_pos rat_norm_inv_two_le_one hx0), inv_div]
  have h_loc_22826 : Real.log ((q₀ : ℝ) ^ 2) = A + Real.log x := by
    rw [h_arg_14139, Real.log_div rat_norm_inv_two_le_one.ne' hx0.ne']; ring
  set parity_subring := log_scale_index_1 x η' q₀ with h_arg_1478
  have h_le_5884 : A / η' ≤ (parity_subring : ℝ) := Nat.le_ceil _
  have h_loc_9008 : (parity_subring : ℝ) < A / η' + 1 := Nat.ceil_lt_add_one (div_nonneg hA hη.le)
  have hlo : A ≤ (parity_subring : ℝ) * η' := (div_le_iff₀ hη).mp h_le_5884
  have hhi : (parity_subring : ℝ) * η' < A + η' := by
    have := mul_lt_mul_of_pos_right h_loc_9008 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h_le_3447 : η' ≤ 1 := by linarith
  have hβ : (geometric_ball_data x η' h q₀ K₁ hh hη hη₁).β = h * Real.exp (-((parity_subring : ℝ) * η')) := rfl
  have hK : ((geometric_ball_data x η' h q₀ K₁ hh hη hη₁).K : ℝ) = (parity_subring : ℝ) + K₁ := by
    show ((parity_subring + K₁ : ℕ) : ℝ) = _
    push_cast; ring
  have h_le_3525 : (geometric_ball_data x η' h q₀ K₁ hh hη hη₁).η = η' := rfl
  have hS : ((geometric_ball_data x η' h q₀ K₁ hh hη hη₁).K : ℝ) * η' ≤ Real.log ((q₀ : ℝ) ^ 2) + 1 := by
    rw [hK, add_mul, hK₁, h_loc_22826]; linarith
  have h_loc_3603 : Real.log ((q₀ : ℝ) ^ 2) + 1 ≤ (q₀ : ℝ) ^ 2 := by
    have := Real.log_le_sub_one_of_pos rat_norm_inv_two_le_one; linarith
  have h_loc_2841 : 1 ≤ x ^ (a + 7) * η' := by
    have ten_101 : x ^ (a + 7) * (x ^ (-a) * x ^ (-7 : ℝ)) = 1 := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      have : a + 7 + (-a + -7) = 0 := by ring
      rw [this, Real.rpow_zero]
    have h1 : x ^ (-a) * x ^ (-7 : ℝ) ≤ η * x ^ (-7 : ℝ) :=
      mul_le_mul_of_nonneg_right h_le_3190 (Real.rpow_nonneg hx0.le _)
    have h2 : x ^ (-a) * x ^ (-7 : ℝ) ≤ η' := le_trans h1 h_arg_14403
    calc (1 : ℝ) = x ^ (a + 7) * (x ^ (-a) * x ^ (-7 : ℝ)) := ten_101.symm
      _ ≤ x ^ (a + 7) * η' := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx0.le _)
  have h_lt_1113 : x ^ (a + 7) ≤ x ^ (4 * (a + 30)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hxpos : 0 ≤ x ^ (a + 7) := Real.rpow_nonneg hx0.le _
  have h_le_4468 : 1 ≤ x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have h_ne_zero_646 : (q₀ : ℝ) ^ 2 * 3 ≤ (q₀ : ℝ) ^ 10 := by
    have h_loc_9582 : (3 : ℝ) ≤ (q₀ : ℝ) ^ 8 := by
      calc (3 : ℝ) ≤ q₀ := hq3
        _ = (q₀ : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (q₀ : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (q₀ : ℝ) ^ 2 * 3 ≤ (q₀ : ℝ) ^ 2 * (q₀ : ℝ) ^ 8 := mul_le_mul_of_nonneg_left h_loc_9582 rat_norm_inv_two_le_one.le
      _ = (q₀ : ℝ) ^ 10 := by ring
  have h_loc_23255 : (q₀ : ℝ) ^ 10 ≤ Z := le_trans (le_mul_of_one_le_right (by positivity) h_le_4468) int_109
  have h_loc_4200 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    rw [hβ]
    have hle : -(A + 1) ≤ -((parity_subring : ℝ) * η') := by linarith
    have : Real.exp (-(A + 1)) = x / (q₀ : ℝ) ^ 2 / Real.exp 1 := by
      rw [neg_add, Real.exp_add, h_le_6710, Real.exp_neg, div_eq_mul_inv]
      ring
    calc h * x / (Real.exp 1 * (q₀ : ℝ) ^ 2) = h * Real.exp (-(A + 1)) := by
          rw [this]; field_simp
      _ ≤ h * Real.exp (-((parity_subring : ℝ) * η')) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hh.le
  ·
    rw [hβ]
    have hle : -((parity_subring : ℝ) * η') ≤ -A := by linarith
    calc h * Real.exp (-((parity_subring : ℝ) * η')) ≤ h * Real.exp (-A) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hh.le
      _ = h * x / (q₀ : ℝ) ^ 2 := by rw [h_le_6710]; ring
  ·
    have hK0 : (0 : ℝ) ≤ ((geometric_ball_data x η' h q₀ K₁ hh hη hη₁).K : ℝ) := Nat.cast_nonneg _
    calc ((geometric_ball_data x η' h q₀ K₁ hh hη hη₁).K : ℝ)
        ≤ ((geometric_ball_data x η' h q₀ K₁ hh hη hη₁).K : ℝ) * (x ^ (a + 7) * η') :=
          le_mul_of_one_le_right hK0 h_loc_2841
      _ = (((geometric_ball_data x η' h q₀ K₁ hh hη hη₁).K : ℝ) * η') * x ^ (a + 7) := by ring
      _ ≤ (q₀ : ℝ) ^ 2 * x ^ (a + 7) :=
          mul_le_mul_of_nonneg_right (le_trans hS h_loc_3603) hxpos
      _ ≤ (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) := by
          apply mul_le_mul (by nlinarith) h_lt_1113 hxpos (by positivity)
      _ ≤ Z := int_109
  ·
    rw [h_le_3525]
    calc Real.exp (((geometric_ball_data x η' h q₀ K₁ hh hη hη₁).K : ℝ) * η')
        ≤ Real.exp (Real.log ((q₀ : ℝ) ^ 2) + 1) := Real.exp_le_exp.mpr hS
      _ = (q₀ : ℝ) ^ 2 * Real.exp 1 := by rw [Real.exp_add, Real.exp_log rat_norm_inv_two_le_one]
      _ ≤ (q₀ : ℝ) ^ 2 * 3 := mul_le_mul_of_nonneg_left h_loc_4200 rat_norm_inv_two_le_one.le
      _ ≤ (q₀ : ℝ) ^ 10 := h_ne_zero_646
      _ ≤ Z := h_loc_23255

end ExtendedRiemannHypothesis_1.GaloisIntegers
