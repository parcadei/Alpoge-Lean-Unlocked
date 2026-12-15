module

public import P.MinpolyEqOfMonicIrreducible_M26907

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.IntegralGaloisExtension

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}

theorem exists_threshold_for_galois_error (β₀ A a : ℝ) (K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 c : ℕ) (B C : ℝ) : ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
      2 * |C| * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (GeneratedFunctionAlgebra.sc.n : ℝ) ^ 2 * (((GeneratedFunctionAlgebra.K + 2 : ℕ) : ℝ) + 1) *
          Real.log R.q₀ * Real.exp (-(Real.log R.q₀ - Real.log GeneratedFunctionAlgebra.x) / 10) ≤
        1 / (3 * Real.sqrt GeneratedFunctionAlgebra.x) := by
  have key : ∀ (F E x P e n K l : ℝ), 0 ≤ F → 0 ≤ E → 1 ≤ x → 48 * F * (1 + E) ≤ x → 1 ≤ P → 0 ≤ e →
      P * e * x ^ 9 ≤ 1 → 0 ≤ n → n ≤ 2 * x → 0 ≤ K → K ≤ 4 * x * P → 0 ≤ l → l ≤ (1 + E) * x →
      F * n ^ 2 * K * l * e ≤ 1 / (3 * Real.sqrt x) := by
    intro F E x P e n K l hF hE hx hxF hP he0 he form_nonneg_of_mem hn hK0 hK hlo_200 hl
    have hx0 : 0 ≤ x := by linarith
    have hPe : 0 ≤ P * e := mul_nonneg (by linarith) he0
    have hn2 : n ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ form_nonneg_of_mem hn 2
    have h1 : F * n ^ 2 * K * l * e ≤ F * (2 * x) ^ 2 * (4 * x * P) * ((1 + E) * x) * e := by
      apply mul_le_mul_of_nonneg_right _ he0
      apply mul_le_mul _ hl hlo_200 (by positivity)
      apply mul_le_mul (mul_le_mul_of_nonneg_left hn2 hF) hK hK0 (by positivity)
    have hsq : Real.sqrt x ≤ x := by
      calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = x := Real.sqrt_sq hx0
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have h_lt_710 : 0 < 3 * Real.sqrt x := by
      have : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
      linarith
    refine le_trans h1 ?_
    rw [le_div_iff₀ h_lt_710]
    calc F * (2 * x) ^ 2 * (4 * x * P) * ((1 + E) * x) * e * (3 * Real.sqrt x)
        = (48 * F * (1 + E)) * Real.sqrt x * x ^ 4 * (P * e) := by ring
      _ ≤ x * x * x ^ 4 * (P * e) := by
        apply mul_le_mul_of_nonneg_right _ hPe
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul hxF hsq hs0 hx0
      _ = x ^ 6 * (P * e) := by ring
      _ ≤ x ^ 9 * (P * e) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx (by norm_num)) hPe
      _ = P * e * x ^ 9 := by ring
      _ ≤ 1 := he
  refine ⟨max 2 (48 * (2 * |C| * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2) *
    (1 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)))), ?_⟩
  intro GeneratedFunctionAlgebra R hx
  have hx2 : 2 ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_left _ _) hx
  have h_loc_19113 := le_trans (le_max_right _ _) hx
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  have hx1 : 1 ≤ GeneratedFunctionAlgebra.x := by linarith
  have ha := R.parameter_nonneg
  have h_mem_1800 : (1 : ℝ) ≤ cH := by exact_mod_cast R.one_le_height_constant
  have exc_101 : 0 ≤ Real.log GeneratedFunctionAlgebra.x := Real.log_nonneg hx1
  have htx : Real.log GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hE : 0 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) :=
    add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by linarith)
  have h_lt_117 : 0 < GeneratedFunctionAlgebra.x ^ a := Real.rpow_pos_of_pos hx0 a
  have hP1 : 1 ≤ GeneratedFunctionAlgebra.x ^ a := Real.one_le_rpow hx1 ha
  have hη := GeneratedFunctionAlgebra.log_bound_6
  rw [Real.rpow_neg hx0.le] at hη
  have h_loc_12435 : (GeneratedFunctionAlgebra.K : ℝ) * (GeneratedFunctionAlgebra.x ^ a)⁻¹ ≤ Real.log GeneratedFunctionAlgebra.x := by
    rw [← GeneratedFunctionAlgebra.canonical_order_change_frame]; exact mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg _)
  have h_le_1872 : (GeneratedFunctionAlgebra.K : ℝ) ≤ Real.log GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ a := by
    rwa [← div_eq_mul_inv, div_le_iff₀ h_lt_117] at h_loc_12435
  have hK : (((GeneratedFunctionAlgebra.K + 2 : ℕ) : ℝ) + 1) ≤ 4 * GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ a := by
    push_cast
    have h1 : Real.log GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ a ≤ GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ a := mul_le_mul_of_nonneg_right htx h_lt_117.le
    have h2 : GeneratedFunctionAlgebra.x ^ a ≤ GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ a := le_mul_of_one_le_left h_lt_117.le hx1
    linarith
  have hn : (GeneratedFunctionAlgebra.sc.n : ℝ) ≤ 2 * GeneratedFunctionAlgebra.x := by
    rw [GeneratedFunctionAlgebra.exists_normal_closure_valuations.n_eq]
    have := Nat.ceil_lt_add_one hx0.le
    linarith
  have h_lt_1326 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.base_prime.pos
  have hlo_200 : 0 ≤ Real.log R.q₀ := Real.log_nonneg (by exact_mod_cast R.base_prime.one_lt.le)
  have hei_109 : ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log GeneratedFunctionAlgebra.x ≤ Real.log R.q₀ := by
    rw [← Real.log_rpow hx0]
    exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) R.generator_pow_le_threshold
  have height_linear_forms_le : Real.log R.q₀ ≤ Real.log 2 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log GeneratedFunctionAlgebra.x := by
    rw [← Real.log_rpow hx0, ← Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne']
    exact Real.log_le_log h_lt_1326 R.modulus_le_two_mul_pow
  have h_loc_5194 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hl : Real.log R.q₀ ≤ (1 + ((a + 12) * (cH : ℝ) + 10 * (a + 8))) * GeneratedFunctionAlgebra.x := by
    nlinarith [mul_le_mul_of_nonneg_left htx hE]
  have he : GeneratedFunctionAlgebra.x ^ a * Real.exp (-(Real.log R.q₀ - Real.log GeneratedFunctionAlgebra.x) / 10) * GeneratedFunctionAlgebra.x ^ 9 ≤ 1 := by
    have h_loc_102 : GeneratedFunctionAlgebra.x ^ 9 = Real.exp (9 * Real.log GeneratedFunctionAlgebra.x) := by
      rw [show (9 : ℝ) * Real.log GeneratedFunctionAlgebra.x = ((9 : ℕ) : ℝ) * Real.log GeneratedFunctionAlgebra.x by norm_num, Real.exp_nat_mul,
        Real.exp_log hx0]
    rw [h_loc_102, Real.rpow_def_of_pos hx0, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ a + 12) (by linarith : (0 : ℝ) ≤ (cH : ℝ) - 1)) exc_101,
      mul_nonneg ha exc_101]
  exact key _ _ _ _ _ _ _ _ (by positivity) hE hx1 h_loc_19113 hP1 (Real.exp_pos _).le he (Nat.cast_nonneg _) hn
    (by positivity) hK hlo_200 hl

end ExtendedRiemannHypothesis_1.IntegralGaloisExtension
