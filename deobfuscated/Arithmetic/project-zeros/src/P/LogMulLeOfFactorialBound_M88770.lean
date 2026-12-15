module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.SevenLeScale_M02033

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.IntegralGaloisExtension

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem succ_mul_le_pow_six {x : ℝ} (hx : 2 ≤ x) : (x + 1) * x ≤ x ^ 6 := by
  have h4 : (2 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
  have abv_100 : x ^ 6 = x ^ 4 * x ^ 2 := by ring
  nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg x)]

theorem log_mul_le_of_factorial_bound (β₀ A a : ℝ) (K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 c : ℕ) (B : ℝ) : ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
      3 * Real.log GeneratedFunctionAlgebra.sc.lo + Real.log Q + GeneratedFunctionAlgebra.sc.n * R.exists_integral_tuple_of_valuation_bound * (((GeneratedFunctionAlgebra.K + 2 : ℕ) : ℝ) + 4) ≤
        Real.log GeneratedFunctionAlgebra.x ^ 2 := by
  refine ⟨max 2 (Real.exp (3 * |B| + Real.log K₀ + 1)), ?_⟩
  intro GeneratedFunctionAlgebra R hx
  have hx2 : (2 : ℝ) ≤ GeneratedFunctionAlgebra.x := (le_max_left _ _).trans hx
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  have hl : 3 * |B| + Real.log K₀ + 1 ≤ Real.log GeneratedFunctionAlgebra.x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact (le_max_right _ _).trans hx
  have hK₀ : 0 ≤ Real.log (K₀ : ℝ) := Real.log_natCast_nonneg K₀
  have hB : 0 ≤ |B| := abs_nonneg B
  have level_ne_one : 1 ≤ Real.log GeneratedFunctionAlgebra.x := by linarith
  have hs := GeneratedFunctionAlgebra.exists_normal_closure_valuations
  have hT : (100 : ℝ) ≤ GeneratedFunctionAlgebra.sc.T := GeneratedFunctionAlgebra.sc.hundred_le_thirtieth_power
  have hh : 1 ≤ GeneratedFunctionAlgebra.h := by
    have : (1 : ℝ) ≤ GeneratedFunctionAlgebra.sc.T ^ c := one_le_pow₀ (by linarith)
    linarith [hs.scale_pow_le_2]
  have h_le_1780 : 1 ≤ GeneratedFunctionAlgebra.sc.lo := by
    have : (1 : ℝ) ≤ (GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.sc.T) ^ c := one_le_pow₀ (by nlinarith)
    linarith [hs.lower_scale_ge]
  have hlo : Real.log GeneratedFunctionAlgebra.sc.lo ≤ |B| * Real.log GeneratedFunctionAlgebra.x :=
    calc Real.log GeneratedFunctionAlgebra.sc.lo ≤ Real.log GeneratedFunctionAlgebra.sc.Y := Real.log_le_log (by linarith) GeneratedFunctionAlgebra.sc.lower_scale_le_height
      _ ≤ B * Real.log GeneratedFunctionAlgebra.x := hs.log_scale_le_3
      _ ≤ |B| * Real.log GeneratedFunctionAlgebra.x := mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
  have hQ : Real.log (Q : ℝ) ≤ Real.log (K₀ : ℝ) := by
    have h5 : (5 : ℝ) ≤ Q := by exact_mod_cast R.five_le_q
    exact Real.log_le_log (by linarith) (by exact_mod_cast R.q_le_initial_bound)
  have hη : 0 < GeneratedFunctionAlgebra.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) GeneratedFunctionAlgebra.log_bound_6
  have h_lt_1042 : 0 ≤ R.exists_integral_tuple_of_valuation_bound := div_nonneg hη.le (Nat.cast_nonneg _)
  have h_cont_47 : R.exists_integral_tuple_of_valuation_bound ≤ GeneratedFunctionAlgebra.η * (GeneratedFunctionAlgebra.x ^ 6)⁻¹ := by
    have h := R.eta_div_le
    rw [Real.rpow_neg hx0.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hn : (GeneratedFunctionAlgebra.sc.n : ℝ) ≤ GeneratedFunctionAlgebra.x + 1 := by
    rw [hs.n_eq]
    exact (Nat.ceil_lt_add_one hx0.le).le
  have h_loc_12435 : (GeneratedFunctionAlgebra.K : ℝ) * GeneratedFunctionAlgebra.η = Real.log GeneratedFunctionAlgebra.x := GeneratedFunctionAlgebra.canonical_order_change_frame
  have h_le_7144 : GeneratedFunctionAlgebra.η ≤ 1 / 50 := GeneratedFunctionAlgebra.scale_eq_4
  have h_le_2389 : 0 < GeneratedFunctionAlgebra.x ^ 6 := by positivity
  have exh_100 : Real.log GeneratedFunctionAlgebra.x + 1 ≤ GeneratedFunctionAlgebra.x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have h3 : (GeneratedFunctionAlgebra.sc.n : ℝ) * R.exists_integral_tuple_of_valuation_bound * (((GeneratedFunctionAlgebra.K + 2 : ℕ) : ℝ) + 4) ≤ 1 := by
    push_cast
    have h_le_2566 : 0 ≤ (GeneratedFunctionAlgebra.K : ℝ) + 2 + 4 := by positivity
    have exists_bounded_lattice_generators_1 : (GeneratedFunctionAlgebra.sc.n : ℝ) * R.exists_integral_tuple_of_valuation_bound ≤ (GeneratedFunctionAlgebra.x + 1) * (GeneratedFunctionAlgebra.η * (GeneratedFunctionAlgebra.x ^ 6)⁻¹) :=
      mul_le_mul hn h_cont_47 h_lt_1042 (by linarith)
    calc (GeneratedFunctionAlgebra.sc.n : ℝ) * R.exists_integral_tuple_of_valuation_bound * ((GeneratedFunctionAlgebra.K : ℝ) + 2 + 4)
        ≤ (GeneratedFunctionAlgebra.x + 1) * (GeneratedFunctionAlgebra.η * (GeneratedFunctionAlgebra.x ^ 6)⁻¹) * ((GeneratedFunctionAlgebra.K : ℝ) + 2 + 4) :=
          mul_le_mul_of_nonneg_right exists_bounded_lattice_generators_1 h_le_2566
      _ = (GeneratedFunctionAlgebra.x + 1) * ((GeneratedFunctionAlgebra.K : ℝ) * GeneratedFunctionAlgebra.η + 6 * GeneratedFunctionAlgebra.η) * (GeneratedFunctionAlgebra.x ^ 6)⁻¹ := by ring
      _ ≤ (GeneratedFunctionAlgebra.x + 1) * GeneratedFunctionAlgebra.x * (GeneratedFunctionAlgebra.x ^ 6)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 h_le_2389.le)
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          rw [h_loc_12435]
          linarith
      _ ≤ 1 := by
          rw [← div_eq_mul_inv]
          exact (div_le_one h_le_2389).2 (succ_mul_le_pow_six hx2)
  have h4 : 3 * |B| * Real.log GeneratedFunctionAlgebra.x + Real.log K₀ + 1 ≤ Real.log GeneratedFunctionAlgebra.x ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ Real.log GeneratedFunctionAlgebra.x),
      mul_nonneg (sub_nonneg.2 level_ne_one) (by linarith : (0 : ℝ) ≤ Real.log K₀ + 1)]
  nlinarith

end ExtendedRiemannHypothesis_1.IntegralGaloisExtension
