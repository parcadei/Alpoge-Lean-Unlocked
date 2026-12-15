module

public import P.HypersurfacePresentationInr_M57269
public import P.ConfigurationMapNormalization_M39691

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace LocalFieldMeasures.NumberFieldMeasure_14

theorem mul_exp_neg_lt_iff {a₀ x y : ℝ} (ha : 0 < a₀) : a₀ * Real.exp (-y) < a₀ * Real.exp (-x) ↔ x < y := by
  constructor
  · intro h
    by_contra hc
    have hc' := not_lt.mp hc
    have : Real.exp (-x) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
    have := mul_le_mul_of_nonneg_left this ha.le
    linarith
  · intro h
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) ha

theorem le_exp_shift_iff_mul_le_exp {a₀ x y : ℝ} (ha : 0 < a₀) : a₀ * Real.exp (-x) ≤ a₀ * Real.exp (-y) ↔ y ≤ x := by
  constructor
  · intro h
    by_contra hc
    have hc' := not_le.mp hc
    have : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
    have := mul_lt_mul_of_pos_left this ha
    linarith
  · intro h
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ha.le

theorem mem_exp_interval_iff {a₀ η x : ℝ} (ha : 0 < a₀) (M : ℝ) (t : ℕ) :
    a₀ * Real.exp (-x) ∈ Set.Ioc (a₀ * Real.exp (-(M * η)) * Real.exp (t * η))
      (a₀ * Real.exp (-(M * η)) * Real.exp ((t + 1) * η)) ↔
      (M - t - 1) * η ≤ x ∧ x < (M - t) * η := by
  have e1 : a₀ * Real.exp (-(M * η)) * Real.exp (t * η) = a₀ * Real.exp (-((M - t) * η)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have e2 : a₀ * Real.exp (-(M * η)) * Real.exp ((t + 1) * η) = a₀ * Real.exp (-((M - t - 1) * η)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [Set.mem_Ioc, e1, e2, mul_exp_neg_lt_iff ha, le_exp_shift_iff_mul_le_exp ha]
  exact and_comm

theorem exp_interval_iff_floor_log {a₀ η μ : ℝ} (ha : 0 < a₀) (hη : 0 < η) (hμ : 0 < μ) (M : ℤ) (t : ℕ) :
    μ ∈ Set.Ioc (a₀ * Real.exp (-((M : ℝ) * η)) * Real.exp (t * η))
        (a₀ * Real.exp (-((M : ℝ) * η)) * Real.exp ((t + 1) * η)) ↔
      ⌊Real.log (a₀ / μ) / η⌋ = M - t - 1 := by
  have h_le_3748 : a₀ * Real.exp (-Real.log (a₀ / μ)) = μ := by
    have := ha.ne'
    rw [Real.exp_neg, Real.exp_log (div_pos ha hμ), inv_div]
    field_simp
  have h := mem_exp_interval_iff (x := Real.log (a₀ / μ)) (η := η) ha (M : ℝ) t
  rw [h_le_3748] at h
  rw [h, Int.floor_eq_iff, le_div_iff₀ hη, div_lt_iff₀ hη]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem controlled_fiber_map_nonneg {β₀ A a : ℝ} {c : ℕ} {B : ℝ} (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (b : Fin GeneratedFunctionAlgebra.I)
    (τ : L ≃ₐ[ℚ] L) (u : ℝ) : 0 ≤ GeneratedFunctionAlgebra.ControlledFiberMap b τ u := by
  unfold ArithmeticEstimateData.ControlledFiberMap galois_block_weight
  refine Finset.sum_nonneg fun ν _ => ?_
  unfold distance_sq_extrapolation_bound
  split_ifs <;> positivity

theorem eventually_auxiliary_arithmetic_bound :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ bi : Fin GeneratedFunctionAlgebra.I × Fin R.exists_denominator_dual_derivation_basis, ∃ g : FiniteSetWithZeroAndFinset, GeneratedFunctionAlgebra.a₀ / (R.q₀ : ℝ) ^ 3 ≤ g.β ∧ g.β ≤ GeneratedFunctionAlgebra.a₀ / R.q₀ ∧
      (g.K : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (a + 12) ∧ Real.exp (g.K * g.η) ≤ 2 ∧
      galois_weight_type.power_series_evaluation_condition g GeneratedFunctionAlgebra.sc.n (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S (.inr bi))) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := AuxiliaryParameterBounds.configuration_map_normalization (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_arg_5990 h_arg_5637 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₀ h_arg_5990 h_arg_5637 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max x₁ 8, fun GeneratedFunctionAlgebra R hx bi => ?_⟩
  have h_le_3716 : (8 : ℝ) ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, h_loc_14658, -⟩ := hx₁ GeneratedFunctionAlgebra R (le_trans (le_max_left _ _) hx)
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  have hx1 : 1 ≤ GeneratedFunctionAlgebra.x := by linarith
  have hT : (100 : ℝ) ≤ GeneratedFunctionAlgebra.sc.T := GeneratedFunctionAlgebra.sc.hundred_le_thirtieth_power
  have hh : 0 < GeneratedFunctionAlgebra.h := lt_of_lt_of_le (by positivity) GeneratedFunctionAlgebra.exists_normal_closure_valuations.scale_pow_le_2
  have ha₀ : 0 < GeneratedFunctionAlgebra.a₀ := by unfold ArithmeticEstimateData.a₀; positivity
  have hlt_103 : 0 < GeneratedFunctionAlgebra.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) GeneratedFunctionAlgebra.log_bound_6
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.initial_bound_pos_1
  have eq_zero_of_rat_mul_integral : 0 < R.exists_integral_tuple_of_valuation_bound := by unfold AuxiliaryParameterBounds.exists_integral_tuple_of_valuation_bound; positivity
  have h_le_3477 : R.exists_integral_tuple_of_valuation_bound ≤ 1 / 50 := by
    unfold AuxiliaryParameterBounds.exists_integral_tuple_of_valuation_bound
    exact (div_le_self hlt_103.le hM).trans GeneratedFunctionAlgebra.scale_eq_4
  have h_le_4212 : R.exists_integral_tuple_of_valuation_bound ≤ 1 / 10 := by linarith
  obtain ⟨h_ne_zero_699, h_lt_663⟩ := integrability_cutoff_bounds eq_zero_of_rat_mul_integral h_le_4212
  have h_le_415 : (0 : ℝ) < integrability_cutoff R.exists_integral_tuple_of_valuation_bound := by exact_mod_cast h_ne_zero_699
  have h_le_6808 : GeneratedFunctionAlgebra.x ≤ R.q₀ := by
    have h1 : (1 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have ha := R.parameter_nonneg
      have : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith) (Nat.cast_nonneg cH)
      linarith
    calc GeneratedFunctionAlgebra.x = GeneratedFunctionAlgebra.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ GeneratedFunctionAlgebra.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_le_rpow_of_exponent_le hx1 h1
      _ ≤ R.q₀ := R.generator_pow_le_threshold
  have tan_101 : (0 : ℝ) < R.q₀ := by linarith
  have hL2 : 2 ≤ R.section_induced_morphism := by
    unfold AuxiliaryParameterBounds.section_induced_morphism
    have h_loc_9582 : Real.log 8 ≤ Real.log R.q₀ := Real.log_le_log (by norm_num) (by linarith)
    have h_loc_16742 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_gt_d9
    linarith
  have h_loc_5194 := Real.log_two_lt_d9
  have h_loc_24427 : ((bi.2 : ℕ) : ℝ) + 1 ≤ R.exists_denominator_dual_derivation_basis := by exact_mod_cast bi.2.isLt
  have hpc : (R.exists_denominator_dual_derivation_basis : ℝ) * (R.exists_integral_tuple_of_valuation_bound * integrability_cutoff R.exists_integral_tuple_of_valuation_bound) ≤ R.section_induced_morphism + 2 * Real.log 2 := by
    have hm : 0 < R.exists_integral_tuple_of_valuation_bound * integrability_cutoff R.exists_integral_tuple_of_valuation_bound := mul_pos eq_zero_of_rat_mul_integral h_le_415
    have hc := Nat.ceil_lt_add_one (div_nonneg (by linarith : (0 : ℝ) ≤ R.section_induced_morphism) hm.le)
    have h_loc_16459 : (R.exists_denominator_dual_derivation_basis : ℝ) = ⌈R.section_induced_morphism / (R.exists_integral_tuple_of_valuation_bound * integrability_cutoff R.exists_integral_tuple_of_valuation_bound)⌉₊ + 1 := by
      unfold AuxiliaryParameterBounds.exists_denominator_dual_derivation_basis log_interval_count
      push_cast
      ring
    rw [h_loc_16459]
    have h1 : ((⌈R.section_induced_morphism / (R.exists_integral_tuple_of_valuation_bound * integrability_cutoff R.exists_integral_tuple_of_valuation_bound)⌉₊ : ℝ) + 1) * (R.exists_integral_tuple_of_valuation_bound * integrability_cutoff R.exists_integral_tuple_of_valuation_bound) ≤
        (R.section_induced_morphism / (R.exists_integral_tuple_of_valuation_bound * integrability_cutoff R.exists_integral_tuple_of_valuation_bound) + 2) * (R.exists_integral_tuple_of_valuation_bound * integrability_cutoff R.exists_integral_tuple_of_valuation_bound) :=
      mul_le_mul_of_nonneg_right (by linarith) hm.le
    rw [add_mul (R.section_induced_morphism / (R.exists_integral_tuple_of_valuation_bound * integrability_cutoff R.exists_integral_tuple_of_valuation_bound)), div_mul_cancel₀ _ hm.ne'] at h1
    linarith
  obtain ⟨M, h_arg_5284⟩ : ∃ M : ℤ, M = ⌈R.section_induced_morphism / R.exists_integral_tuple_of_valuation_bound⌉ + ((bi.2 : ℕ) + 1) * (integrability_cutoff R.exists_integral_tuple_of_valuation_bound : ℤ) := ⟨_, rfl⟩
  have val_151 : R.section_induced_morphism ≤ (⌈R.section_induced_morphism / R.exists_integral_tuple_of_valuation_bound⌉ : ℝ) * R.exists_integral_tuple_of_valuation_bound := (div_le_iff₀ eq_zero_of_rat_mul_integral).mp (Int.le_ceil _)
  have valuation_condition_of_analytic_hypotheses : (⌈R.section_induced_morphism / R.exists_integral_tuple_of_valuation_bound⌉ : ℝ) * R.exists_integral_tuple_of_valuation_bound < R.section_induced_morphism + R.exists_integral_tuple_of_valuation_bound := by
    have := Int.ceil_lt_add_one (R.section_induced_morphism / R.exists_integral_tuple_of_valuation_bound)
    have h := mul_lt_mul_of_pos_right this eq_zero_of_rat_mul_integral
    rwa [add_mul, div_mul_cancel₀ _ eq_zero_of_rat_mul_integral.ne', one_mul] at h
  have h_loc_10337 : (M : ℝ) * R.exists_integral_tuple_of_valuation_bound =
      (⌈R.section_induced_morphism / R.exists_integral_tuple_of_valuation_bound⌉ : ℝ) * R.exists_integral_tuple_of_valuation_bound + (((bi.2 : ℕ) : ℝ) + 1) * (R.exists_integral_tuple_of_valuation_bound * integrability_cutoff R.exists_integral_tuple_of_valuation_bound) := by
    rw [h_arg_5284]
    push_cast
    ring
  have hcol : (((bi.2 : ℕ) : ℝ) + 1) * (R.exists_integral_tuple_of_valuation_bound * integrability_cutoff R.exists_integral_tuple_of_valuation_bound) ≤ R.exists_denominator_dual_derivation_basis * (R.exists_integral_tuple_of_valuation_bound * integrability_cutoff R.exists_integral_tuple_of_valuation_bound) :=
    mul_le_mul_of_nonneg_right h_loc_24427 (mul_pos eq_zero_of_rat_mul_integral h_le_415).le
  have h_le_99 : 0 ≤ (((bi.2 : ℕ) : ℝ) + 1) * (R.exists_integral_tuple_of_valuation_bound * integrability_cutoff R.exists_integral_tuple_of_valuation_bound) := by positivity
  have number_field_polynomial_4 : R.section_induced_morphism ≤ (M : ℝ) * R.exists_integral_tuple_of_valuation_bound := by linarith
  have double_block_equiv_1 : (M : ℝ) * R.exists_integral_tuple_of_valuation_bound ≤ 3 * R.section_induced_morphism := by linarith
  have h_lt_1188 : 0 < GeneratedFunctionAlgebra.a₀ * Real.exp (-((M : ℝ) * R.exists_integral_tuple_of_valuation_bound)) := mul_pos ha₀ (Real.exp_pos _)
  refine ⟨⟨GeneratedFunctionAlgebra.a₀ * Real.exp (-((M : ℝ) * R.exists_integral_tuple_of_valuation_bound)), R.exists_integral_tuple_of_valuation_bound, integrability_cutoff R.exists_integral_tuple_of_valuation_bound, h_lt_1188, eq_zero_of_rat_mul_integral, h_le_3477⟩, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have hq3 : (R.q₀ : ℝ) ^ 3 = Real.exp (3 * R.section_induced_morphism) := by
      unfold AuxiliaryParameterBounds.section_induced_morphism
      rw [show (3 : ℝ) * Real.log R.q₀ = ((3 : ℕ) : ℝ) * Real.log R.q₀ by norm_num, Real.exp_nat_mul,
        Real.exp_log tan_101]
    show GeneratedFunctionAlgebra.a₀ / (R.q₀ : ℝ) ^ 3 ≤ GeneratedFunctionAlgebra.a₀ * Real.exp (-((M : ℝ) * R.exists_integral_tuple_of_valuation_bound))
    rw [hq3, div_eq_mul_inv, ← Real.exp_neg, le_exp_shift_iff_mul_le_exp ha₀]
    exact double_block_equiv_1
  ·
    have tangent_size_one_of_height_axioms : (R.q₀ : ℝ) = Real.exp R.section_induced_morphism := by unfold AuxiliaryParameterBounds.section_induced_morphism; rw [Real.exp_log tan_101]
    show GeneratedFunctionAlgebra.a₀ * Real.exp (-((M : ℝ) * R.exists_integral_tuple_of_valuation_bound)) ≤ GeneratedFunctionAlgebra.a₀ / R.q₀
    rw [tangent_size_one_of_height_axioms, div_eq_mul_inv, ← Real.exp_neg, le_exp_shift_iff_mul_le_exp ha₀]
    exact number_field_polynomial_4
  ·
    show (integrability_cutoff R.exists_integral_tuple_of_valuation_bound : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (a + 12)
    have polynomial_condition_6 : (integrability_cutoff R.exists_integral_tuple_of_valuation_bound : ℝ) ≤ Real.log 2 / R.exists_integral_tuple_of_valuation_bound :=
      Nat.floor_le (div_nonneg (Real.log_nonneg one_le_two) eq_zero_of_rat_mul_integral.le)
    have polynomial_compatibility_6 : Real.log 2 / R.exists_integral_tuple_of_valuation_bound ≤ 1 / R.exists_integral_tuple_of_valuation_bound := div_le_div_of_nonneg_right (by linarith) eq_zero_of_rat_mul_integral.le
    have hxa : (GeneratedFunctionAlgebra.x ^ (a + 7))⁻¹ ≤ R.exists_integral_tuple_of_valuation_bound := by
      have h1 : GeneratedFunctionAlgebra.x ^ (-a) * GeneratedFunctionAlgebra.x ^ (-7 : ℝ) ≤ GeneratedFunctionAlgebra.η * GeneratedFunctionAlgebra.x ^ (-7 : ℝ) :=
        mul_le_mul_of_nonneg_right GeneratedFunctionAlgebra.log_bound_6 (by positivity)
      have h2 : GeneratedFunctionAlgebra.x ^ (-a) * GeneratedFunctionAlgebra.x ^ (-7 : ℝ) = (GeneratedFunctionAlgebra.x ^ (a + 7))⁻¹ := by
        rw [← Real.rpow_add hx0, ← Real.rpow_neg hx0.le]
        ring_nf
      have h3 := R.eta_mul_rpow_le_div
      unfold AuxiliaryParameterBounds.exists_integral_tuple_of_valuation_bound
      linarith
    have hinv : 1 / R.exists_integral_tuple_of_valuation_bound ≤ GeneratedFunctionAlgebra.x ^ (a + 7) := by
      rw [one_div]
      exact (inv_le_comm₀ (by positivity) eq_zero_of_rat_mul_integral).mp hxa
    have hmono : GeneratedFunctionAlgebra.x ^ (a + 7) ≤ GeneratedFunctionAlgebra.x ^ (a + 12) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    linarith
  ·
    show Real.exp ((integrability_cutoff R.exists_integral_tuple_of_valuation_bound : ℝ) * R.exists_integral_tuple_of_valuation_bound) ≤ 2
    calc Real.exp ((integrability_cutoff R.exists_integral_tuple_of_valuation_bound : ℝ) * R.exists_integral_tuple_of_valuation_bound) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = 2 := Real.exp_log two_pos
  ·
    have h_le_7875 : ∀ τ u, R.S (.inr bi) τ u ≤ GeneratedFunctionAlgebra.sc.n := by
      intro τ u
      show localized_function_piece R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap bi.1) bi.2 τ u ≤ GeneratedFunctionAlgebra.sc.n
      unfold localized_function_piece
      split_ifs
      · exact degree_comparison_le (fun τ u => controlled_fiber_map_nonneg GeneratedFunctionAlgebra bi.1 τ u) τ u
      · exact Nat.cast_nonneg _
    intro τ
    obtain ⟨-, -, g', -, -, h_loc_24644⟩ := h_loc_14658 (.inr bi)
    obtain ⟨⟨hmeas, hbdd, hanti, -⟩, -, -⟩ := h_loc_24644 τ
    refine ⟨⟨hmeas, hbdd, hanti, fun m hm => ?_⟩, ⟨fun d t ht μ hμ μ' hμ' => ?_, fun d μ hoff => ?_⟩, ?_⟩
    ·
      funext μ
      show nonnegative_profile_1 GeneratedFunctionAlgebra.a₀ (R.S (.inr bi) τ) m μ = 0
      unfold nonnegative_profile_1
      rw [ite_eq_right_iff]
      rintro ⟨-, hlt⟩
      exfalso
      have h1 := h_le_7875 τ (Real.log (GeneratedFunctionAlgebra.a₀ / μ))
      have h2 : (GeneratedFunctionAlgebra.sc.n : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    ·
      have h_lt_965 : 0 < μ := lt_trans (mul_pos h_lt_1188 (Real.exp_pos _)) hμ.1
      have h_lt_343 : 0 < μ' := lt_trans (mul_pos h_lt_1188 (Real.exp_pos _)) hμ'.1
      have hc := (exp_interval_iff_floor_log ha₀ eq_zero_of_rat_mul_integral h_lt_965 M t).mp hμ
      have hc' := (exp_interval_iff_floor_log ha₀ eq_zero_of_rat_mul_integral h_lt_343 M t).mp hμ'
      have exists_square_parameter_configuration := localized_piece_compatible (L := R.section_induced_morphism) (n := GeneratedFunctionAlgebra.sc.n) (F := GeneratedFunctionAlgebra.ControlledFiberMap bi.1) eq_zero_of_rat_mul_integral (bi.2 : ℕ) τ
      have e1 : R.S (.inr bi) τ (Real.log (GeneratedFunctionAlgebra.a₀ / μ)) = R.S (.inr bi) τ (Real.log (GeneratedFunctionAlgebra.a₀ / μ')) := by
        show localized_function_piece R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap bi.1) bi.2 τ (Real.log (GeneratedFunctionAlgebra.a₀ / μ)) =
          localized_function_piece R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap bi.1) bi.2 τ (Real.log (GeneratedFunctionAlgebra.a₀ / μ'))
        rw [exists_square_parameter_configuration (Real.log (GeneratedFunctionAlgebra.a₀ / μ)), exists_square_parameter_configuration (Real.log (GeneratedFunctionAlgebra.a₀ / μ')), hc, hc']
      show nonnegative_profile_1 GeneratedFunctionAlgebra.a₀ (R.S (.inr bi) τ) d μ = nonnegative_profile_1 GeneratedFunctionAlgebra.a₀ (R.S (.inr bi) τ) d μ'
      unfold nonnegative_profile_1
      rw [e1]
      simp only [h_lt_965, h_lt_343, true_and]
    ·
      show nonnegative_profile_1 GeneratedFunctionAlgebra.a₀ (R.S (.inr bi) τ) d μ = 0
      unfold nonnegative_profile_1
      rw [ite_eq_right_iff]
      rintro ⟨h_lt_965, hlt⟩
      exfalso
      have eva_108 : R.S (.inr bi) τ (Real.log (GeneratedFunctionAlgebra.a₀ / μ)) ≠ 0 := by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        intro h0
        rw [h0] at hlt
        linarith
      have combine_arithmetic_bounds : ((⌈R.section_induced_morphism / R.exists_integral_tuple_of_valuation_bound⌉ : ℝ) + ((bi.2 : ℕ) : ℝ) * integrability_cutoff R.exists_integral_tuple_of_valuation_bound) * R.exists_integral_tuple_of_valuation_bound ≤
            Real.log (GeneratedFunctionAlgebra.a₀ / μ) ∧
          Real.log (GeneratedFunctionAlgebra.a₀ / μ) < ((⌈R.section_induced_morphism / R.exists_integral_tuple_of_valuation_bound⌉ : ℝ) + (((bi.2 : ℕ) : ℝ) + 1) * integrability_cutoff R.exists_integral_tuple_of_valuation_bound) * R.exists_integral_tuple_of_valuation_bound := by
        by_contra hcon
        apply eva_108
        apply localized_eq_zero_outside eq_zero_of_rat_mul_integral h_le_4212
        rcases not_and_or.mp hcon with h | h
        · exact Or.inl (not_le.mp h)
        · exact Or.inr (not_lt.mp h)
      obtain ⟨N, hN⟩ : ∃ N : ℤ, N = ⌊Real.log (GeneratedFunctionAlgebra.a₀ / μ) / R.exists_integral_tuple_of_valuation_bound⌋ := ⟨_, rfl⟩
      have hN1 : ⌈R.section_induced_morphism / R.exists_integral_tuple_of_valuation_bound⌉ + ((bi.2 : ℕ) : ℤ) * (integrability_cutoff R.exists_integral_tuple_of_valuation_bound : ℤ) ≤ N := by
        rw [hN, Int.le_floor, le_div_iff₀ eq_zero_of_rat_mul_integral]
        push_cast
        exact combine_arithmetic_bounds.1
      have hN2 : N < M := by
        rw [hN, Int.floor_lt, div_lt_iff₀ eq_zero_of_rat_mul_integral, h_arg_5284]
        push_cast
        exact combine_arithmetic_bounds.2
      obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = M - 1 - N := ⟨(M - 1 - N).toNat, Int.toNat_of_nonneg (by omega)⟩
      have backward_orbit_weight_2 : t < integrability_cutoff R.exists_integral_tuple_of_valuation_bound := by
        have : (t : ℤ) < (integrability_cutoff R.exists_integral_tuple_of_valuation_bound : ℤ) := by rw [ht, h_arg_5284]; linarith
        exact_mod_cast this
      have hmem : μ ∈ Set.Ioc (GeneratedFunctionAlgebra.a₀ * Real.exp (-((M : ℝ) * R.exists_integral_tuple_of_valuation_bound)) * Real.exp (t * R.exists_integral_tuple_of_valuation_bound))
          (GeneratedFunctionAlgebra.a₀ * Real.exp (-((M : ℝ) * R.exists_integral_tuple_of_valuation_bound)) * Real.exp ((t + 1) * R.exists_integral_tuple_of_valuation_bound)) := by
        rw [exp_interval_iff_floor_log ha₀ eq_zero_of_rat_mul_integral h_lt_965 M t, ← hN]
        omega
      exact hoff t backward_orbit_weight_2 hmem
    ·
      intro k μ
      show nonnegative_profile_1 GeneratedFunctionAlgebra.a₀ (R.S (.inr bi) τ) k μ ≤ 1
      unfold nonnegative_profile_1
      split_ifs <;> simp

end LocalFieldMeasures.NumberFieldMeasure_14

end ExtendedRiemannHypothesis_1
