module

public import P.HypersurfacePresentationInr_M57269

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace LocalMeasures_1

theorem exists_arithmetic_size_threshold :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    GeneratedFunctionAlgebra.x ^ a ≤ R.Z ∧
      GeneratedFunctionAlgebra.x ^ (-A) * Real.sqrt GeneratedFunctionAlgebra.N + GeneratedFunctionAlgebra.N * (R.sc'.e * R.sc'.T ^ 2) ≤
        2 * GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * Real.sqrt (GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.I) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_arg_5990 _ eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ⟨1, fun GeneratedFunctionAlgebra R hx => ?_⟩⟩
  have hx1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x := hx
  have hx0 : (0 : ℝ) < GeneratedFunctionAlgebra.x := by linarith
  have ha := R.parameter_nonneg
  have hA := R.le_auxiliary_bound
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    one_le_pow₀ (by exact_mod_cast R.base_prime.one_lt.le)
  have hP0 : 0 ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
  have h_loc_23508 : GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) ≤ R.Z := by
    have := R.power_product_le_z
    nlinarith
  have int_109 := R.number_field_measure_eq
  refine ⟨(Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans h_loc_23508, ?_⟩
  have hN : (GeneratedFunctionAlgebra.N : ℝ) ≤ GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.I := by
    have h1 : (Finset.univ : Finset (Fin GeneratedFunctionAlgebra.N)).card =
        ∑ b : Fin GeneratedFunctionAlgebra.I, (Finset.univ.filter fun ν => GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν = b).card :=
      Finset.card_eq_sum_card_fiberwise (by intro _ _; exact Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    rw [h1]
    push_cast
    calc ∑ b : Fin GeneratedFunctionAlgebra.I, ((Finset.univ.filter fun ν => GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν = b).card : ℝ)
        ≤ ∑ _b : Fin GeneratedFunctionAlgebra.I, GeneratedFunctionAlgebra.x := Finset.sum_le_sum fun b _ => GeneratedFunctionAlgebra.fiber_card_le_1 b
      _ = GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.I := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hsN : Real.sqrt GeneratedFunctionAlgebra.N ≤ Real.sqrt (GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.I) := Real.sqrt_le_sqrt hN
  set s := Real.sqrt (GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.I) with hs
  set t := Real.sqrt (GeneratedFunctionAlgebra.N : ℝ) with ht
  have exc_101 : 0 ≤ t := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h_loc_16547 : t * t = GeneratedFunctionAlgebra.N := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hxm : 0 ≤ GeneratedFunctionAlgebra.x ^ (-12 : ℝ) := Real.rpow_nonneg hx0.le _
  have hxA : GeneratedFunctionAlgebra.x ^ (-A) ≤ GeneratedFunctionAlgebra.x ^ (-12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have t1 : GeneratedFunctionAlgebra.x ^ (-A) * t ≤ GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * s := mul_le_mul hxA hsN exc_101 hxm
  have hT' := R.sc'.hundred_le_thirtieth_power
  have h_loc_18580 : 0 < R.sc'.T := by linarith
  have pol_110 : (1 : ℝ) ≤ R.sc'.T := by linarith
  have h_loc_6340 : eq_zero_of_forall_lie_eq_zero ≠ 0 := by
    rintro rfl
    rw [R.scale_eq_pow, pow_zero] at hT'
    norm_num at hT'
  have hZT : R.Z ≤ R.sc'.T := by
    rw [R.scale_eq_pow]
    exact le_self_pow₀ (by linarith) h_loc_6340
  have h_lt_305 : 0 < R.Z := by linarith
  have h_lt_91 : 0 < R.Z ^ 2 := pow_pos h_lt_305 2
  have h_loc_6344 : R.sc'.e * R.sc'.T ^ 2 ≤ 1 / R.Z ^ 2 := by
    rw [R.e'_eq, inv_mul_eq_div, div_le_div_iff₀ (pow_pos h_loc_18580 _) h_lt_91]
    have h4 : R.sc'.T ^ 4 ≤ R.sc'.T ^ R.nat_matrix_to_real := pow_le_pow_right₀ pol_110 R.four_le_parameter
    have hZ2 : R.Z ^ 2 ≤ R.sc'.T ^ 2 := pow_le_pow_left₀ h_lt_305.le hZT 2
    calc R.sc'.T ^ 2 * R.Z ^ 2 ≤ R.sc'.T ^ 2 * R.sc'.T ^ 2 :=
          mul_le_mul_of_nonneg_left hZ2 (pow_pos h_loc_18580 _).le
      _ = R.sc'.T ^ 4 := by ring
      _ ≤ 1 * R.sc'.T ^ R.nat_matrix_to_real := by rw [one_mul]; exact h4
  have h_loc_24857 := GeneratedFunctionAlgebra.period_index_le_exp
  have h_le_6105 : 1 ≤ GeneratedFunctionAlgebra.x ^ a := Real.one_le_rpow hx1 ha
  have pointed_extension_bound : t ≤ 2 * GeneratedFunctionAlgebra.x ^ a := by nlinarith [sq_nonneg (t - 1)]
  have hlo_102 : 2 * GeneratedFunctionAlgebra.x ^ a ≤ GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * R.Z ^ 2 := by
    have e1 : GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) = GeneratedFunctionAlgebra.x ^ (4 * (a + 30) - 12) := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    have h2 : GeneratedFunctionAlgebra.x ^ a ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30) - 12) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hZ2 : 100 * GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) ≤ R.Z ^ 2 := by nlinarith
    calc 2 * GeneratedFunctionAlgebra.x ^ a ≤ 100 * GeneratedFunctionAlgebra.x ^ (4 * (a + 30) - 12) := by linarith
      _ = GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * (100 * GeneratedFunctionAlgebra.x ^ (4 * (a + 30))) := by rw [← e1]; ring
      _ ≤ GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * R.Z ^ 2 := mul_le_mul_of_nonneg_left    hZ2 hxm
  have t2 : (GeneratedFunctionAlgebra.N : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * s := by
    calc (GeneratedFunctionAlgebra.N : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ GeneratedFunctionAlgebra.N * (1 / R.Z ^ 2) :=
          mul_le_mul_of_nonneg_left h_loc_6344 (Nat.cast_nonneg _)
      _ = t * t / R.Z ^ 2 := by rw [h_loc_16547]; ring
      _ ≤ s * (GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * R.Z ^ 2) / R.Z ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul hsN (pointed_extension_bound.trans hlo_102) exc_101 hs0) h_lt_91.le
      _ = GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * s := by rw [mul_div_assoc, mul_div_cancel_right₀ _ h_lt_91.ne']; ring
  linarith

end LocalMeasures_1

end ExtendedRiemannHypothesis_1
