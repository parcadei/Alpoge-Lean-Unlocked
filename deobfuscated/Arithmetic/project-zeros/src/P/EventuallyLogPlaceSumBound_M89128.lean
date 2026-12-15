module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.LogPlaceWeightSum_M71969
public import P.LogOneAddLeOneAddPow_M12495

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxiliaryParameterBounds.eventually_log_place_sum_bound :
    ∀ (β₀ A a : ℝ) (K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
      ∑ p ∈ R.polynomial_condition_of_lift, GeneratedFunctionAlgebra.w.log_place_weight p * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p ≤ GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ 2 := by
  intro β₀ A a K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 c B
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 2 + 2 * (|G| + 1) := ⟨_, rfl⟩
  have matrix_comparison_of_local_data : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨x₁, hx₁⟩ := eventually_log_fourth_power_le (2 * k * (1 + k))
  refine ⟨x₁, fun GeneratedFunctionAlgebra R hx => ?_⟩
  obtain ⟨he, hK⟩ := hx₁ GeneratedFunctionAlgebra.x hx
  have hx0 : 0 < GeneratedFunctionAlgebra.x := lt_of_lt_of_le (Real.exp_pos 1) he
  have hx1 : 1 ≤ GeneratedFunctionAlgebra.x := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) he
  have level_ne_one : 1 ≤ Real.log GeneratedFunctionAlgebra.x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have log_height_linear_family : 0 ≤ GeneratedFunctionAlgebra.h := le_trans (pow_nonneg (by linarith [R.number_field_measure_eq]) _) R.scale_pow_le_height
  have ha₀ : 0 ≤ GeneratedFunctionAlgebra.a₀ := mul_nonneg log_height_linear_family hx0.le
  have hsum : ∑ p ∈ R.polynomial_condition_of_lift, GeneratedFunctionAlgebra.w.log_place_weight p * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p =
      ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) * GeneratedFunctionAlgebra.a₀) * ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P := by
    calc ∑ p ∈ R.polynomial_condition_of_lift, GeneratedFunctionAlgebra.w.log_place_weight p * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p =
        ∑ p ∈ R.polynomial_condition_of_lift, GeneratedFunctionAlgebra.w.log_place_weight p * (fun n : ℕ => (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) * GeneratedFunctionAlgebra.a₀ / n) (p.1.P : ℕ) := rfl
      _ = ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
          Real.log P * (fun n : ℕ => (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) * GeneratedFunctionAlgebra.a₀ / n) P :=
            R.log_place_weight_sum (fun n : ℕ => (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) * GeneratedFunctionAlgebra.a₀ / n)
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun P _ => by beta_reduce; ring
  have h_le_4740 : 1 ≤ R.q₀ ^ 2 := Nat.one_le_pow _ _ R.base_prime.pos
  have hS := sum_log_div_prime_le (R.q₀ ^ 2) K₀ h_le_4740
  have hS0 : 0 ≤ ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P :=
    Finset.sum_nonneg fun P _ => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have h_ne_zero_180 : Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) ≤ k * Real.log GeneratedFunctionAlgebra.x := by
    have h_lt_1326 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.base_prime.pos
    have hlq : Real.log R.q₀ ≤ 1 + |G| * Real.log GeneratedFunctionAlgebra.x := by
      have hle : (R.q₀ : ℝ) ≤ 2 * GeneratedFunctionAlgebra.x ^ G := by rw [hG]; exact R.modulus_le_two_mul_pow
      calc Real.log R.q₀ ≤ Real.log (2 * GeneratedFunctionAlgebra.x ^ G) := Real.log_le_log h_lt_1326 hle
        _ = Real.log 2 + G * Real.log GeneratedFunctionAlgebra.x := by
            rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0]
        _ ≤ 1 + |G| * Real.log GeneratedFunctionAlgebra.x := by
            have h2 : Real.log 2 ≤ 1 := by
              have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
            have h3 : G * Real.log GeneratedFunctionAlgebra.x ≤ |G| * Real.log GeneratedFunctionAlgebra.x :=
              mul_le_mul_of_nonneg_right (le_abs_self G) (by linarith)
            linarith
    rw [Nat.cast_pow, Real.log_pow]
    have : 0 ≤ |G| * Real.log GeneratedFunctionAlgebra.x := mul_nonneg (abs_nonneg G) (by linarith)
    rw [hk]; push_cast; nlinarith
  have h_le_3933 : 0 ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have h_le_7875 : ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P ≤
      k * (1 + k) * Real.log GeneratedFunctionAlgebra.x ^ 2 := by
    have h_ne_zero_857 : 0 ≤ k * Real.log GeneratedFunctionAlgebra.x := mul_nonneg matrix_comparison_of_local_data (by linarith)
    calc _ ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ)) := hS
      _ ≤ (k * Real.log GeneratedFunctionAlgebra.x) * (1 + k * Real.log GeneratedFunctionAlgebra.x) :=
          mul_le_mul h_ne_zero_180 (by linarith) (by linarith) h_ne_zero_857
      _ ≤ k * (1 + k) * Real.log GeneratedFunctionAlgebra.x ^ 2 := by
          have t : k * Real.log GeneratedFunctionAlgebra.x ≤ k * Real.log GeneratedFunctionAlgebra.x ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) matrix_comparison_of_local_data
          nlinarith
  have parabolic_lie_automorphism_iff_real : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) ≤ 2 * GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 := by
    have h0 : 0 ≤ GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 := by positivity
    have h1 : 1 ≤ GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 :=
      one_le_mul_of_one_le_of_one_le hx1 (one_le_pow₀ level_ne_one)
    have := Nat.ceil_lt_add_one h0
    unfold ArithmeticEstimateData.minpoly_eq_of_monic_irreducible
    linarith
  calc ∑ p ∈ R.polynomial_condition_of_lift, GeneratedFunctionAlgebra.w.log_place_weight p * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p
      = ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) * GeneratedFunctionAlgebra.a₀) * ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P := hsum
    _ ≤ (2 * GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 * GeneratedFunctionAlgebra.a₀) * (k * (1 + k) * Real.log GeneratedFunctionAlgebra.x ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right parabolic_lie_automorphism_iff_real ha₀) h_le_7875 hS0
          (mul_nonneg (by positivity) ha₀)
    _ = GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x * (2 * k * (1 + k) * Real.log GeneratedFunctionAlgebra.x ^ 4) := by ring
    _ ≤ GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x := mul_le_mul_of_nonneg_left hK (mul_nonneg ha₀ hx0.le)
    _ = GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ 2 := by ring

theorem AuxiliaryParameterBounds.eventually_auxiliary_power_bound :
    ∀ (C : ℝ) (β₀ A a : ℝ) (K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
      C * GeneratedFunctionAlgebra.w.extension_set_of_finset * R.Z ^ 20 * Real.log (R.Z ^ 20 * (1 + exists_aeval_compatible_specialization R.equivariant_residue_model R.supp +
          GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ 5 * Real.sqrt GeneratedFunctionAlgebra.I) / (GeneratedFunctionAlgebra.x * (1 + exists_aeval_compatible_specialization R.equivariant_residue_model R.supp))⁻¹) ^ 2 + 10 ≤ GeneratedFunctionAlgebra.h := by
  intro C β₀ A a K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 c B
  refine ⟨6000 * |C| + 2, fun GeneratedFunctionAlgebra R hx => ?_⟩
  have hx1 : 1 ≤ GeneratedFunctionAlgebra.x := by have := abs_nonneg C; linarith
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  have h_loc_7203 : 1 ≤ 4 * (a + 30) := by linarith [R.parameter_nonneg]
  have tangent_size_one_of_height_axioms : 1 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    one_le_pow₀ (by exact_mod_cast R.base_prime.one_lt.le)
  have h_linIndep_34 : GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) ≤ R.Z :=
    le_trans (le_mul_of_one_le_left (Real.rpow_nonneg hx0.le _) tangent_size_one_of_height_axioms) R.power_product_le_z
  have h_loc_21712 : GeneratedFunctionAlgebra.x ≤ R.Z := by
    calc GeneratedFunctionAlgebra.x = GeneratedFunctionAlgebra.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 h_loc_7203
      _ ≤ R.Z := h_linIndep_34
  have h_loc_21661 : 6000 * |C| + 2 ≤ R.Z := le_trans hx h_loc_21712
  have h_ne_zero_1249 : 0 ≤ exists_aeval_compatible_specialization R.equivariant_residue_model R.supp := by
    unfold exists_aeval_compatible_specialization
    exact Finset.sum_nonneg fun p _ =>
      mul_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) (R.equivariant_residue_model p).exp_succ_sub_exp_nonneg
  have map_zeta_ratio : 1 ≤ R.Z := by linarith [R.number_field_measure_eq]
  have extension_size_le : |GeneratedFunctionAlgebra.w.extension_set_of_finset| ≤ R.Z := by
    rcases le_or_gt |GeneratedFunctionAlgebra.w.extension_set_of_finset| 1 with h | h
    · linarith
    · calc |GeneratedFunctionAlgebra.w.extension_set_of_finset| = |GeneratedFunctionAlgebra.w.extension_set_of_finset| ^ 1 := (pow_one _).symm
        _ ≤ |GeneratedFunctionAlgebra.w.extension_set_of_finset| ^ 10 := pow_le_pow_right₀ h.le (by norm_num)
        _ = GeneratedFunctionAlgebra.w.extension_set_of_finset ^ 10 := Even.pow_abs (by decide) _
        _ ≤ R.Z := R.extension_set_le
  have hh : R.Z ^ (10 * primitiveElementConstant_1 + 100) ≤ GeneratedFunctionAlgebra.h :=
    le_trans (pow_le_pow_right₀ map_zeta_ratio (by omega)) R.scale_pow_le_height
  have hI1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.I := by exact_mod_cast R.I_pos
  have h_mem_2399 : Real.sqrt GeneratedFunctionAlgebra.I ≤ GeneratedFunctionAlgebra.I := by
    calc Real.sqrt GeneratedFunctionAlgebra.I ≤ Real.sqrt ((GeneratedFunctionAlgebra.I : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = GeneratedFunctionAlgebra.I := Real.sqrt_sq (by linarith)
  have wed_100 : GeneratedFunctionAlgebra.x ^ 6 * Real.sqrt GeneratedFunctionAlgebra.I ≤ R.Z := by
    calc GeneratedFunctionAlgebra.x ^ 6 * Real.sqrt GeneratedFunctionAlgebra.I ≤ GeneratedFunctionAlgebra.x ^ 6 * GeneratedFunctionAlgebra.x ^ a :=
          mul_le_mul_of_nonneg_left (le_trans h_mem_2399 GeneratedFunctionAlgebra.mem_section_of_mem_ideal) (by positivity)
      _ = GeneratedFunctionAlgebra.x ^ ((6 : ℝ) + a) := by
          rw [Real.rpow_add hx0, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.parameter_nonneg])
      _ ≤ R.Z := h_linIndep_34
  exact log_error_of_large_height C R.Z GeneratedFunctionAlgebra.h (exists_aeval_compatible_specialization R.equivariant_residue_model R.supp) GeneratedFunctionAlgebra.x (Real.sqrt GeneratedFunctionAlgebra.I) GeneratedFunctionAlgebra.w.extension_set_of_finset primitiveElementConstant_1 R.number_field_measure_eq h_loc_21661 hx1 h_loc_21712
    h_ne_zero_1249 R.frobenius_scaled_sum_le extension_size_le hh (Real.sqrt_nonneg _) wed_100

end ExtendedRiemannHypothesis_1
