module

public import P.HypersurfacePresentationInr_M57269
public import P.LeExpShiftIffMulLeExp_M22597
public import P.ScaleIndexLe_M03445
public import P.MulVolumeBallLeLintegralOfCircleAverag_M76719

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace LocalFieldMeasures.NumberFieldLattice

theorem eventually_mul_log_le_sq (C : ℝ) (hC : 0 ≤ C) :
    ∃ x₂ : ℝ, 4 ≤ x₂ ∧ ∀ x : ℝ, x₂ ≤ x → (x + 2) * (C * Real.log x) ≤ x ^ 2 := by
  refine ⟨max 4 ((4 * C) ^ 2), le_max_left _ _, fun x hx => ?_⟩
  have h_le_4468 : 4 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 ≤ x := by linarith
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
  have exh_100 : Real.log x ≤ 2 * Real.sqrt x := by
    have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith))
    rw [Real.log_sqrt hx0] at h1
    linarith
  have hsC : 4 * C ≤ Real.sqrt x := by
    calc 4 * C = Real.sqrt ((4 * C) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt ((le_max_right _ _).trans hx)
  calc (x + 2) * (C * Real.log x) ≤ (2 * x) * (C * (2 * Real.sqrt x)) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left exh_100 hC)
          (mul_nonneg hC (Real.log_nonneg (by linarith))) (by linarith)
    _ = 4 * C * Real.sqrt x * x := by ring
    _ ≤ Real.sqrt x * Real.sqrt x * x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsC hs0) hx0
    _ = x ^ 2 := by rw [hss]; ring

theorem auxiliary_arithmetic_estimate (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ (bi : Fin GeneratedFunctionAlgebra.I × Fin R.exists_denominator_dual_derivation_basis) (τ : L ≃ₐ[ℚ] L),
      Nonempty (haveI := GeneratedFunctionAlgebra.modulus_ne_zero; GeneratedFunctionAlgebra.w.EquivariantApproximation R.sc'.ω τ GeneratedFunctionAlgebra.q GeneratedFunctionAlgebra.sc.n (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S (.inr bi)) τ)
        (GeneratedFunctionAlgebra.x ^ ((a + 12) * cH)) (GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x ^ (-(10 * a + 79))) (GeneratedFunctionAlgebra.x ^ (-(20 * (a + 12)))) R.sc'.τ
        (GeneratedFunctionAlgebra.x ^ (-(20 * (a + 12))))) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := LocalFieldMeasures.NumberFieldMeasure_14.eventually_auxiliary_arithmetic_bound (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_arg_5990 h_arg_5637 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₀ h_arg_5990 h_arg_5637 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₂, h_arg_11505, hx₂⟩ := eventually_mul_log_le_sq (max B 0) (le_max_right _ _)
  refine ⟨max x₁ x₂, fun GeneratedFunctionAlgebra R hx bi τ => ?_⟩
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  obtain ⟨g, h_arg_6682, h_arg_3112, h_loc_8429, hgexp, h_arg_2061⟩ := hx₁ GeneratedFunctionAlgebra R ((le_max_left _ _).trans hx) bi
  have ha₀ : GeneratedFunctionAlgebra.a₀ = GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x := rfl
  rw [ha₀] at h_arg_6682 h_arg_3112
  have hxx : x₂ ≤ GeneratedFunctionAlgebra.x := (le_max_right _ _).trans hx
  have h_le_4468 : 4 ≤ GeneratedFunctionAlgebra.x := h_arg_11505.trans hxx
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  have hx1 : 1 ≤ GeneratedFunctionAlgebra.x := by linarith
  have ha := R.parameter_nonneg
  have hS := GeneratedFunctionAlgebra.exists_normal_closure_valuations
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = GeneratedFunctionAlgebra.x ^ (a + 12) := ⟨_, rfl⟩
  have h_loc_6446 : GeneratedFunctionAlgebra.x ≤ T := by
    rw [hT]
    calc GeneratedFunctionAlgebra.x = GeneratedFunctionAlgebra.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ GeneratedFunctionAlgebra.x ^ (a + 12) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hx12 : GeneratedFunctionAlgebra.x ^ (12 : ℕ) ≤ T := by
    rw [hT, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have pol_110 : 1 ≤ T := hx1.trans h_loc_6446
  have h_loc_22210 : 100 ≤ T := by
    have : (100 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (12 : ℕ) :=
      calc (100 : ℝ) ≤ 4 ^ 12 := by norm_num
        _ ≤ GeneratedFunctionAlgebra.x ^ 12 := pow_le_pow_left₀ (by norm_num) h_le_4468 12
    linarith
  have h_le_8449 : 2 * GeneratedFunctionAlgebra.x ^ 2 ≤ T := by
    have h : (2 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ 10 :=
      calc (2 : ℝ) ≤ 4 ^ 10 := by norm_num
        _ ≤ GeneratedFunctionAlgebra.x ^ 10 := pow_le_pow_left₀ (by norm_num) h_le_4468 10
    have : 2 * GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ (12 : ℕ) :=
      calc 2 * GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ 10 * GeneratedFunctionAlgebra.x ^ 2 := mul_le_mul_of_nonneg_right h (by positivity)
        _ = GeneratedFunctionAlgebra.x ^ 12 := by ring
    linarith
  have h_loc_7910 : ∀ k : ℕ, GeneratedFunctionAlgebra.x ^ ((a + 12) * (k : ℝ)) = T ^ k := fun k => by
    rw [hT, Real.rpow_mul hx0.le, Real.rpow_natCast]
  have h_loc_19907 : GeneratedFunctionAlgebra.x ^ (-(20 * (a + 12))) = (T ^ 20)⁻¹ := by
    have e : (-(20 * (a + 12)) : ℝ) = -((a + 12) * ((20 : ℕ) : ℝ)) := by push_cast; ring
    rw [e, Real.rpow_neg hx0.le, h_loc_7910]
  have h_loc_14375 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.base_prime.pos
  have h_le_4740 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.base_prime.one_lt.le
  have h_loc_5393 : T ^ cH * GeneratedFunctionAlgebra.x ^ (10 * (a + 8)) ≤ R.q₀ := by
    rw [← h_loc_7910 cH, ← Real.rpow_add hx0]
    exact R.generator_pow_le_threshold
  have h_le_3716 : 1 ≤ GeneratedFunctionAlgebra.x ^ (10 * (a + 8)) := Real.one_le_rpow hx1 (by linarith)
  have h_le_5152 : 1 ≤ T ^ cH := one_le_pow₀ pol_110
  have h_loc_2425 : T ^ cH ≤ R.q₀ := le_trans (le_mul_of_one_le_right (le_trans zero_le_one h_le_5152) h_le_3716) h_loc_5393
  have h_le_3913 : T ≤ T ^ cH := le_self_pow₀ pol_110 (Nat.one_le_iff_ne_zero.mp R.one_le_height_constant)
  have hxq : GeneratedFunctionAlgebra.x ≤ R.q₀ := h_loc_6446.trans (h_le_3913.trans h_loc_2425)
  have h_le_3969 : T ≤ GeneratedFunctionAlgebra.sc.T := by
    have hp : T ^ (cH + 1) ≤ GeneratedFunctionAlgebra.sc.T := by rw [hT]; exact R.iterated_pow_le_scale
    exact (le_self_pow₀ pol_110 (Nat.succ_ne_zero cH)).trans hp
  have h_loc_24336 := GeneratedFunctionAlgebra.sc.hundred_le_thirtieth_power
  have hc : cH ≤ c := R.height_constant_le
  have h_le_3732 : 1 ≤ GeneratedFunctionAlgebra.h := le_trans (one_le_pow₀ (by linarith)) hS.scale_pow_le_2
  have map_zeta_ratio : 1 ≤ R.Z := by linarith [R.number_field_measure_eq]
  have h_loc_2215 : R.Z ≤ GeneratedFunctionAlgebra.h := le_trans (le_self_pow₀ map_zeta_ratio (by omega)) R.scale_pow_le_height
  have hcard : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_loc_23255 : (R.q₀ : ℝ) ^ 10 ≤ R.Z :=
    calc (R.q₀ : ℝ) ^ 10 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := pow_le_pow_right₀ h_le_4740 (by omega)
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx1 (by linarith))
      _ ≤ R.Z := R.power_product_le_z
  have h_loc_22088 : T ^ cH ≤ g.β := by
    refine le_trans ?_ h_arg_6682
    rw [le_div_iff₀ (by positivity)]
    calc T ^ cH * (R.q₀ : ℝ) ^ 3 ≤ R.q₀ * (R.q₀ : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h_loc_2425 (by positivity)
      _ = (R.q₀ : ℝ) ^ 4 := by ring
      _ ≤ (R.q₀ : ℝ) ^ 10 := pow_le_pow_right₀ h_le_4740 (by norm_num)
      _ ≤ R.Z := h_loc_23255
      _ ≤ GeneratedFunctionAlgebra.h := h_loc_2215
      _ ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x := le_mul_of_one_le_right (by linarith) hx1
  have h_le_8096 : g.β ≤ GeneratedFunctionAlgebra.h := h_arg_3112.trans (by
    rw [div_le_iff₀ h_loc_14375]
    exact mul_le_mul_of_nonneg_left hxq (by linarith))
  have h_mem_2083 : g.β * T ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.sc.T := mul_le_mul h_le_8096 h_le_3969 (by linarith) (by linarith)
  have ten_101 : (g.β * T) ^ cH ≤ (GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.sc.T) ^ c :=
    (pow_le_pow_left₀ (mul_nonneg g.beta_condition.le (by linarith)) h_mem_2083 cH).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h_le_3732 (by linarith)) hc)
  have h_le_4613 : T ^ cH ≤ GeneratedFunctionAlgebra.sc.T ^ c :=
    (pow_le_pow_left₀ (by linarith) h_le_3969 cH).trans (pow_le_pow_right₀ (by linarith) hc)
  have hinv : (GeneratedFunctionAlgebra.sc.T ^ c)⁻¹ ≤ (T ^ cH)⁻¹ := inv_anti₀ (lt_of_lt_of_le zero_lt_one h_le_5152) h_le_4613
  have extension_size_le : GeneratedFunctionAlgebra.w.extension_set_of_finset ^ 10 ≤ T := by
    have := Real.log_le_sub_one_of_pos hx0
    linarith [hS.extension_set_le]
  have hY := com_125.GaloisFamily.ultrascale_lower_bounds GeneratedFunctionAlgebra.sc
  have hn : (GeneratedFunctionAlgebra.sc.n : ℝ) < GeneratedFunctionAlgebra.x + 1 := by rw [hS.n_eq]; exact Nat.ceil_lt_add_one hx0.le
  have h_le_6189 : 0 ≤ Real.log GeneratedFunctionAlgebra.sc.Y := Real.log_nonneg (by linarith [hY.2])
  have h_lt_1079 : 0 ≤ Real.log GeneratedFunctionAlgebra.x := Real.log_nonneg hx1
  have h_loc_10315 : Real.log GeneratedFunctionAlgebra.sc.Y ≤ max B 0 * Real.log GeneratedFunctionAlgebra.x :=
    hS.log_scale_le_3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_lt_1079)
  have hn1 : ((GeneratedFunctionAlgebra.sc.n : ℝ) + 1) * Real.log GeneratedFunctionAlgebra.sc.Y ≤ GeneratedFunctionAlgebra.x ^ 2 :=
    (mul_le_mul (by linarith) h_loc_10315 h_le_6189 (by linarith)).trans (hx₂ _ hxx)
  have h_loc_25213 : (GeneratedFunctionAlgebra.sc.n : ℝ) * Real.log GeneratedFunctionAlgebra.sc.Y ≤ T := by
    have e : ((GeneratedFunctionAlgebra.sc.n : ℝ) + 1) * Real.log GeneratedFunctionAlgebra.sc.Y = GeneratedFunctionAlgebra.sc.n * Real.log GeneratedFunctionAlgebra.sc.Y + Real.log GeneratedFunctionAlgebra.sc.Y := by ring
    nlinarith [sq_nonneg GeneratedFunctionAlgebra.x]
  have tan_101 : (0 : ℝ) < GeneratedFunctionAlgebra.q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne GeneratedFunctionAlgebra.q)
  have h_loc_13118 : GeneratedFunctionAlgebra.sc.Y ^ (GeneratedFunctionAlgebra.sc.n + 1) ≤ GeneratedFunctionAlgebra.q := by
    rw [← Real.log_le_log_iff (pow_pos (by linarith [hY.2]) _) tan_101, Real.log_pow]
    push_cast
    linarith [GeneratedFunctionAlgebra.sq_le_log]
  have h_le_7685 : (g.β * T) ^ cH ≤ GeneratedFunctionAlgebra.sc.Y := (ten_101.trans hS.lower_scale_ge).trans hY.1
  have h_loc_4191 : GeneratedFunctionAlgebra.sc.Y ^ GeneratedFunctionAlgebra.sc.n * (g.β * T) ^ cH ≤ GeneratedFunctionAlgebra.q :=
    calc GeneratedFunctionAlgebra.sc.Y ^ GeneratedFunctionAlgebra.sc.n * (g.β * T) ^ cH ≤ GeneratedFunctionAlgebra.sc.Y ^ GeneratedFunctionAlgebra.sc.n * GeneratedFunctionAlgebra.sc.Y :=
          mul_le_mul_of_nonneg_left h_le_7685 (pow_nonneg (by linarith [hY.2]) _)
      _ = GeneratedFunctionAlgebra.sc.Y ^ (GeneratedFunctionAlgebra.sc.n + 1) := (pow_succ _ _).symm
      _ ≤ GeneratedFunctionAlgebra.q := h_loc_13118
  have h_le_6923 : (GeneratedFunctionAlgebra.q : ℝ) ≤ Real.exp T :=
    calc (GeneratedFunctionAlgebra.q : ℝ) = Real.exp (Real.log GeneratedFunctionAlgebra.q) := (Real.exp_log tan_101).symm
      _ ≤ Real.exp T := Real.exp_le_exp.2 (GeneratedFunctionAlgebra.log_modulus_le.trans h_le_8449)
  let sc₁ := GeneratedFunctionAlgebra.sc.restrict_ultrascale T h_loc_25213 h_loc_22210 h_le_3969
  have hW : GeneratedFunctionAlgebra.w.finite_ball_scale_bound cH sc₁ g sc₁.T := by
    refine ⟨⟨?_, hgexp.trans (show (2 : ℝ) ≤ T by linarith), h_loc_22088, ten_101.trans hS.lower_scale_ge, ten_101.trans hS.bound_trans_eq, hS.valuation_identity,
      fun P hP => ⟨(hS.thin P hP).1, (hS.thin P hP).2.trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hinv) (Nat.cast_nonneg _))⟩, hS.scale_bounds_1⟩,
      com_125.Field.Quantitative_1.FlatUltrafilterModel.parameter_size_condition.mono GeneratedFunctionAlgebra.w hinv hS.index_condition_1, extension_size_le⟩
    show (g.K : ℝ) ≤ T
    rw [hT]
    exact h_loc_8429
  obtain ⟨ζ⟩ := R.exists_uniform_witt_lifts τ sc₁ g hW (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S (.inr bi)) τ) GeneratedFunctionAlgebra.q (h_arg_2061 τ).1 (h_arg_2061 τ).2.1 (h_arg_2061 τ).2.2
    h_loc_4191 h_le_6923
  have h_le_6995 : 100 ≤ R.sc'.T := R.sc'.hundred_le_thirtieth_power
  have hlo_132 : 0 < R.sc'.T := by linarith
  have h_loc_6340 : 1 ≤ eq_zero_of_forall_lie_eq_zero := by
    rcases Nat.eq_zero_or_pos eq_zero_of_forall_lie_eq_zero with h0 | h0
    · have h1 : R.Z ^ eq_zero_of_forall_lie_eq_zero = 1 := by
        rw [show R.Z ^ eq_zero_of_forall_lie_eq_zero = R.Z ^ 0 from congrArg (R.Z ^ ·) h0, pow_zero]
      linarith [R.scale_eq_pow]
    · exact h0
  have h_le_5802 : R.Z ≤ R.sc'.T := by
    rw [R.scale_eq_pow]
    exact le_self_pow₀ map_zeta_ratio (by omega)
  have lie_bracket_eq_zero_of_ne : R.sc'.e ≤ (R.sc'.T ^ 4)⁻¹ := by
    rw [R.e'_eq]
    exact inv_anti₀ (pow_pos hlo_132 4) (pow_le_pow_right₀ (by linarith) R.four_le_parameter)
  have hτ' : R.sc'.τ ≤ (R.sc'.T ^ 20)⁻¹ := by
    have eva_108 : R.sc'.T ≠ 0 := hlo_132.ne'
    calc R.sc'.τ ≤ (R.sc'.e / R.sc'.T) ^ 4 := R.sc'.tau_eq_1
      _ ≤ ((R.sc'.T ^ 4)⁻¹ / R.sc'.T) ^ 4 :=
          pow_le_pow_left₀ (div_nonneg R.sc'.ramification_index_pos.le hlo_132.le) (div_le_div_of_nonneg_right lie_bracket_eq_zero_of_ne hlo_132.le) 4
      _ = (R.sc'.T ^ 20)⁻¹ := by field_simp
  have h_ne_zero_1243 : T ^ 10 ≤ R.sc'.T :=
    (pow_le_pow_left₀ (by linarith) (h_le_3913.trans h_loc_2425) 10).trans (h_loc_23255.trans h_le_5802)
  have h_loc_15676 : T ^ (4 * 20 + 4) ≤ R.sc'.T ^ 20 :=
    calc T ^ (4 * 20 + 4) ≤ T ^ (10 * 20) := pow_le_pow_right₀ pol_110 (by norm_num)
      _ = (T ^ 10) ^ 20 := pow_mul _ _ _
      _ ≤ R.sc'.T ^ 20 := pow_le_pow_left₀ (pow_nonneg (by linarith) _) h_ne_zero_1243 20
  have hτ : R.sc'.τ ≤ (T ^ (4 * 20 + 4))⁻¹ :=
    hτ'.trans (inv_anti₀ (pow_pos (by linarith) _) h_loc_15676)
  have hxe : GeneratedFunctionAlgebra.x ^ (-(10 * a + 79)) * GeneratedFunctionAlgebra.x ^ (10 * (a + 8)) = GeneratedFunctionAlgebra.x := by
    rw [← Real.rpow_add hx0, show -(10 * a + 79) + 10 * (a + 8) = (1 : ℝ) by ring, Real.rpow_one]
  have hB : g.β * T ^ cH ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x ^ (-(10 * a + 79)) :=
    calc g.β * T ^ cH ≤ (GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x / R.q₀) * T ^ cH :=
          mul_le_mul_of_nonneg_right h_arg_3112 (pow_nonneg (by linarith) _)
      _ ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x ^ (-(10 * a + 79)) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ h_loc_14375]
          calc GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x * T ^ cH
              = GeneratedFunctionAlgebra.h * (GeneratedFunctionAlgebra.x ^ (-(10 * a + 79)) * (T ^ cH * GeneratedFunctionAlgebra.x ^ (10 * (a + 8)))) := by
                rw [show GeneratedFunctionAlgebra.x ^ (-(10 * a + 79)) * (T ^ cH * GeneratedFunctionAlgebra.x ^ (10 * (a + 8))) =
                  T ^ cH * (GeneratedFunctionAlgebra.x ^ (-(10 * a + 79)) * GeneratedFunctionAlgebra.x ^ (10 * (a + 8))) by ring, hxe]
                ring
            _ ≤ GeneratedFunctionAlgebra.h * (GeneratedFunctionAlgebra.x ^ (-(10 * a + 79)) * R.q₀) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left h_loc_5393 (Real.rpow_nonneg hx0.le _)) (by linarith)
            _ = GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x ^ (-(10 * a + 79)) * R.q₀ := by ring
  rw [R.omega_eq_1]
  obtain ⟨ζ', -⟩ := com_125.Field.Quantitative_1.FlatUltrafilterModel.EquivariantApproximation.mono GeneratedFunctionAlgebra.w ζ (h_loc_7910 cH).ge hB h_loc_19907.ge hτ h_loc_19907.ge
  exact ⟨ζ'⟩

end LocalFieldMeasures.NumberFieldLattice

end ExtendedRiemannHypothesis_1
