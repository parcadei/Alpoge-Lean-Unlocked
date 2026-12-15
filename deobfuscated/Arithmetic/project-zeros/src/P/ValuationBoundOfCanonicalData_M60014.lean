module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.ScaledCoordinateMeasure_M95856

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisAction_2

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem valuation_bound_of_canonical_data :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
      SmallRangeSequence GeneratedFunctionAlgebra.w R.sc' GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible GeneratedFunctionAlgebra.q ∧ SmallRangeSequence GeneratedFunctionAlgebra.w R.sc' GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible R.q' ∧
      (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) * R.q' ≤ R.sc'.τ * GeneratedFunctionAlgebra.q / 32 := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_arg_5990 _ eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  have hB' : 0 ≤ max B 0 := le_max_right _ _
  have h_le_8436 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  refine ⟨(128 * max B 0 + Real.log (Q : ℝ) + 2) ^ 4 + 8, fun GeneratedFunctionAlgebra R hx => ?_⟩
  have hS0 : 2 ≤ 128 * max B 0 + Real.log (Q : ℝ) + 2 := by linarith
  have h_le_3716 : (8 : ℝ) ≤ GeneratedFunctionAlgebra.x := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 128 * max B 0 + Real.log (Q : ℝ) + 2) 4]
  have hx1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x := by linarith
  have hx0 : (0 : ℝ) < GeneratedFunctionAlgebra.x := by linarith
  obtain ⟨s, hs0, h_le_1065⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 4 = GeneratedFunctionAlgebra.x := ⟨√(√GeneratedFunctionAlgebra.x), Real.sqrt_nonneg _, by
    calc √(√GeneratedFunctionAlgebra.x) ^ 4 = (√(√GeneratedFunctionAlgebra.x) ^ 2) ^ 2 := by ring
      _ = GeneratedFunctionAlgebra.x := by rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx0.le]⟩
  have hsS : 128 * max B 0 + Real.log (Q : ℝ) + 2 ≤ s := by
    by_contra hlt
    push_neg at hlt
    have := pow_lt_pow_left₀ hlt hs0 (by norm_num : (4 : ℕ) ≠ 0)
    linarith
  have spos : 0 < s := by linarith
  have h_lt_1079 : 0 ≤ Real.log GeneratedFunctionAlgebra.x := Real.log_nonneg hx1
  have exh_100 : Real.log GeneratedFunctionAlgebra.x ≤ 4 * s := by
    have h1 : Real.log GeneratedFunctionAlgebra.x = 4 * Real.log s := by rw [← h_le_1065, Real.log_pow]; norm_num
    have := Real.log_le_sub_one_of_pos spos
    linarith
  have hc1 : 1 ≤ c := le_trans R.one_le_height_constant R.height_constant_le
  have hT : (100 : ℝ) ≤ GeneratedFunctionAlgebra.sc.T := GeneratedFunctionAlgebra.sc.hundred_le_thirtieth_power
  have hme_102 : GeneratedFunctionAlgebra.sc.T ≤ GeneratedFunctionAlgebra.sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hh : GeneratedFunctionAlgebra.sc.T ≤ GeneratedFunctionAlgebra.h := le_trans hme_102 GeneratedFunctionAlgebra.exists_normal_closure_valuations.scale_pow_le_2
  have h_loc_16353 : GeneratedFunctionAlgebra.h ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have h_le_7992 : GeneratedFunctionAlgebra.h ≤ GeneratedFunctionAlgebra.sc.lo :=
    le_trans h_loc_16353 (le_trans (le_self_pow₀ (by nlinarith) (by omega)) GeneratedFunctionAlgebra.exists_normal_closure_valuations.lower_scale_ge)
  have h_le_1780 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.sc.lo := by linarith
  have h_le_6472 : GeneratedFunctionAlgebra.sc.lo ≤ GeneratedFunctionAlgebra.sc.Y := by
    obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := R.sc'.ω.S) (f := R.sc'.ω.w)
      (by rw [R.sc'.ω.sum_fiber_eq_sum_sigma]; norm_num)
    have hw := R.sc'.exists_computable_growth_exponent P hP
    rw [R.lower_scale_eq, R.Y'_eq] at hw
    linarith [hw.1, hw.2]
  have h_le_6454 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.sc.Y := by linarith
  have h_mem_1528 : (0 : ℝ) < GeneratedFunctionAlgebra.sc.Y := by linarith
  have h_le_2571 : 0 ≤ Real.log GeneratedFunctionAlgebra.sc.Y := Real.log_nonneg h_le_6454
  have h_loc_2689 : Real.log GeneratedFunctionAlgebra.sc.Y ≤ max B 0 * (4 * s) := by
    have h1 := GeneratedFunctionAlgebra.exists_normal_closure_valuations.log_scale_le_3
    have h2 : B * Real.log GeneratedFunctionAlgebra.x ≤ max B 0 * Real.log GeneratedFunctionAlgebra.x :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) h_lt_1079
    have h3 : max B 0 * Real.log GeneratedFunctionAlgebra.x ≤ max B 0 * (4 * s) := mul_le_mul_of_nonneg_left exh_100 hB'
    linarith
  have h_loc_13823 : (5 : ℝ) ≤ Q := by exact_mod_cast R.five_le_q
  have h_mem_1226 : (0 : ℝ) < GeneratedFunctionAlgebra.q := by exact_mod_cast Nat.pos_of_ne_zero GeneratedFunctionAlgebra.modulus_ne_zero.out
  have h_le_6923 : Real.exp (GeneratedFunctionAlgebra.x ^ 2) ≤ GeneratedFunctionAlgebra.q := by
    have := Real.exp_le_exp.mpr GeneratedFunctionAlgebra.sq_le_log
    rwa [Real.exp_log h_mem_1226] at this
  have parabolic_lie_automorphism_iff_real : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) ≤ GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 + 1 := by
    unfold ArithmeticEstimateData.minpoly_eq_of_monic_irreducible
    exact (Nat.ceil_lt_add_one (mul_nonneg hx0.le (sq_nonneg _))).le
  have hlo_102 : (Q : ℝ) * GeneratedFunctionAlgebra.sc.Y ^ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible + 4) ≤ GeneratedFunctionAlgebra.q := by
    refine le_trans ?_ h_le_6923
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have hMr : ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible + 4 : ℕ) : ℝ) ≤ s ^ 4 * (4 * s) ^ 2 + 5 := by
      have exc_100 : Real.log GeneratedFunctionAlgebra.x ^ 2 ≤ (4 * s) ^ 2 := pow_le_pow_left₀ h_lt_1079 exh_100 2
      have := mul_le_mul_of_nonneg_left exc_100 hx0.le
      push_cast
      rw [h_le_1065]
      linarith
    have height_bound_prod := mul_le_mul hMr h_loc_2689 h_le_2571 (by positivity)
    have hx2 : GeneratedFunctionAlgebra.x ^ 2 = s ^ 8 := by rw [← h_le_1065]; ring
    have e1 : s ^ 7 * (128 * max B 0 + Real.log (Q : ℝ) + 2) ≤ s ^ 7 * s :=
      mul_le_mul_of_nonneg_left hsS (by positivity)
    have hs1 : 1 ≤ s := by linarith
    have h7 : s ≤ s ^ 7 := le_self_pow₀ hs1 (by norm_num)
    have e2 : max B 0 * s ≤ max B 0 * s ^ 7 := mul_le_mul_of_nonneg_left h7 hB'
    have spe_100 : Real.log (Q : ℝ) * 1 ≤ Real.log (Q : ℝ) * s ^ 7 :=
      mul_le_mul_of_nonneg_left (by linarith) h_le_8436
    have hP : Real.log (Q : ℝ) + (s ^ 4 * (4 * s) ^ 2 + 5) * (max B 0 * (4 * s)) ≤ s ^ 8 := by
      nlinarith [mul_nonneg hB' hs0, pow_nonneg hs0 7]
    linarith
  have h_loc_816 : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n := by simp [AuxiliaryParameterBounds.q']
  have h_loc_12463 : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
  have h_loc_1238 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.sc.lo ^ 3 := one_le_pow₀ h_le_1780
  have h_loc_10235 : (R.q' : ℝ) * GeneratedFunctionAlgebra.sc.lo ^ 3 ≤ GeneratedFunctionAlgebra.q := by rw [h_loc_816]; exact R.scale_product_le
  have h_le_5184 : (R.q' : ℝ) ≤ GeneratedFunctionAlgebra.q := by nlinarith
  have hd : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) ≤ GeneratedFunctionAlgebra.x := by
    have hdc : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) ≤ GeneratedFunctionAlgebra.w.extension_set_of_finset := GeneratedFunctionAlgebra.w.radial_contraction.finite_conjugates_of_integral_tuple
    have nonvanishing_on_closed_ball_of_frequently := GeneratedFunctionAlgebra.exists_normal_closure_valuations.extension_set_le
    have h_le_2154 : Real.log GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x := by linarith [Real.log_le_sub_one_of_pos hx0]
    rcases le_or_gt 1 GeneratedFunctionAlgebra.w.extension_set_of_finset with h1 | h1
    · have : GeneratedFunctionAlgebra.w.extension_set_of_finset ≤ GeneratedFunctionAlgebra.w.extension_set_of_finset ^ 10 := le_self_pow₀ h1 (by norm_num)
      linarith
    · linarith
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card GeneratedFunctionAlgebra.w.D := Nat.cast_nonneg _
  have h_le_1028 : GeneratedFunctionAlgebra.x ^ 4 ≤ (R.q₀ : ℝ) := by
    have hE : (4 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith [R.parameter_nonneg]) (Nat.cast_nonneg _)
      linarith [R.parameter_nonneg]
    calc GeneratedFunctionAlgebra.x ^ 4 = GeneratedFunctionAlgebra.x ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ GeneratedFunctionAlgebra.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_le_rpow_of_exponent_le hx1 (by exact_mod_cast hE)
      _ ≤ R.q₀ := R.generator_pow_le_threshold
  have map_zeta_ratio : (1 : ℝ) ≤ R.Z := by linarith [R.number_field_measure_eq]
  have h_loc_607 : (R.q₀ : ℝ) ≤ R.Z := by
    have tan_101 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.base_prime.one_lt.le
    have hg : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have hq : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := le_self_pow₀ tan_101 (by omega)
    have hxp : 1 ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) :=
      Real.one_le_rpow hx1 (by linarith [R.parameter_nonneg])
    have := R.power_product_le_z
    nlinarith [mul_le_mul_of_nonneg_left hxp (by linarith : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)))]
  have h_loc_6340 : 1 ≤ eq_zero_of_forall_lie_eq_zero := by
    by_contra h0
    have h_loc_23187 : eq_zero_of_forall_lie_eq_zero = 0 := by omega
    have := R.sc'.hundred_le_thirtieth_power
    have key : ∀ n : ℕ, n = 0 → R.Z ^ n = 1 := fun n hn => by rw [hn, pow_zero]
    rw [R.scale_eq_pow, key eq_zero_of_forall_lie_eq_zero h_loc_23187] at this
    norm_num at this
  have hZT : R.Z ≤ R.sc'.T := by rw [R.scale_eq_pow]; exact le_self_pow₀ map_zeta_ratio (by omega)
  have h_loc_23701 : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) * Real.log GeneratedFunctionAlgebra.q ≤ R.sc'.T := by
    have hl := GeneratedFunctionAlgebra.log_modulus_le
    have h_lt_1202 : 0 ≤ Real.log GeneratedFunctionAlgebra.q := le_trans (sq_nonneg _) GeneratedFunctionAlgebra.sq_le_log
    have h1 : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) * Real.log GeneratedFunctionAlgebra.q ≤ GeneratedFunctionAlgebra.x * (2 * GeneratedFunctionAlgebra.x ^ 2) :=
      mul_le_mul hd hl h_lt_1202 hx0.le
    have h2 : GeneratedFunctionAlgebra.x * (2 * GeneratedFunctionAlgebra.x ^ 2) ≤ GeneratedFunctionAlgebra.x ^ 4 :=
      calc GeneratedFunctionAlgebra.x * (2 * GeneratedFunctionAlgebra.x ^ 2) = 2 * GeneratedFunctionAlgebra.x ^ 3 := by ring
        _ ≤ GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ 3 := mul_le_mul_of_nonneg_right   (by linarith) (by positivity)
        _ = GeneratedFunctionAlgebra.x ^ 4 := by ring
    linarith
  have h_le_4947 : GeneratedFunctionAlgebra.sc.Y ^ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * GeneratedFunctionAlgebra.sc.lo ^ 4 ≤ GeneratedFunctionAlgebra.sc.Y ^ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible + 4) := by
    rw [pow_add]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h_le_6472 4) (by positivity)
  have h_le_2296 : GeneratedFunctionAlgebra.sc.Y ^ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * GeneratedFunctionAlgebra.sc.lo ≤ GeneratedFunctionAlgebra.sc.Y ^ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * GeneratedFunctionAlgebra.sc.lo ^ 4 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ h_le_1780 (by norm_num)) (by positivity)
  have h_loc_23769 : GeneratedFunctionAlgebra.sc.Y ^ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible + 4) ≤ (Q : ℝ) * GeneratedFunctionAlgebra.sc.Y ^ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible + 4) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have h_ne_zero_145 : (Q : ℝ) * (GeneratedFunctionAlgebra.sc.Y ^ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * GeneratedFunctionAlgebra.sc.lo ^ 4) ≤ GeneratedFunctionAlgebra.q :=
    le_trans (mul_le_mul_of_nonneg_left h_le_4947 (by linarith)) hlo_102
  unfold SmallRangeSequence
  rw [R.Y'_eq, R.lower_scale_eq]
  refine ⟨⟨by linarith, h_loc_23701⟩, ⟨?_, ?_⟩, ?_⟩
  ·
    have hmax := R.q_lt_scale_product
    have h_loc_1783 : (GeneratedFunctionAlgebra.q : ℝ) < R.q' * ((Q : ℝ) * GeneratedFunctionAlgebra.sc.lo ^ 3) := by
      rw [h_loc_816]; calc (GeneratedFunctionAlgebra.q : ℝ) < (Q : ℝ) ^ (R.r' + 1) * (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n * GeneratedFunctionAlgebra.sc.lo ^ 3 := hmax
        _ = _ := by ring
    have hlhs : GeneratedFunctionAlgebra.sc.Y ^ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * GeneratedFunctionAlgebra.sc.lo * ((Q : ℝ) * GeneratedFunctionAlgebra.sc.lo ^ 3) ≤ GeneratedFunctionAlgebra.q := by
      have : GeneratedFunctionAlgebra.sc.Y ^ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * GeneratedFunctionAlgebra.sc.lo * ((Q : ℝ) * GeneratedFunctionAlgebra.sc.lo ^ 3) =
          (Q : ℝ) * (GeneratedFunctionAlgebra.sc.Y ^ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * GeneratedFunctionAlgebra.sc.lo ^ 4) := by ring
      rw [this]
      exact h_ne_zero_145
    exact (lt_of_mul_lt_mul_right (lt_of_le_of_lt hlhs h_loc_1783) (by positivity)).le
  · have := Real.log_le_log h_loc_12463 h_le_5184
    have hl : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) * Real.log R.q' ≤ (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) * Real.log GeneratedFunctionAlgebra.q :=
      mul_le_mul_of_nonneg_left this has_matrix_derivative_at_ratio
    linarith
  ·
    have h_loc_2028 := R.weight_condition_1
    have h_loc_13544 : R.finite_ball_data.β⁻¹ ≤ R.sc'.τ := h_loc_2028.1.1.2
    have h_lt_1326 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.base_prime.pos
    have h_lt_1018 : 0 < R.finite_ball_data.β := by
      refine lt_of_lt_of_le ?_ R.ratio_le_beta
      have : 0 < GeneratedFunctionAlgebra.h := by linarith
      positivity
    have h_loc_11299 := R.beta_le
    have h32 : 32 * GeneratedFunctionAlgebra.x ^ 2 ≤ (R.q₀ : ℝ) ^ 2 := by
      have hx2 : (32 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ 2 := by
        have := mul_le_mul h_le_3716 h_le_3716 (by norm_num) hx0.le
        nlinarith
      have e1 : 32 * GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ 4 :=
        calc 32 * GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ 2 * GeneratedFunctionAlgebra.x ^ 2 := mul_le_mul_of_nonneg_right hx2 (sq_nonneg _)
          _ = GeneratedFunctionAlgebra.x ^ 4 := by ring
      have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.base_prime.one_lt.le
      exact le_trans e1 (le_trans h_le_1028 (le_self_pow₀ tangent_size_one_of_height_axioms (by norm_num)))
    have h_le_1161 : 0 ≤ GeneratedFunctionAlgebra.h := by linarith
    have h_le_8096 : R.finite_ball_data.β * (32 * GeneratedFunctionAlgebra.x) ≤ GeneratedFunctionAlgebra.h := by
      have : GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x / (R.q₀ : ℝ) ^ 2 * (32 * GeneratedFunctionAlgebra.x) ≤ GeneratedFunctionAlgebra.h := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h32 h_le_1161]
      nlinarith [mul_le_mul_of_nonneg_right h_loc_11299 (by linarith : (0 : ℝ) ≤ 32 * GeneratedFunctionAlgebra.x)]
    have h_le_5916 : GeneratedFunctionAlgebra.h ≤ GeneratedFunctionAlgebra.sc.lo ^ 3 := le_trans h_le_7992 (le_self_pow₀ h_le_1780 (by norm_num))
    have h_loc_1654 : 32 * (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) * R.q' * R.finite_ball_data.β ≤ GeneratedFunctionAlgebra.q := by
      have h1 : 32 * (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) * R.q' * R.finite_ball_data.β ≤ R.q' * (R.finite_ball_data.β * (32 * GeneratedFunctionAlgebra.x)) := by
        nlinarith [mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 32 * R.q' * R.finite_ball_data.β)]
      have h2 : (R.q' : ℝ) * (R.finite_ball_data.β * (32 * GeneratedFunctionAlgebra.x)) ≤ R.q' * GeneratedFunctionAlgebra.sc.lo ^ 3 :=
        mul_le_mul_of_nonneg_left (le_trans h_le_8096 h_le_5916) h_loc_12463.le
      linarith
    have h3 : 32 * (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) * R.q' ≤ GeneratedFunctionAlgebra.q / R.finite_ball_data.β := by
      rw [le_div_iff₀ h_lt_1018]; exact h_loc_1654
    have h4 : GeneratedFunctionAlgebra.q / R.finite_ball_data.β ≤ R.sc'.τ * GeneratedFunctionAlgebra.q := by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right h_loc_13544 h_mem_1226.le
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 32)]
    linarith

end ExtendedRiemannHypothesis_1.GaloisAction_2
