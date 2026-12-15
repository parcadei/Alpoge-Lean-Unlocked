module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.InertiaActionOfFiniteOrder_M57494
public import P.ExistsUniformDifferentialPointBound_M92226
public import P.CardBasisEqCardAut_M09991
public import P.UniformizationOfCompatibility_M82972
public import P.GrowthLeOfPowerBound_M68632
public import P.OneLeScale_M59877

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem AuxiliaryParameterBounds.primitive_element_lower_bound :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses →
      (R.padic_family_element X).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ (R.differential_coordinate_value X SiegelGeometryCoreHypotheses).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ (R.joint_observable_filtration X SiegelGeometryCoreHypotheses).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
      (∀ v : R.supp → Fin GeneratedFunctionAlgebra.I → BlowupSequenceOpenCover.PrimeSumParameters_1 L, (∀ p b, (R.L' p).witt_root_prime_sum_condition GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1) (v p b)) →
        ∀ p : R.supp, (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses).mul_volume_ball_le_lintegral_of_circle_average = 0) ∧
      isi_100 (R.padic_family_element X ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ^ 2 ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 ∧ isi_100 (R.joint_observable_filtration X SiegelGeometryCoreHypotheses) ^ 2 ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hc₁⟩ := GaloisAction_2.inertia_action_of_finite_order (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, hc₂⟩ := GaloisAction_2.exists_uniform_differential_point_bound (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun h_arg_5990 h_arg_5637 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₁ h_arg_5990 (le_of_max_le_left h_arg_5637) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₂, hx₂⟩ := hc₂ h_arg_5990 (le_of_max_le_right h_arg_5637) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₃, hx₃⟩ := Filter.eventually_atTop.1
    ((Real.isLittleO_pow_log_id_atTop (n := 3)).bound (c := 1 / (3 * |B| + 1)) (by positivity))
  obtain ⟨x₄, h_loc_5082⟩ := Filter.eventually_atTop.1
    ((Real.isLittleO_pow_log_id_atTop (n := 3)).bound (c := 1 / (32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * eq_zero_of_forall_lie_eq_zero *
      |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))| *
      |6 + 2 * ((a + 12) * cH + 10 * (a + 8))| + 1)) (by positivity))
  refine ⟨max (max x₄ (16 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * |6 + 2 * ((a + 12) * cH + 10 * (a + 8))|))
    (max (max x₁ x₂) (max (max 3 x₃) (2 * Fintype.card (L ≃ₐ[ℚ] L) * (6 + 2 * ((a + 12) * cH + 10 * (a + 8)))))),
    fun GeneratedFunctionAlgebra R hx X SiegelGeometryCoreHypotheses h_le_664 => ?_⟩
  have h_loc_6434 := le_of_max_le_left hx
  replace hx := le_of_max_le_right hx
  have hxd : 2 * Fintype.card (L ≃ₐ[ℚ] L) * (6 + 2 * ((a + 12) * cH + 10 * (a + 8))) ≤ GeneratedFunctionAlgebra.x :=
    le_trans (le_max_right _ _) (le_of_max_le_right hx)
  replace hx : max (max x₁ x₂) (max 3 x₃) ≤ GeneratedFunctionAlgebra.x :=
    max_le (le_of_max_le_left hx) (le_trans (le_max_left _ _) (le_of_max_le_right hx))
  have hx3 : (3 : ℝ) ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_left _ _) (le_of_max_le_right hx)
  have h_le_7569 : x₃ ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_right _ _) (le_of_max_le_right hx)
  have hT := hx₁ GeneratedFunctionAlgebra R (le_trans (le_max_left _ _) (le_of_max_le_left hx))
  have hS := hx₂ GeneratedFunctionAlgebra R (le_trans (le_max_right _ _) (le_of_max_le_left hx))
  have hx1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x := by linarith
  have exh_100 : 0 ≤ Real.log GeneratedFunctionAlgebra.x := Real.log_nonneg hx1
  have h_loc_23286 : Real.log GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have parabolic_lie_automorphism_iff_real : GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ 3 := by
    have : Real.log GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ 2 := pow_le_pow_left₀ exh_100 h_loc_23286 2
    nlinarith
  have h1 : 1 ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := by
    show 1 ≤ ⌈GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2⌉₊
    have hl : 0 < Real.log GeneratedFunctionAlgebra.x := Real.log_pos (by linarith)
    exact Nat.one_le_iff_ne_zero.2 (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have h2 : GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ≤ R.sc'.n := by
    rw [R.n'_eq]
    apply Nat.ceil_mono
    have tan_101 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.base_prime.one_lt.le)
    have hxp : GeneratedFunctionAlgebra.x ^ (3 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.parameter_nonneg])
    have h3 : GeneratedFunctionAlgebra.x ^ (3 : ℝ) = GeneratedFunctionAlgebra.x ^ 3 := by exact_mod_cast Real.rpow_natCast GeneratedFunctionAlgebra.x 3
    have hpos : 0 ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := Real.rpow_nonneg (by linarith) _
    calc GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ 3 := parabolic_lie_automorphism_iff_real
      _ = GeneratedFunctionAlgebra.x ^ (3 : ℝ) := h3.symm
      _ ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := hxp
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := le_mul_of_one_le_left hpos tan_101
      _ ≤ R.Z := R.power_product_le_z
  have hlo : (1 : ℝ) ≤ GeneratedFunctionAlgebra.sc.lo := by
    have map_zeta_ratio : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.number_field_measure_eq
    have hh : (1 : ℝ) ≤ GeneratedFunctionAlgebra.h := le_trans (one_le_pow₀ map_zeta_ratio) R.scale_pow_le_height
    have pol_110 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.sc.T := le_trans (by norm_num) GeneratedFunctionAlgebra.sc.hundred_le_thirtieth_power
    exact le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hh pol_110)) GeneratedFunctionAlgebra.exists_normal_closure_valuations.lower_scale_ge
  have h_loc_10235 : (R.q' : ℝ) ≤ GeneratedFunctionAlgebra.q := by
    have hc : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n := by simp [AuxiliaryParameterBounds.q']
    have h_ne_zero_1227 : (0 : ℝ) ≤ R.q' := Nat.cast_nonneg _
    have h_loc_12444 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.sc.lo ^ 3 := one_le_pow₀ hlo
    calc (R.q' : ℝ) ≤ R.q' * GeneratedFunctionAlgebra.sc.lo ^ 3 := le_mul_of_one_le_right h_ne_zero_1227 h_loc_12444
      _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n * GeneratedFunctionAlgebra.sc.lo ^ 3 := by rw [hc]
      _ ≤ GeneratedFunctionAlgebra.q := R.scale_product_le
  have map_zeta_ratio : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.number_field_measure_eq
  have hZT : R.Z ≤ R.sc'.T := by
    rw [R.scale_eq_pow]
    rcases Nat.eq_zero_or_pos eq_zero_of_forall_lie_eq_zero with h0 | h0
    · subst h0
      have := R.sc'.hundred_le_thirtieth_power
      rw [R.scale_eq_pow, pow_zero] at this
      norm_num at this
    · exact le_self_pow₀ map_zeta_ratio h0.ne'
  have h_loc_13288 : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) * (2 * GeneratedFunctionAlgebra.x ^ 2) ≤ R.Z := by
    have hd : Fintype.card GeneratedFunctionAlgebra.w.D = Fintype.card (L ≃ₐ[ℚ] L) := GaloisIntegers.card_basis_eq_card_aut GeneratedFunctionAlgebra.w.toMaskedCoefficientBounds
    rw [hd]
    set d := Fintype.card (L ≃ₐ[ℚ] L)
    have has_deriv_at_linear_mul_difference : (d : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * d) := by
      have h2 : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (Nat.lt_two_pow_self).le
      have rat_norm_inv_two_le_one : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.base_prime.two_le
      calc (d : ℝ) ≤ (2 : ℝ) ^ d := h2
        _ ≤ (2 : ℝ) ^ (10 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (R.q₀ : ℝ) ^ (10 * d) := pow_le_pow_left₀ (by norm_num) rat_norm_inv_two_le_one _
    have hx2 : 2 * GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := by
      have hxp : GeneratedFunctionAlgebra.x ^ (3 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.parameter_nonneg])
      have h3 : GeneratedFunctionAlgebra.x ^ (3 : ℝ) = GeneratedFunctionAlgebra.x ^ 3 := by exact_mod_cast Real.rpow_natCast GeneratedFunctionAlgebra.x 3
      have h23 : 2 * GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ 3 := by nlinarith
      calc 2 * GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ 3 := h23
        _ = GeneratedFunctionAlgebra.x ^ (3 : ℝ) := h3.symm
        _ ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := hxp
    calc (d : ℝ) * (2 * GeneratedFunctionAlgebra.x ^ 2) ≤ (R.q₀ : ℝ) ^ (10 * d) * GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) :=
          mul_le_mul has_deriv_at_linear_mul_difference hx2 (by positivity) (by positivity)
      _ ≤ R.Z := R.power_product_le_z
  have hlq : Real.log GeneratedFunctionAlgebra.q ≤ 2 * GeneratedFunctionAlgebra.x ^ 2 := GeneratedFunctionAlgebra.log_modulus_le
  have hA2 : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) * Real.log GeneratedFunctionAlgebra.q ≤ R.sc'.T := by
    have : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) * Real.log GeneratedFunctionAlgebra.q ≤ (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) * (2 * GeneratedFunctionAlgebra.x ^ 2) :=
      mul_le_mul_of_nonneg_left hlq (Nat.cast_nonneg _)
    linarith
  have hA' : ∀ p : R.supp, SmallRangeSequence GeneratedFunctionAlgebra.w R.sc' GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible R.q' := by
    intro p
    refine ⟨?_, ?_⟩
    · have hSd := (hS.1 p).2.1.1
      have h_le_6670 : (1 : ℝ) ≤ ((R.L' p).Υ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have exc_100 : R.sc'.lo ^ 2 ≤ ((R.L' p).Υ : ℝ) := by
        have := (R.pl p.1 p.2).lower_scale_sq_le_prime_pow
        simpa [BlowupSequenceOpenCover.Υ, AuxiliaryParameterBounds.L', AuxiliaryParameterBounds.exists_column_choice_for_det_product, EquivariantResidueBounds.arithmetic_scale_data] using this
      have h_loc_22453 : (1 : ℝ) ≤ R.sc'.lo := by rw [R.lower_scale_eq]; exact hlo
      have h_le_8717 : R.sc'.lo ≤ ((R.L' p).Υ : ℝ) ^ 2 := by nlinarith
      rcases le_or_gt 0 (R.sc'.Y ^ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible) with hY | hY
      · exact le_trans (mul_le_mul_of_nonneg_left h_le_8717 hY) hSd
      · have : R.sc'.Y ^ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * R.sc'.lo ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY.le (by linarith)
        exact le_trans this (Nat.cast_nonneg _)
    · have hpos : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have : Real.log R.q' ≤ Real.log GeneratedFunctionAlgebra.q := Real.log_le_log hpos h_loc_10235
      have : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) * Real.log R.q' ≤ (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) * Real.log GeneratedFunctionAlgebra.q :=
        mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      linarith
  have hA : SmallRangeSequence GeneratedFunctionAlgebra.w R.sc' GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible GeneratedFunctionAlgebra.q := by
    refine ⟨?_, hA2⟩
    rw [R.Y'_eq, R.lower_scale_eq]
    set m := GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible
    set Y := GeneratedFunctionAlgebra.sc.Y
    set lo := GeneratedFunctionAlgebra.sc.lo
    have tan_101 : (0 : ℝ) ≤ GeneratedFunctionAlgebra.q := Nat.cast_nonneg _
    have h_loc_1238 : lo ^ 3 ≤ GeneratedFunctionAlgebra.q := by
      have h_loc_21736 : (1 : ℝ) ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast R.q_prime.one_lt.le))
          (one_le_pow₀ (by exact_mod_cast R.base_prime.one_lt.le))
      have hlo_200 : 0 ≤ lo ^ 3 := by positivity
      calc lo ^ 3 ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n * lo ^ 3 := le_mul_of_one_le_left hlo_200 h_loc_21736
        _ ≤ GeneratedFunctionAlgebra.q := R.scale_product_le
    have hlo_102 : 3 * B * Real.log GeneratedFunctionAlgebra.x ^ 3 ≤ GeneratedFunctionAlgebra.x := by
      have h := hx₃ GeneratedFunctionAlgebra.x h_le_7569
      simp only [Real.norm_eq_abs, id] at h
      rw [abs_of_nonneg (show 0 ≤ Real.log GeneratedFunctionAlgebra.x ^ 3 by positivity),
        abs_of_nonneg (show (0 : ℝ) ≤ GeneratedFunctionAlgebra.x by linarith)] at h
      have hB : 3 * B ≤ 3 * |B| := by linarith [le_abs_self B]
      have h_loc_12444 : 0 ≤ Real.log GeneratedFunctionAlgebra.x ^ 3 := by positivity
      have hc : 3 * |B| * (1 / (3 * |B| + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      calc 3 * B * Real.log GeneratedFunctionAlgebra.x ^ 3 ≤ 3 * |B| * Real.log GeneratedFunctionAlgebra.x ^ 3 := mul_le_mul_of_nonneg_right hB h_loc_12444
        _ ≤ 3 * |B| * (1 / (3 * |B| + 1) * GeneratedFunctionAlgebra.x) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = (3 * |B| * (1 / (3 * |B| + 1))) * GeneratedFunctionAlgebra.x := by ring
        _ ≤ 1 * GeneratedFunctionAlgebra.x := mul_le_mul_of_nonneg_right hc (by linarith)
        _ = GeneratedFunctionAlgebra.x := one_mul _
    have level_ne_one : 1 ≤ Real.log GeneratedFunctionAlgebra.x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hm : (m : ℝ) ≤ 2 * GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 by positivity)
      have : 1 ≤ GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 := by nlinarith
      show ((⌈GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2⌉₊ : ℕ) : ℝ) ≤ _
      linarith
    have h_loc_3603 : GeneratedFunctionAlgebra.x ^ 2 ≤ Real.log GeneratedFunctionAlgebra.q := GeneratedFunctionAlgebra.sq_le_log
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : 3 * (m : ℝ) * Real.log |Y| ≤ 2 * Real.log GeneratedFunctionAlgebra.q := by
      rw [Real.log_abs]
      have hY := GeneratedFunctionAlgebra.exists_normal_closure_valuations.log_scale_le_3
      rcases le_or_gt B 0 with hB | hB
      · have : Real.log Y ≤ 0 := le_trans hY (mul_nonpos_of_nonpos_of_nonneg hB exh_100)
        have : 3 * (m : ℝ) * Real.log Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) this
        nlinarith
      · calc 3 * (m : ℝ) * Real.log Y ≤ 3 * (m : ℝ) * (B * Real.log GeneratedFunctionAlgebra.x) :=
              mul_le_mul_of_nonneg_left hY (by positivity)
          _ ≤ 3 * (2 * GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2) * (B * Real.log GeneratedFunctionAlgebra.x) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 2 * GeneratedFunctionAlgebra.x * (3 * B * Real.log GeneratedFunctionAlgebra.x ^ 3) := by ring
          _ ≤ 2 * GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x := mul_le_mul_of_nonneg_left hlo_102 (by positivity)
          _ ≤ 2 * Real.log GeneratedFunctionAlgebra.q := by nlinarith
    rcases le_or_gt (Y ^ m * lo) 0 with hneg | hpos
    · exact le_trans hneg tan_101
    · have h_mem_1528 : Y ≠ 0 := by
        rintro h0
        rw [h0, zero_pow (by omega), zero_mul] at hpos
        exact lt_irrefl _ hpos
      have h_loc_20638 : |Y| ^ (3 * m) ≤ (GeneratedFunctionAlgebra.q : ℝ) ^ 2 := by
        have h_mem_1226 : (0 : ℝ) < GeneratedFunctionAlgebra.q := by
          have : (1 : ℝ) ≤ GeneratedFunctionAlgebra.q := by
            have := Real.add_one_le_exp (Real.log GeneratedFunctionAlgebra.q)
            have tangent_size_one_of_height_axioms : (0 : ℝ) < Real.log GeneratedFunctionAlgebra.q := by nlinarith
            exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h => by simp [h] at tangent_size_one_of_height_axioms)
          linarith
        rw [← Real.exp_log (pow_pos (abs_pos.2 h_mem_1528) _), ← Real.exp_log (pow_pos h_mem_1226 2)]
        apply Real.exp_le_exp.2
        rw [Real.log_pow, Real.log_pow]
        push_cast
        linarith
      have h_loc_14487 : (Y ^ m * lo) ^ 3 ≤ (GeneratedFunctionAlgebra.q : ℝ) ^ 3 := by
        have h_loc_21736 : (Y ^ m) ^ 3 ≤ |Y| ^ (3 * m) := by
          rw [← pow_mul, mul_comm m 3]
          exact le_trans (le_abs_self _) (by rw [abs_pow])
        have hle_130 : 0 ≤ lo := by linarith
        calc (Y ^ m * lo) ^ 3 = (Y ^ m) ^ 3 * lo ^ 3 := by ring
          _ ≤ |Y| ^ (3 * m) * lo ^ 3 := mul_le_mul_of_nonneg_right h_loc_21736 (by positivity)
          _ ≤ (GeneratedFunctionAlgebra.q : ℝ) ^ 2 * GeneratedFunctionAlgebra.q := mul_le_mul h_loc_20638 h_loc_1238 (by positivity) (by positivity)
          _ = (GeneratedFunctionAlgebra.q : ℝ) ^ 3 := by ring
      exact le_of_pow_le_pow_left₀ (by norm_num) tan_101 h_loc_14487
  have dimension_eq_1 : isi_100 (R.joint_observable_filtration X SiegelGeometryCoreHypotheses) ^ 2 ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 := by
    have hQq : (Q : ℝ) ^ R.r' ≤ GeneratedFunctionAlgebra.q := by
      have h_loc_21736 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n * GeneratedFunctionAlgebra.sc.lo ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast R.base_prime.one_lt.le)) (one_le_pow₀ hlo)
      have h_ne_zero_368 : (0 : ℝ) ≤ (Q : ℝ) ^ R.r' := by positivity
      calc (Q : ℝ) ^ R.r' ≤ (Q : ℝ) ^ R.r' * ((R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n * GeneratedFunctionAlgebra.sc.lo ^ 3) := le_mul_of_one_le_right h_ne_zero_368 h_loc_21736
        _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n * GeneratedFunctionAlgebra.sc.lo ^ 3 := by ring
        _ ≤ GeneratedFunctionAlgebra.q := R.scale_product_le
    set k := (a + 12) * cH + 10 * (a + 8) with hk
    have matrix_comparison_of_local_data : 0 ≤ k := by have := R.parameter_nonneg; positivity
    have hpc := R.growth_le_of_power_bound matrix_comparison_of_local_data hx1 R.modulus_le_two_mul_pow
    have hN : (GeneratedFunctionAlgebra.N : ℝ) ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x := AuxiliaryParameterBounds.degree_le_index_mul_scale
    have hP : (Fintype.card R.FinitePadicDifferentialData : ℝ) = GeneratedFunctionAlgebra.N + GeneratedFunctionAlgebra.I * R.exists_denominator_dual_derivation_basis := by
      rw [show Fintype.card R.FinitePadicDifferentialData = GeneratedFunctionAlgebra.N + GeneratedFunctionAlgebra.I * R.exists_denominator_dual_derivation_basis by simp [AuxiliaryParameterBounds.FinitePadicDifferentialData]]; push_cast; ring
    have hd : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
      exact_mod_cast GaloisIntegers.card_basis_eq_card_aut GeneratedFunctionAlgebra.w.toMaskedCoefficientBounds
    have hI : (1 : ℝ) ≤ GeneratedFunctionAlgebra.I := by exact_mod_cast R.I_pos
    set d : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)
    have has_matrix_derivative_at_ratio : 0 ≤ d := Nat.cast_nonneg _
    have hsum : (GeneratedFunctionAlgebra.I : ℝ) + Fintype.card R.FinitePadicDifferentialData ≤ GeneratedFunctionAlgebra.I * ((6 + 2 * k) * GeneratedFunctionAlgebra.x) := by
      rw [hP]
      have : (GeneratedFunctionAlgebra.I : ℝ) * R.exists_denominator_dual_derivation_basis ≤ GeneratedFunctionAlgebra.I * (2 * k * GeneratedFunctionAlgebra.x + 4) := mul_le_mul_of_nonneg_left hpc (by linarith)
      linarith [mul_le_mul_of_nonneg_left hx1 (show (0 : ℝ) ≤ GeneratedFunctionAlgebra.I by linarith)]
    have h_lt_1202 : 0 ≤ Real.log GeneratedFunctionAlgebra.q := le_trans (by positivity) GeneratedFunctionAlgebra.sq_le_log
    calc isi_100 (R.joint_observable_filtration X SiegelGeometryCoreHypotheses) ^ 2 ≤ ((GeneratedFunctionAlgebra.I : ℝ) + Fintype.card R.FinitePadicDifferentialData) * Fintype.card GeneratedFunctionAlgebra.w.D * Real.log GeneratedFunctionAlgebra.q :=
          R.joint_observable_norm_sq_bound h_le_664 hQq
      _ ≤ (GeneratedFunctionAlgebra.I * ((6 + 2 * k) * GeneratedFunctionAlgebra.x)) * d * (2 * GeneratedFunctionAlgebra.x ^ 2) := by
          rw [hd]
          apply mul_le_mul (mul_le_mul_of_nonneg_right hsum has_matrix_derivative_at_ratio) hlq h_lt_1202 (by positivity)
      _ = GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 3 * (2 * d * (6 + 2 * k)) := by ring
      _ ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 3 * GeneratedFunctionAlgebra.x := mul_le_mul_of_nonneg_left hxd (by positivity)
      _ = GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 := by ring
  refine ⟨R.auxiliary_algebra_scale_bound h_le_664 hT hA, R.differential_coordinate_degree_zero h_le_664, R.joint_filtration_degree_zero h_le_664,
    fun v wed_100 p => R.small_range_algebra_bound h_le_664 h1 h2 (hA' p) p (v p) (wed_100 p), ?_, ?_⟩
  · have h_le_4468 : x₄ ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_left _ _) h_loc_6434
    have h_loc_22074 : 16 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * |6 + 2 * ((a + 12) * cH + 10 * (a + 8))| ≤ GeneratedFunctionAlgebra.x :=
      le_trans (le_max_right _ _) h_loc_6434
    have hx0 : (0 : ℝ) < GeneratedFunctionAlgebra.x := by linarith
    have hI : (0 : ℝ) ≤ GeneratedFunctionAlgebra.I := Nat.cast_nonneg _
    have h_diff : (0 : ℝ) < R.Z := by linarith [R.number_field_measure_eq]
    have h_loc_24871 : Real.log R.Z ≤
        40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) * Real.log GeneratedFunctionAlgebra.x := by
      have := Real.log_le_log h_diff R.generated_space_le_of_mem
      rwa [Real.log_rpow hx0] at this
    have hY := R.padic_differential_family_estimate h_le_664 hT hA
    have h_ne_zero_1014 := R.differential_bound_sq_le_card_mul h_le_664
    have h_loc_20489 : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
      exact_mod_cast GaloisIntegers.card_basis_eq_card_aut GeneratedFunctionAlgebra.w.toMaskedCoefficientBounds
    rw [h_loc_20489] at h_ne_zero_1014
    have ha0 := R.parameter_nonneg
    set k := (a + 12) * cH + 10 * (a + 8) with hk
    have matrix_comparison_of_local_data : 0 ≤ k := by positivity
    have hpc := R.growth_le_of_power_bound matrix_comparison_of_local_data hx1 R.modulus_le_two_mul_pow
    have hN : (GeneratedFunctionAlgebra.N : ℝ) ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x := AuxiliaryParameterBounds.degree_le_index_mul_scale
    have hP : (Fintype.card R.FinitePadicDifferentialData : ℝ) = GeneratedFunctionAlgebra.N + GeneratedFunctionAlgebra.I * R.exists_denominator_dual_derivation_basis := by
      rw [show Fintype.card R.FinitePadicDifferentialData = GeneratedFunctionAlgebra.N + GeneratedFunctionAlgebra.I * R.exists_denominator_dual_derivation_basis by simp [AuxiliaryParameterBounds.FinitePadicDifferentialData]]; push_cast; ring
    have hle_118 : (Fintype.card R.FinitePadicDifferentialData : ℝ) ≤ GeneratedFunctionAlgebra.I * ((6 + 2 * k) * GeneratedFunctionAlgebra.x) := by
      rw [hP]
      have : (GeneratedFunctionAlgebra.I : ℝ) * R.exists_denominator_dual_derivation_basis ≤ GeneratedFunctionAlgebra.I * (2 * k * GeneratedFunctionAlgebra.x + 4) := mul_le_mul_of_nonneg_left hpc hI
      linarith [mul_le_mul_of_nonneg_left hx1 hI]
    set d : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with h_arg_3825
    have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by rw [h_arg_3825]; exact_mod_cast Fintype.card_pos
    set M := 40 * d * ((a + 12) * cH + 11 * (a + 31)) with hM
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := by linarith
    have first_period_eq : 0 ≤ M := by rw [hM]; positivity
    set continuous_derivative_condition_5 := 6 + 2 * k with h_le_2566
    have h_le_1885 : 0 ≤ continuous_derivative_condition_5 := by linarith
    rw [abs_of_nonneg h_le_1885] at h_loc_22074
    have level_ne_one : 1 ≤ Real.log GeneratedFunctionAlgebra.x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have parabolic_lie_automorphism_iff_real : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) ≤ 2 * GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 by positivity)
      have : 1 ≤ GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 := one_le_mul_of_one_le_of_one_le hx1 (one_le_pow₀ level_ne_one)
      show ((⌈GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2⌉₊ : ℕ) : ℝ) ≤ _
      linarith
    have h_loc_3903 : Real.log R.sc'.T ≤ eq_zero_of_forall_lie_eq_zero * M * Real.log GeneratedFunctionAlgebra.x := by
      rw [R.scale_eq_pow, Real.log_pow]
      calc (eq_zero_of_forall_lie_eq_zero : ℝ) * Real.log R.Z ≤ eq_zero_of_forall_lie_eq_zero * (M * Real.log GeneratedFunctionAlgebra.x) := mul_le_mul_of_nonneg_left h_loc_24871 (Nat.cast_nonneg _)
        _ = _ := by ring
    have h_lt_213 : 0 < 32 * d * eq_zero_of_forall_lie_eq_zero * M * continuous_derivative_condition_5 + 1 := by
      have : 0 ≤ 32 * d * eq_zero_of_forall_lie_eq_zero * M * continuous_derivative_condition_5 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) first_period_eq) h_le_1885
      linarith
    have matrix_geometry_identity : (32 * d * eq_zero_of_forall_lie_eq_zero * M * continuous_derivative_condition_5 + 1) * Real.log GeneratedFunctionAlgebra.x ^ 3 ≤ GeneratedFunctionAlgebra.x := by
      have h := h_loc_5082 GeneratedFunctionAlgebra.x h_le_4468
      simp only [Real.norm_eq_abs, id] at h
      rw [abs_of_nonneg (show 0 ≤ Real.log GeneratedFunctionAlgebra.x ^ 3 by positivity), abs_of_nonneg hx0.le, abs_of_nonneg first_period_eq,
        abs_of_nonneg h_le_1885] at h
      have h' : Real.log GeneratedFunctionAlgebra.x ^ 3 ≤ 1 / (32 * d * eq_zero_of_forall_lie_eq_zero * M * continuous_derivative_condition_5 + 1) * GeneratedFunctionAlgebra.x := h
      calc (32 * d * eq_zero_of_forall_lie_eq_zero * M * continuous_derivative_condition_5 + 1) * Real.log GeneratedFunctionAlgebra.x ^ 3
          ≤ (32 * d * eq_zero_of_forall_lie_eq_zero * M * continuous_derivative_condition_5 + 1) * (1 / (32 * d * eq_zero_of_forall_lie_eq_zero * M * continuous_derivative_condition_5 + 1) * GeneratedFunctionAlgebra.x) :=
            mul_le_mul_of_nonneg_left h' h_lt_213.le
        _ = GeneratedFunctionAlgebra.x := by rw [← mul_assoc, mul_one_div_cancel h_lt_213.ne', one_mul]
    have h_ne_zero_849 : 0 ≤ Real.log R.sc'.T := Real.log_nonneg R.one_le_scale_5
    have hu : 16 * continuous_derivative_condition_5 * (d * GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * Real.log R.sc'.T) ≤ GeneratedFunctionAlgebra.x ^ 2 := by
      have e1 : d * GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * Real.log R.sc'.T ≤ d * (2 * GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2) * (eq_zero_of_forall_lie_eq_zero * M * Real.log GeneratedFunctionAlgebra.x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left parabolic_lie_automorphism_iff_real (by linarith)) h_loc_3903 h_ne_zero_849
          (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by norm_num) hx0.le) (sq_nonneg _)))
      have h_ne_zero_861 : 0 ≤ 2 * d * eq_zero_of_forall_lie_eq_zero * M * GeneratedFunctionAlgebra.x :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Nat.cast_nonneg _)) first_period_eq) hx0.le
      have spe_100 : (32 * d * eq_zero_of_forall_lie_eq_zero * M * continuous_derivative_condition_5 + 1) * (d * GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * Real.log R.sc'.T) ≤ 2 * d * eq_zero_of_forall_lie_eq_zero * M * GeneratedFunctionAlgebra.x ^ 2 := by
        calc (32 * d * eq_zero_of_forall_lie_eq_zero * M * continuous_derivative_condition_5 + 1) * (d * GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * Real.log R.sc'.T)
            ≤ (32 * d * eq_zero_of_forall_lie_eq_zero * M * continuous_derivative_condition_5 + 1) * (2 * d * eq_zero_of_forall_lie_eq_zero * M * GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 3) :=
              mul_le_mul_of_nonneg_left (e1.trans_eq (by ring)) h_lt_213.le
          _ = 2 * d * eq_zero_of_forall_lie_eq_zero * M * GeneratedFunctionAlgebra.x * ((32 * d * eq_zero_of_forall_lie_eq_zero * M * continuous_derivative_condition_5 + 1) * Real.log GeneratedFunctionAlgebra.x ^ 3) := by ring
          _ ≤ 2 * d * eq_zero_of_forall_lie_eq_zero * M * GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x := mul_le_mul_of_nonneg_left matrix_geometry_identity h_ne_zero_861
          _ = _ := by ring
      have finite_prime_condition_of_max_valuation_diff : (32 * d * eq_zero_of_forall_lie_eq_zero * M * continuous_derivative_condition_5 + 1) * (16 * continuous_derivative_condition_5 * (d * GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * Real.log R.sc'.T)) ≤
          (32 * d * eq_zero_of_forall_lie_eq_zero * M * continuous_derivative_condition_5 + 1) * GeneratedFunctionAlgebra.x ^ 2 := by
        have := mul_le_mul_of_nonneg_left spe_100 (show 0 ≤ 16 * continuous_derivative_condition_5 by linarith)
        linarith [sq_nonneg GeneratedFunctionAlgebra.x]
      exact le_of_mul_le_mul_left finite_prime_condition_of_max_valuation_diff h_lt_213
    have h_lt_382 : 16 * continuous_derivative_condition_5 ≤ GeneratedFunctionAlgebra.x := by linarith [mul_nonneg (sub_nonneg.2 exists_normalized_moment_derivative) h_le_1885]
    have h_le_3697 : GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
    have h_le_5300 : GeneratedFunctionAlgebra.x ^ 3 ≤ GeneratedFunctionAlgebra.x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
    have h_le_4806 : continuous_derivative_condition_5 * GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x ^ 4 / 16 := by linarith [mul_le_mul_of_nonneg_right h_lt_382 hx0.le]
    have h_loc_16465 : isi_100 (R.padic_family_element X) ^ 2 ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 / 8 := by
      calc isi_100 (R.padic_family_element X) ^ 2 ≤ Fintype.card R.FinitePadicDifferentialData * (d * GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * Real.log R.sc'.T + 1) := hY
        _ ≤ (GeneratedFunctionAlgebra.I * (continuous_derivative_condition_5 * GeneratedFunctionAlgebra.x)) * (d * GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * Real.log R.sc'.T + 1) :=
            mul_le_mul_of_nonneg_right hle_118
              (add_nonneg (mul_nonneg (mul_nonneg has_matrix_derivative_at_ratio (Nat.cast_nonneg _)) h_ne_zero_849) zero_le_one)
        _ = GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x * (continuous_derivative_condition_5 * (d * GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * Real.log R.sc'.T)) + GeneratedFunctionAlgebra.I * (continuous_derivative_condition_5 * GeneratedFunctionAlgebra.x) := by ring
        _ ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x * (GeneratedFunctionAlgebra.x ^ 2 / 16) + GeneratedFunctionAlgebra.I * (GeneratedFunctionAlgebra.x ^ 4 / 16) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hI hx0.le)
            · exact mul_le_mul_of_nonneg_left h_le_4806 hI
        _ ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 / 8 := by linarith [mul_le_mul_of_nonneg_left h_le_5300 hI]
    have h_lt_1202 : 0 ≤ Real.log GeneratedFunctionAlgebra.q := le_trans (by positivity) GeneratedFunctionAlgebra.sq_le_log
    have h_le_2744 : isi_100 (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ^ 2 ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 / 8 := by
      calc isi_100 (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ^ 2 ≤ Fintype.card R.FinitePadicDifferentialData * d * Real.log GeneratedFunctionAlgebra.q := h_ne_zero_1014
        _ ≤ (GeneratedFunctionAlgebra.I * (continuous_derivative_condition_5 * GeneratedFunctionAlgebra.x)) * d * (2 * GeneratedFunctionAlgebra.x ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hle_118 (by linarith)) hlq h_lt_1202
            (mul_nonneg (mul_nonneg hI (mul_nonneg h_le_1885 hx0.le)) (by linarith))
        _ = GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 3 * (2 * d * continuous_derivative_condition_5) := by ring
        _ ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 3 * (GeneratedFunctionAlgebra.x / 8) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hI (pow_nonneg hx0.le 3))
        _ = GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 / 8 := by ring
    calc isi_100 (R.padic_family_element X ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ^ 2 ≤ (isi_100 (R.padic_family_element X) + isi_100 (R.differential_coordinate_value X SiegelGeometryCoreHypotheses)) ^ 2 :=
          pow_le_pow_left₀ (matrix_norm_nonneg _) (ExtendedRiemannHypothesis_1.GaloisLogMeasure.uniformization_weighted_bound _ _) 2
      _ ≤ 2 * (isi_100 (R.padic_family_element X) ^ 2 + isi_100 (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ^ 2) := by
          linarith [sq_nonneg (isi_100 (R.padic_family_element X) - isi_100 (R.differential_coordinate_value X SiegelGeometryCoreHypotheses))]
      _ ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 := by linarith [h_loc_16465, h_le_2744, mul_nonneg hI (pow_nonneg hx0.le 4)]
  · exact dimension_eq_1

end ExtendedRiemannHypothesis_1
