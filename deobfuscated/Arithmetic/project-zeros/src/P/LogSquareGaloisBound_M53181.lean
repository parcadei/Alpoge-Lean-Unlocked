module

public import P.WtNonneg_M13880
public import P.AbsSubLeMulDist_M30507
public import P.SumLiftEq_M68424
public import P.PrimitiveElementLowerBound_M78216
public import P.IntervalIntegrableWeightedExtrapolatio_M51484
public import P.EventuallyLogPlaceSumBound_M89128
public import P.PowMulInvPowLeOne_M87359
public import P.DifferentialMembershipIff_M53512
public import P.SqrtLeMulSqrt_M62570
public import P.AuxiliaryBoundOfInduction_M35487
public import P.ExistsThresholdsForAuxiliaryResidueBou_M69938
public import P.FiltrationPolynomialData_M89410

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisAction_6

set_option maxHeartbeats 800000 in
theorem log_square_galois_bound {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}
    (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1) (h_arg_5637 : 1 ≤ h_arg_5990)
    (hx : (99 + 18 * Real.log Q) ^ 2 ≤ GeneratedFunctionAlgebra.x)
    (hμ : (EquivariantResidueModel.exists_radial_contraction_constant (L := L)).choose * GeneratedFunctionAlgebra.w.extension_set_of_finset * R.Z ^ 20 * Real.log (R.Z ^ 20 *
        (1 + exists_aeval_compatible_specialization R.equivariant_residue_model R.supp + GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ 5 * Real.sqrt GeneratedFunctionAlgebra.I) /
          (GeneratedFunctionAlgebra.x * (1 + exists_aeval_compatible_specialization R.equivariant_residue_model R.supp))⁻¹) ^ 2 + 10 ≤ GeneratedFunctionAlgebra.h)
    (h_loc_12586 : ∑ p ∈ R.polynomial_condition_of_lift, GeneratedFunctionAlgebra.w.log_place_weight p * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p ≤ GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ 2)
    (h_loc_20749 : ∑ p ∈ R.valuation_support_1, GeneratedFunctionAlgebra.w.log_place_weight p = Real.log Q)
    (hem : ∑ ν : Fin GeneratedFunctionAlgebra.N, interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (R.S (.inl ν)) = ∑ b, interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (GeneratedFunctionAlgebra.ControlledFiberMap b))
    (v : R.supp → Fin GeneratedFunctionAlgebra.I → BlowupSequenceOpenCover.PrimeSumParameters_1 L)
    (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q')
    (mem_bot_of_is_algebraic : ∀ p ∈ R.lie_102,
      ∑ b, (((R.L' p).A : ℝ) * galois_weight_bound_2 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ((R.L' p).frame_vanishing_and_independence (v p b)) + (R.L' p).PairedCoordinateIndices (R.local_polynomial_bounds p.1 p.2 b)) -
          (GeneratedFunctionAlgebra.I + 1) * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) ≤
        (R.equivariant_residue_model p.1).b (R.padic_family_element X) ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)))
    (hgq : ∀ p ∈ R.selected_support,
      ∑ ν : Fin GeneratedFunctionAlgebra.N, (R.r' * GeneratedFunctionAlgebra.a₀ * interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (R.S (.inl ν)) -
          GeneratedFunctionAlgebra.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) -
          GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) ≤
        (R.equivariant_residue_model p.1).b (R.padic_family_element X) ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)))
    (hcc : ∀ p ∈ R.lie_102,
      (R.equivariant_residue_model p.1).b (R.padic_family_element X ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)) ≤
          ∑ b, ((R.L' p).A : ℝ) * galois_weight_bound_2 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ((R.L' p).frame_vanishing_and_independence (v p b)) + GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * R.log_q_card_factor +
            (GeneratedFunctionAlgebra.I + 1) * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) ∧
        GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * R.log_q_card_factor - (GeneratedFunctionAlgebra.I + 1) * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) ≤
          (R.equivariant_residue_model p.1).b (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)))
    (h_loc_4405 : ∀ p ∈ R.selected_support, GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul * R.log_q_card_factor - GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) ≤
      (R.equivariant_residue_model p.1).b (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)))
    (h_loc_8795 : matrix_family_bilinear_form (R.padic_family_element X ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses) (R.joint_observable_filtration X SiegelGeometryCoreHypotheses) ≤ R.log_q_card_factor + GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ (-9 : ℝ))
    (hm1 : (R.padic_family_element X).mul_volume_ball_le_lintegral_of_circle_average = 0) (par_101 : (R.differential_coordinate_value X SiegelGeometryCoreHypotheses).mul_volume_ball_le_lintegral_of_circle_average = 0) (thr_100 : (R.joint_observable_filtration X SiegelGeometryCoreHypotheses).mul_volume_ball_le_lintegral_of_circle_average = 0)
    (h_le_1907 : ∀ p : R.supp, (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses).mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hn1 : isi_100 (R.padic_family_element X ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ^ 2 ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4)
    (h_mem_1423 : ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * isi_100 (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses) +
        ∑ p ∈ R.selected_support, GeneratedFunctionAlgebra.w.log_place_weight p.1 * isi_100 (R.generated_coordinate_element X SiegelGeometryCoreHypotheses) ≤ GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ 5 * Real.sqrt GeneratedFunctionAlgebra.I)
    (yp shi_101 y2 : GeneratedFunctionAlgebra.w.W.M.F)
    (hyp : GeneratedFunctionAlgebra.w.IsRat yp (R.Z ^ 20) (GeneratedFunctionAlgebra.D + GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.h))
    (h_loc_808 : isi_100 (exi_148 yp) ≤ (GeneratedFunctionAlgebra.x * (1 + exists_aeval_compatible_specialization R.equivariant_residue_model R.supp))⁻¹)
    (h_arg_4822 : dist yp (R.padic_family_element X) ≤ GeneratedFunctionAlgebra.x ^ (-11 : ℝ) * Real.sqrt (GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.I) * Real.log GeneratedFunctionAlgebra.x)
    (hyA : GeneratedFunctionAlgebra.w.IsRat shi_101 (R.Z ^ 20) (GeneratedFunctionAlgebra.h / GeneratedFunctionAlgebra.x))
    (h_arg_3201 : isi_100 (exi_148 shi_101) ≤ (GeneratedFunctionAlgebra.x * (1 + exists_aeval_compatible_specialization R.equivariant_residue_model R.supp))⁻¹)
    (h_arg_6709 : dist shi_101 (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ≤ (R.sc'.T)⁻¹)
    (hy2 : GeneratedFunctionAlgebra.w.IsRat y2 (R.Z ^ 20) (GeneratedFunctionAlgebra.h / GeneratedFunctionAlgebra.x))
    (h_loc_8562 : isi_100 (exi_148 y2) ≤ (GeneratedFunctionAlgebra.x * (1 + exists_aeval_compatible_specialization R.equivariant_residue_model R.supp))⁻¹)
    (h_arg_1982 : dist y2 ((GeneratedFunctionAlgebra.x ^ 10).toNNReal • R.joint_observable_filtration X SiegelGeometryCoreHypotheses) ≤ (R.sc'.T)⁻¹) :
    ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * ∑ b, (R.L' p).PairedCoordinateIndices (R.local_polynomial_bounds p.1 p.2 b) ≤
      GeneratedFunctionAlgebra.D - R.r' * Real.log Q * GeneratedFunctionAlgebra.a₀ * ∑ b, interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (GeneratedFunctionAlgebra.ControlledFiberMap b) +
        Real.log Q / 2 * GeneratedFunctionAlgebra.a₀ * (∑ ν : Fin GeneratedFunctionAlgebra.N, ∑ τ,
          ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) +
        GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ / (3 * Real.sqrt GeneratedFunctionAlgebra.x) := by
  classical
  obtain ⟨-, height_bound_scaled_monomial⟩ := (EquivariantResidueModel.exists_radial_contraction_constant (L := L)).choose_spec
  have h_loc_13823 : (5 : ℝ) ≤ Q := by exact_mod_cast R.five_le_q
  have h_le_4437 : 0 < Real.log Q := Real.log_pos (by linarith)
  have hx1 : 1 ≤ GeneratedFunctionAlgebra.x := le_trans (by nlinarith) hx
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  have hI : (1 : ℝ) ≤ GeneratedFunctionAlgebra.I := by exact_mod_cast R.I_pos
  have map_zeta_ratio : 1 ≤ R.Z := le_trans (by norm_num) R.number_field_measure_eq
  have hh : 1 ≤ GeneratedFunctionAlgebra.h := le_trans (one_le_pow₀ map_zeta_ratio) R.scale_pow_le_height
  have ha₀ : GeneratedFunctionAlgebra.a₀ = GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x := rfl
  have hwt : ∀ p : PadicComplexValuation L, 0 ≤ GeneratedFunctionAlgebra.w.log_place_weight p := fun p =>
    div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hΘ : 0 ≤ exists_aeval_compatible_specialization R.equivariant_residue_model R.supp :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hwt p) (R.equivariant_residue_model p).exp_succ_sub_exp_nonneg
  have hT : GeneratedFunctionAlgebra.x ^ 6 ≤ R.sc'.T := by
    have eva_108 : R.valuation_support_1.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      rw [he, Finset.sum_empty] at h_loc_20749
      linarith
    obtain ⟨p, hp⟩ := eva_108
    have h_loc_2816 := (R.local_affine_relations p (Finset.mem_filter.1 hp).1).2.1
    have h_loc_23508 : GeneratedFunctionAlgebra.x ^ 6 ≤ R.Z := by
      have h1 : GeneratedFunctionAlgebra.x ^ (6 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.parameter_nonneg])
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
      have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
        one_le_pow₀ (by exact_mod_cast R.base_prime.one_lt.le)
      have h4 : 0 ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
      nlinarith [R.power_product_le_z]
    calc GeneratedFunctionAlgebra.x ^ 6 ≤ R.Z := h_loc_23508
      _ = R.Z ^ 1 := (pow_one _).symm
      _ ≤ R.Z ^ h_arg_5990 := pow_le_pow_right₀ map_zeta_ratio h_arg_5637
      _ ≤ R.sc'.T := h_loc_2816
  have h_lt_1262 : 0 ≤ GeneratedFunctionAlgebra.a₀ := by rw [ha₀]; exact mul_nonneg (by linarith) hx0.le
  have h0 : (0 : ℝ) ≤ GeneratedFunctionAlgebra.h := by linarith
  have h_le_4952 : 0 ≤ (GeneratedFunctionAlgebra.I : ℝ) * GeneratedFunctionAlgebra.h := mul_nonneg (by linarith) h0
  set Θ := exists_aeval_compatible_specialization R.equivariant_residue_model R.supp with h_arg_925
  set W := GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ 5 * Real.sqrt GeneratedFunctionAlgebra.I with h_loc_14994
  set δ₀ := (GeneratedFunctionAlgebra.x * (1 + Θ))⁻¹ with h_arg_13908
  have h_le_5806 : 0 < 1 + Θ := by linarith
  have prime_bound_le : 0 < δ₀ := inv_pos.2 (mul_pos hx0 h_le_5806)
  have h_ne_zero_699 : 0 ≤ W := mul_nonneg (mul_nonneg h_lt_1262 (pow_nonneg hx0.le 5)) (Real.sqrt_nonneg _)
  have hU := R.support_eq_union
  have hD := R.support_parts_disjoint
  have h_le_6445 : exists_aeval_compatible_specialization R.equivariant_residue_model (R.polynomial_condition_of_lift ∪ R.valuation_support_1) = Θ := by rw [hU]
  have h_le_6587 : 20 * δ₀ * (1 + exists_aeval_compatible_specialization R.equivariant_residue_model (R.polynomial_condition_of_lift ∪ R.valuation_support_1)) ≤ 1 := by
    have e : δ₀ * (1 + Θ) = GeneratedFunctionAlgebra.x⁻¹ := by
      rw [h_arg_13908, mul_inv, mul_assoc, inv_mul_cancel₀ h_le_5806.ne', mul_one]
    rw [h_le_6445, mul_assoc, e, ← div_eq_mul_inv, div_le_one hx0]
    nlinarith
  have h_loc_14360 : R.generated_coordinate_element X SiegelGeometryCoreHypotheses = GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul.toNNReal • R.joint_observable_filtration X SiegelGeometryCoreHypotheses := rfl
  have h_loc_15750 : (R.generated_coordinate_element X SiegelGeometryCoreHypotheses).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [h_loc_14360, Ari_102.Mri_100.residue_weight_eq_succ, thr_100, mul_zero]
  have h_mem_942 : ∀ p ∈ R.lie_102, dist ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)) ProjectiveKobayashiChain.o =
      isi_100 (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses) := by
    intro p _
    have h0 := (R.equivariant_residue_model p.1).exists_alg_closed_valuation_extension.dist_basepoint_eq_filtration_value (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)
    rw [com_125.normalize_eq_self_of_zero (h_le_1907 p)] at h0
    exact h0
  have h_loc_1230 : ∀ p : PadicComplexValuation L, dist ((R.equivariant_residue_model p).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) ProjectiveKobayashiChain.o = isi_100 (R.generated_coordinate_element X SiegelGeometryCoreHypotheses) := by
    intro p
    have h0 := (R.equivariant_residue_model p).exists_alg_closed_valuation_extension.dist_basepoint_eq_filtration_value (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)
    rw [com_125.normalize_eq_self_of_zero h_loc_15750] at h0
    exact h0
  have h_loc_13235 : ∑ p ∈ R.polynomial_condition_of_lift ∪ R.valuation_support_1, GeneratedFunctionAlgebra.w.log_place_weight p * dist ((R.residue_section v X SiegelGeometryCoreHypotheses).n p) ProjectiveKobayashiChain.o ≤ W := by
    have e1 : ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * dist ((R.residue_section v X SiegelGeometryCoreHypotheses).n p.1) ProjectiveKobayashiChain.o =
        ∑ p ∈ R.polynomial_condition_of_lift, GeneratedFunctionAlgebra.w.log_place_weight p * dist ((R.residue_section v X SiegelGeometryCoreHypotheses).n p) ProjectiveKobayashiChain.o :=
      R.sum_lift_eq (fun p => GeneratedFunctionAlgebra.w.log_place_weight p * dist ((R.residue_section v X SiegelGeometryCoreHypotheses).n p) ProjectiveKobayashiChain.o)
    have e2 : ∑ p ∈ R.selected_support, GeneratedFunctionAlgebra.w.log_place_weight p.1 * dist ((R.residue_section v X SiegelGeometryCoreHypotheses).n p.1) ProjectiveKobayashiChain.o =
        ∑ p ∈ R.valuation_support_1, GeneratedFunctionAlgebra.w.log_place_weight p * dist ((R.residue_section v X SiegelGeometryCoreHypotheses).n p) ProjectiveKobayashiChain.o :=
      R.sum_selected_support (fun p => GeneratedFunctionAlgebra.w.log_place_weight p * dist ((R.residue_section v X SiegelGeometryCoreHypotheses).n p) ProjectiveKobayashiChain.o)
    have spe_100 : ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * dist ((R.residue_section v X SiegelGeometryCoreHypotheses).n p.1) ProjectiveKobayashiChain.o =
        ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * isi_100 (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses) :=
      Finset.sum_congr rfl fun p hp => by
        rw [show (R.residue_section v X SiegelGeometryCoreHypotheses).n p.1 = (R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses) from
          R.local_average_fixed_point v X SiegelGeometryCoreHypotheses p (R.prime_gt_of_mem_disjoint_support hp), h_mem_942 p hp]
    have finite_prime_condition_of_max_valuation_diff : ∑ p ∈ R.selected_support, GeneratedFunctionAlgebra.w.log_place_weight p.1 * dist ((R.residue_section v X SiegelGeometryCoreHypotheses).n p.1) ProjectiveKobayashiChain.o =
        ∑ p ∈ R.selected_support, GeneratedFunctionAlgebra.w.log_place_weight p.1 * isi_100 (R.generated_coordinate_element X SiegelGeometryCoreHypotheses) :=
      Finset.sum_congr rfl fun p hp => by
        rw [show (R.residue_section v X SiegelGeometryCoreHypotheses).n p.1 = (R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses) from
          R.generated_coordinate_fixed_point v X SiegelGeometryCoreHypotheses p (R.prime_eq_of_mem_selected_support hp), h_loc_1230 p.1]
    calc ∑ p ∈ R.polynomial_condition_of_lift ∪ R.valuation_support_1, GeneratedFunctionAlgebra.w.log_place_weight p * dist ((R.residue_section v X SiegelGeometryCoreHypotheses).n p) ProjectiveKobayashiChain.o
        = ∑ p ∈ R.polynomial_condition_of_lift, GeneratedFunctionAlgebra.w.log_place_weight p * dist ((R.residue_section v X SiegelGeometryCoreHypotheses).n p) ProjectiveKobayashiChain.o +
          ∑ p ∈ R.valuation_support_1, GeneratedFunctionAlgebra.w.log_place_weight p * dist ((R.residue_section v X SiegelGeometryCoreHypotheses).n p) ProjectiveKobayashiChain.o := Finset.sum_union hD
      _ = _ := congrArg₂ (· + ·) (e1.symm.trans spe_100) (e2.symm.trans finite_prime_condition_of_max_valuation_diff)
      _ ≤ W := h_mem_1423
  obtain ⟨p₁, p₂, -, hp₂, hlo_173, h_loc_19758, ha, hb, hc⟩ := height_bound_scaled_monomial GeneratedFunctionAlgebra.w.toMaskedCoefficientBounds GeneratedFunctionAlgebra.w.extension_set_of_finset GeneratedFunctionAlgebra.w.m0 GeneratedFunctionAlgebra.w.radial_contraction R.cp R.equivariant_residue_model
    (R.residue_section v X SiegelGeometryCoreHypotheses) (R.equivariant_residue_section v X SiegelGeometryCoreHypotheses) R.polynomial_condition_of_lift R.valuation_support_1 hD (by rw [hU]; rfl) (by rw [hU]; rfl)
    (fun p hp => R.local_order_on_valuation_support v X SiegelGeometryCoreHypotheses hp) (fun p hp => R.local_order_on_polynomial_support v X SiegelGeometryCoreHypotheses hp)
    yp shi_101 y2 (R.Z ^ 20) (GeneratedFunctionAlgebra.D + GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.h) (GeneratedFunctionAlgebra.h / GeneratedFunctionAlgebra.x) (GeneratedFunctionAlgebra.h / GeneratedFunctionAlgebra.x) δ₀ W
    (one_le_pow₀ map_zeta_ratio) hyp hyA hy2 h_loc_808 h_arg_3201 h_loc_8562 prime_bound_le h_le_6587 h_ne_zero_699 h_loc_13235
  rw [h_le_6445] at hlo_173 h_loc_19758 ha hc
  set μ := (EquivariantResidueModel.exists_radial_contraction_constant (L := L)).choose * GeneratedFunctionAlgebra.w.extension_set_of_finset * R.Z ^ 20 *
    Real.log (R.Z ^ 20 * (1 + Θ + W) / δ₀) ^ 2 + 10 with h_arg_11858
  set n := (R.residue_section v X SiegelGeometryCoreHypotheses).n with hn
  have h_loc_22623 : ∑ p ∈ R.polynomial_condition_of_lift, GeneratedFunctionAlgebra.w.log_place_weight p * ((R.equivariant_residue_model p).b yp (n p) + (R.equivariant_residue_model p).b shi_101 (n p) -
        (R.equivariant_residue_model p).b p₁ (n p)) +
      ∑ p ∈ R.valuation_support_1, GeneratedFunctionAlgebra.w.log_place_weight p * ((R.equivariant_residue_model p).b yp (n p) + (R.equivariant_residue_model p).b shi_101 (n p) -
        ((R.equivariant_residue_model p).b p₂ (n p) - (R.equivariant_residue_model p).b y2 (n p))) ≤
      GeneratedFunctionAlgebra.D + GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.h + GeneratedFunctionAlgebra.h / GeneratedFunctionAlgebra.x + GeneratedFunctionAlgebra.h / GeneratedFunctionAlgebra.x + 2 * μ := by
    rw [Finset.sum_union hD] at ha
    have e1 : ∑ p ∈ R.polynomial_condition_of_lift, GeneratedFunctionAlgebra.w.log_place_weight p * ((R.equivariant_residue_model p).b yp (n p) + (R.equivariant_residue_model p).b shi_101 (n p) -
          (R.equivariant_residue_model p).b p₁ (n p)) =
        ∑ p ∈ R.polynomial_condition_of_lift, GeneratedFunctionAlgebra.w.log_place_weight p * ((R.equivariant_residue_model p).b yp (n p) + (R.equivariant_residue_model p).b shi_101 (n p)) -
          ∑ p ∈ R.polynomial_condition_of_lift, GeneratedFunctionAlgebra.w.log_place_weight p * (R.equivariant_residue_model p).b p₁ (n p) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ => by ring
    have e2 : ∑ p ∈ R.valuation_support_1, GeneratedFunctionAlgebra.w.log_place_weight p * ((R.equivariant_residue_model p).b yp (n p) + (R.equivariant_residue_model p).b shi_101 (n p) -
          ((R.equivariant_residue_model p).b p₂ (n p) - (R.equivariant_residue_model p).b y2 (n p))) =
        ∑ p ∈ R.valuation_support_1, GeneratedFunctionAlgebra.w.log_place_weight p * ((R.equivariant_residue_model p).b yp (n p) + (R.equivariant_residue_model p).b shi_101 (n p)) -
          ∑ p ∈ R.valuation_support_1, GeneratedFunctionAlgebra.w.log_place_weight p * (R.equivariant_residue_model p).b p₂ (n p) +
          ∑ p ∈ R.valuation_support_1, GeneratedFunctionAlgebra.w.log_place_weight p * (R.equivariant_residue_model p).b y2 (n p) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    linarith only [ha, hb, hc, e1, e2]
  have h_loc_1940 : 0 ≤ 2 * dist yp (R.padic_family_element X) + 2 * dist shi_101 (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) + dist p₁ (yp ⊞₂ shi_101) + dist p₂ (p₁ ⊞₂ y2) +
      2 * dist y2 ((GeneratedFunctionAlgebra.x ^ 10).toNNReal • R.joint_observable_filtration X SiegelGeometryCoreHypotheses) := by positivity
  set E := 2 * dist yp (R.padic_family_element X) + 2 * dist shi_101 (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) + dist p₁ (yp ⊞₂ shi_101) + dist p₂ (p₁ ⊞₂ y2) +
      2 * dist y2 ((GeneratedFunctionAlgebra.x ^ 10).toNNReal • R.joint_observable_filtration X SiegelGeometryCoreHypotheses) with h_loc_18443
  have h_mem_538 : ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * ∑ b, (R.L' p).PairedCoordinateIndices (R.local_polynomial_bounds p.1 p.2 b) -
        3 * (GeneratedFunctionAlgebra.I + 1) * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) * ∑ p ∈ R.polynomial_condition_of_lift, GeneratedFunctionAlgebra.w.log_place_weight p * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p -
        E * ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * isi_100 (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses) ≤
      ∑ p ∈ R.polynomial_condition_of_lift, GeneratedFunctionAlgebra.w.log_place_weight p * ((R.equivariant_residue_model p).b yp (n p) + (R.equivariant_residue_model p).b shi_101 (n p) -
        (R.equivariant_residue_model p).b p₁ (n p)) := by
    have eA : ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 = ∑ p ∈ R.polynomial_condition_of_lift, GeneratedFunctionAlgebra.w.log_place_weight p * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p :=
      R.sum_lift_eq (fun p => GeneratedFunctionAlgebra.w.log_place_weight p * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p)
    have eT : ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * ((R.equivariant_residue_model p.1).b yp (n p.1) + (R.equivariant_residue_model p.1).b shi_101 (n p.1) -
          (R.equivariant_residue_model p.1).b p₁ (n p.1)) =
        ∑ p ∈ R.polynomial_condition_of_lift, GeneratedFunctionAlgebra.w.log_place_weight p * ((R.equivariant_residue_model p).b yp (n p) + (R.equivariant_residue_model p).b shi_101 (n p) -
          (R.equivariant_residue_model p).b p₁ (n p)) :=
      R.sum_lift_eq (fun p => GeneratedFunctionAlgebra.w.log_place_weight p * ((R.equivariant_residue_model p).b yp (n p) + (R.equivariant_residue_model p).b shi_101 (n p) - (R.equivariant_residue_model p).b p₁ (n p)))
    have s1 : ∑ p ∈ R.lie_102, (GeneratedFunctionAlgebra.w.log_place_weight p.1 * ∑ b, (R.L' p).PairedCoordinateIndices (R.local_polynomial_bounds p.1 p.2 b) -
          3 * (GeneratedFunctionAlgebra.I + 1) * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) * (GeneratedFunctionAlgebra.w.log_place_weight p.1 * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1) -
          E * (GeneratedFunctionAlgebra.w.log_place_weight p.1 * isi_100 (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses))) =
        ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * ∑ b, (R.L' p).PairedCoordinateIndices (R.local_polynomial_bounds p.1 p.2 b) -
          3 * (GeneratedFunctionAlgebra.I + 1) * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) * ∑ p ∈ R.polynomial_condition_of_lift, GeneratedFunctionAlgebra.w.log_place_weight p * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p -
          E * ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * isi_100 (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses) := by
      rw [← eA]
      simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    suffices hs : ∑ p ∈ R.lie_102, (GeneratedFunctionAlgebra.w.log_place_weight p.1 * ∑ b, (R.L' p).PairedCoordinateIndices (R.local_polynomial_bounds p.1 p.2 b) -
          3 * (GeneratedFunctionAlgebra.I + 1) * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) * (GeneratedFunctionAlgebra.w.log_place_weight p.1 * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1) -
          E * (GeneratedFunctionAlgebra.w.log_place_weight p.1 * isi_100 (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses))) ≤
        ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * ((R.equivariant_residue_model p.1).b yp (n p.1) + (R.equivariant_residue_model p.1).b shi_101 (n p.1) -
          (R.equivariant_residue_model p.1).b p₁ (n p.1)) by linarith only [hs, s1, eT]
    refine Finset.sum_le_sum fun p hp => ?_
    have hnp : n p.1 = (R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses) := R.local_average_fixed_point v X SiegelGeometryCoreHypotheses p (R.prime_gt_of_mem_disjoint_support hp)
    rw [hnp]
    have hvol : (R.equivariant_residue_model p.1).compact_chart_density_gluing ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)) = 0 :=
      ((R.equivariant_residue_model p.1).exists_alg_closed_valuation_extension.filtration_projection_properties _ (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)).2.1
    have hpc := GaloisCorrespondence_2.pairing_dist_le (R.equivariant_residue_model p.1) (yp := yp) (yh := R.padic_family_element X) (shi_101 := shi_101) (fa := R.differential_coordinate_value X SiegelGeometryCoreHypotheses)
      (p₁ := p₁) hvol
    rw [h_mem_942 p hp] at hpc
    obtain ⟨hc1, nor_101⟩ := hcc p hp
    have hg := mem_bot_of_is_algebraic p hp
    rw [Finset.sum_add_distrib] at hg
    have form_nonneg_of_mem := matrix_norm_nonneg (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)
    have h_le_3797 : (2 * dist yp (R.padic_family_element X) + 2 * dist shi_101 (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) + dist p₁ (yp ⊞₂ shi_101)) *
        isi_100 (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses) ≤ E * isi_100 (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses) := by
      refine mul_le_mul_of_nonneg_right ?_ form_nonneg_of_mem
      rw [h_loc_18443]
      linarith only [dist_nonneg (x := p₂) (y := p₁ ⊞₂ y2), dist_nonneg (x := y2) (y := (GeneratedFunctionAlgebra.x ^ 10).toNNReal • R.joint_observable_filtration X SiegelGeometryCoreHypotheses)]
    have inner : ∑ b, (R.L' p).PairedCoordinateIndices (R.local_polynomial_bounds p.1 p.2 b) - 3 * (GeneratedFunctionAlgebra.I + 1) * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 -
        E * isi_100 (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses) ≤
        (R.equivariant_residue_model p.1).b yp ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)) +
          (R.equivariant_residue_model p.1).b shi_101 ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)) -
          (R.equivariant_residue_model p.1).b p₁ ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)) := by
      linarith only [hg, hc1, nor_101, hpc, h_le_3797]
    linarith [mul_le_mul_of_nonneg_left inner (hwt p.1)]
  set G := ∑ ν : Fin GeneratedFunctionAlgebra.N, (R.r' * GeneratedFunctionAlgebra.a₀ * interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (R.S (.inl ν)) -
      GeneratedFunctionAlgebra.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) with h_loc_7129
  set h_loc_17020 := GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) + GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) + GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul * (GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ (-9 : ℝ)) +
      GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul * (GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 * (GeneratedFunctionAlgebra.x ^ 10)⁻¹ / 2) with h_arg_3884
  have h_le_4492 : 0 ≤ GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul := mul_nonneg (by positivity) h_lt_1262
  have ht : ((GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul.toNNReal : ℝ≥0) : ℝ) = GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul := Real.coe_toNNReal _ h_le_4492
  have h_ne_zero_906 : 0 < GeneratedFunctionAlgebra.x ^ 10 := pow_pos hx0 10
  have h_loc_19504 : (((GeneratedFunctionAlgebra.x ^ 10).toNNReal : ℝ≥0) : ℝ) = GeneratedFunctionAlgebra.x ^ 10 := Real.coe_toNNReal _ h_ne_zero_906.le
  have hρ : 0 < (GeneratedFunctionAlgebra.x ^ 10).toNNReal := Real.toNNReal_pos.2 h_ne_zero_906
  have hnq : isi_100 (R.padic_family_element X ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ^ 2 / (2 * GeneratedFunctionAlgebra.x ^ 10) ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 * (GeneratedFunctionAlgebra.x ^ 10)⁻¹ / 2 := by
    calc _ ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 / (2 * GeneratedFunctionAlgebra.x ^ 10) := div_le_div_of_nonneg_right hn1 (by positivity)
      _ = _ := by ring
  have hip : GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul * (matrix_family_bilinear_form (R.padic_family_element X ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses) (R.joint_observable_filtration X SiegelGeometryCoreHypotheses) + isi_100 (R.padic_family_element X ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ^ 2 / (2 * GeneratedFunctionAlgebra.x ^ 10)) ≤
      GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul * (R.log_q_card_factor + GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ (-9 : ℝ) + GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 * (GeneratedFunctionAlgebra.x ^ 10)⁻¹ / 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [h_loc_8795, hnq]) h_le_4492
  have h_le_2579 : isi_100 (R.generated_coordinate_element X SiegelGeometryCoreHypotheses) = GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul * isi_100 (R.joint_observable_filtration X SiegelGeometryCoreHypotheses) := by rw [h_loc_14360, gauss_valuation_smul, ht]
  have h_le_1657 : Real.log Q * (G - h_loc_17020) - E * ∑ p ∈ R.selected_support, GeneratedFunctionAlgebra.w.log_place_weight p.1 * isi_100 (R.generated_coordinate_element X SiegelGeometryCoreHypotheses) ≤
      ∑ p ∈ R.valuation_support_1, GeneratedFunctionAlgebra.w.log_place_weight p * ((R.equivariant_residue_model p).b yp (n p) + (R.equivariant_residue_model p).b shi_101 (n p) -
        ((R.equivariant_residue_model p).b p₂ (n p) - (R.equivariant_residue_model p).b y2 (n p))) := by
    have hlo_145 : ∑ p ∈ R.selected_support, GeneratedFunctionAlgebra.w.log_place_weight p.1 = Real.log Q := (R.sum_selected_support fun p => GeneratedFunctionAlgebra.w.log_place_weight p).trans h_loc_20749
    have eT : ∑ p ∈ R.selected_support, GeneratedFunctionAlgebra.w.log_place_weight p.1 * ((R.equivariant_residue_model p.1).b yp (n p.1) + (R.equivariant_residue_model p.1).b shi_101 (n p.1) -
          ((R.equivariant_residue_model p.1).b p₂ (n p.1) - (R.equivariant_residue_model p.1).b y2 (n p.1))) =
        ∑ p ∈ R.valuation_support_1, GeneratedFunctionAlgebra.w.log_place_weight p * ((R.equivariant_residue_model p).b yp (n p) + (R.equivariant_residue_model p).b shi_101 (n p) -
          ((R.equivariant_residue_model p).b p₂ (n p) - (R.equivariant_residue_model p).b y2 (n p))) :=
      R.sum_selected_support (fun p => GeneratedFunctionAlgebra.w.log_place_weight p * ((R.equivariant_residue_model p).b yp (n p) + (R.equivariant_residue_model p).b shi_101 (n p) -
        ((R.equivariant_residue_model p).b p₂ (n p) - (R.equivariant_residue_model p).b y2 (n p))))
    have s1 : ∑ p ∈ R.selected_support, (GeneratedFunctionAlgebra.w.log_place_weight p.1 * (G - h_loc_17020) - E * (GeneratedFunctionAlgebra.w.log_place_weight p.1 * isi_100 (R.generated_coordinate_element X SiegelGeometryCoreHypotheses))) =
        Real.log Q * (G - h_loc_17020) - E * ∑ p ∈ R.selected_support, GeneratedFunctionAlgebra.w.log_place_weight p.1 * isi_100 (R.generated_coordinate_element X SiegelGeometryCoreHypotheses) := by
      rw [← hlo_145]
      simp only [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    suffices hs : ∑ p ∈ R.selected_support, (GeneratedFunctionAlgebra.w.log_place_weight p.1 * (G - h_loc_17020) - E * (GeneratedFunctionAlgebra.w.log_place_weight p.1 * isi_100 (R.generated_coordinate_element X SiegelGeometryCoreHypotheses))) ≤
        ∑ p ∈ R.selected_support, GeneratedFunctionAlgebra.w.log_place_weight p.1 * ((R.equivariant_residue_model p.1).b yp (n p.1) + (R.equivariant_residue_model p.1).b shi_101 (n p.1) -
          ((R.equivariant_residue_model p.1).b p₂ (n p.1) - (R.equivariant_residue_model p.1).b y2 (n p.1))) by linarith only [hs, s1, eT]
    refine Finset.sum_le_sum fun p hp => ?_
    have hnp : n p.1 = (R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses) := R.generated_coordinate_fixed_point v X SiegelGeometryCoreHypotheses p (R.prime_eq_of_mem_selected_support hp)
    rw [hnp, h_le_2579]
    have hg := hgq p hp
    have hc := h_loc_4405 p hp
    have hpq := GaloisCorrespondence_2.scaled_pairing_sum_bound (R.equivariant_residue_model p.1) (yp := yp) (yh := R.padic_family_element X) (shi_101 := shi_101) (fa := R.differential_coordinate_value X SiegelGeometryCoreHypotheses)
      (F := R.joint_observable_filtration X SiegelGeometryCoreHypotheses) (p₁ := p₁) (p₂ := p₂) (y₂ := y2) GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul.toNNReal (GeneratedFunctionAlgebra.x ^ 10).toNNReal hρ hm1 par_101 thr_100 hp₂
    rw [← h_loc_18443, ht, h_loc_19504, ← h_loc_14360] at hpq
    have inner : G - h_loc_17020 - E * (GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul * isi_100 (R.joint_observable_filtration X SiegelGeometryCoreHypotheses)) ≤
        (R.equivariant_residue_model p.1).b yp ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) + (R.equivariant_residue_model p.1).b shi_101 ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) -
          ((R.equivariant_residue_model p.1).b p₂ ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) - (R.equivariant_residue_model p.1).b y2 ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses))) := by
      linarith only [hg, hc, hpq, hip, h_arg_3884]
    linarith [mul_le_mul_of_nonneg_left inner (hwt p.1)]
  have h_le_3716 : GeneratedFunctionAlgebra.x ^ (-8 : ℝ) = (GeneratedFunctionAlgebra.x ^ 8)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have billion_le_parameter : GeneratedFunctionAlgebra.x ^ (-9 : ℝ) = (GeneratedFunctionAlgebra.x ^ 9)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h_le_3738 : GeneratedFunctionAlgebra.x ^ (-11 : ℝ) = (GeneratedFunctionAlgebra.x ^ 11)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h_loc_20252 := RealRootBounds.pow_mul_inv_pow_le_one hx1 (show 1 ≤ 8 by norm_num)
  have h_loc_21369 := RealRootBounds.pow_mul_inv_pow_le_one hx1 (show 3 ≤ 8 by norm_num)
  have h_loc_23759 := RealRootBounds.pow_mul_inv_pow_le_one hx1 (show 3 ≤ 9 by norm_num)
  have h_loc_21754 := RealRootBounds.pow_mul_inv_pow_le_one hx1 (show 7 ≤ 10 by norm_num)
  have h_loc_4992 := RealRootBounds.pow_mul_inv_pow_le_one hx1 (show 8 ≤ 11 by norm_num)
  have h_le_466 : GeneratedFunctionAlgebra.h ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.h := by linarith only [mul_le_mul_of_nonneg_right hI h0]
  have h_loc_6890 : 3 * (GeneratedFunctionAlgebra.I + 1) * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) * ∑ p ∈ R.polynomial_condition_of_lift, GeneratedFunctionAlgebra.w.log_place_weight p * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p ≤
      6 * GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.h := by
    rw [h_le_3716]
    have hA : ∑ p ∈ R.polynomial_condition_of_lift, GeneratedFunctionAlgebra.w.log_place_weight p * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x ^ 3 := by
      rw [ha₀] at h_loc_12586; linarith only [h_loc_12586]
    have h_loc_9582 : 0 ≤ (GeneratedFunctionAlgebra.x ^ 8)⁻¹ := inv_nonneg.2 (pow_nonneg hx0.le 8)
    have hy : (GeneratedFunctionAlgebra.x ^ 8)⁻¹ * ∑ p ∈ R.polynomial_condition_of_lift, GeneratedFunctionAlgebra.w.log_place_weight p * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p ≤ GeneratedFunctionAlgebra.h := by
      linarith only [mul_le_mul_of_nonneg_left hA h_loc_9582, mul_le_mul_of_nonneg_left h_loc_21369 h0]
    linarith only [mul_le_mul_of_nonneg_left hy (by linarith only [hI] : (0 : ℝ) ≤ 3 * (GeneratedFunctionAlgebra.I + 1)),
      mul_le_mul_of_nonneg_right hI h0]
  have h_le_605 : h_loc_17020 ≤ 6 * GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.h := by
    rw [h_arg_3884, h_le_3716, billion_le_parameter]
    unfold ArithmeticEstimateData.etale_solution_of_mem_span_pow_mul
    rw [ha₀]
    linarith only [h_le_466, mul_le_mul_of_nonneg_left h_loc_20252 h_le_4952, mul_le_mul_of_nonneg_left h_loc_21369 h0,
      mul_le_mul_of_nonneg_left h_loc_23759 h_le_4952, mul_le_mul_of_nonneg_left h_loc_21754 h_le_4952]
  have h_mem_2399 : Real.sqrt GeneratedFunctionAlgebra.I * Real.sqrt GeneratedFunctionAlgebra.I = GeneratedFunctionAlgebra.I := Real.mul_self_sqrt (by linarith)
  have h_le_2998 : Real.sqrt GeneratedFunctionAlgebra.I ≤ GeneratedFunctionAlgebra.I := by
    have : 1 ≤ Real.sqrt GeneratedFunctionAlgebra.I := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hI
    nlinarith only [this, h_mem_2399]
  have h_le_3166 : Real.sqrt GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x := by
    have : 1 ≤ Real.sqrt GeneratedFunctionAlgebra.x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
    nlinarith only [this, Real.mul_self_sqrt hx0.le]
  have h_le_2154 : Real.log GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x := by linarith only [Real.log_le_sub_one_of_pos hx0]
  have h_le_2021 : 0 ≤ Real.log GeneratedFunctionAlgebra.x := Real.log_nonneg hx1
  have h_le_6585 : 0 ≤ (GeneratedFunctionAlgebra.x ^ 11)⁻¹ := inv_nonneg.2 (pow_nonneg hx0.le 11)
  have exists_normalized_moment_derivative : dist yp (R.padic_family_element X) * W ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.h := by
    have e : dist yp (R.padic_family_element X) ≤ (GeneratedFunctionAlgebra.x ^ 11)⁻¹ * (GeneratedFunctionAlgebra.x * Real.sqrt GeneratedFunctionAlgebra.I) * GeneratedFunctionAlgebra.x := by
      refine h_arg_4822.trans ?_
      rw [h_le_3738, Real.sqrt_mul hx0.le]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_3166 (Real.sqrt_nonneg _)) h_le_6585)
        h_le_2154 h_le_2021 (mul_nonneg h_le_6585 (mul_nonneg hx0.le (Real.sqrt_nonneg _)))
    calc dist yp (R.padic_family_element X) * W ≤ (GeneratedFunctionAlgebra.x ^ 11)⁻¹ * (GeneratedFunctionAlgebra.x * Real.sqrt GeneratedFunctionAlgebra.I) * GeneratedFunctionAlgebra.x * W :=
          mul_le_mul_of_nonneg_right e h_ne_zero_699
      _ = GeneratedFunctionAlgebra.h * (Real.sqrt GeneratedFunctionAlgebra.I * Real.sqrt GeneratedFunctionAlgebra.I) * (GeneratedFunctionAlgebra.x ^ 8 * (GeneratedFunctionAlgebra.x ^ 11)⁻¹) := by rw [h_loc_14994, ha₀]; ring
      _ ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.I * 1 := by rw [h_mem_2399]; exact mul_le_mul_of_nonneg_left h_loc_4992 (mul_nonneg h0 (by linarith only [hI]))
      _ = GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.h := by ring
  have hTi : (R.sc'.T)⁻¹ ≤ (GeneratedFunctionAlgebra.x ^ 6)⁻¹ := inv_anti₀ (pow_pos hx0 6) hT
  have h_le_2192 : (dist shi_101 (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) + dist y2 ((GeneratedFunctionAlgebra.x ^ 10).toNNReal • R.joint_observable_filtration X SiegelGeometryCoreHypotheses)) * W ≤ 2 * (GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.h) := by
    calc _ ≤ (2 * (GeneratedFunctionAlgebra.x ^ 6)⁻¹) * W := mul_le_mul_of_nonneg_right (by linarith only [h_arg_6709, h_arg_1982, hTi]) h_ne_zero_699
      _ = 2 * GeneratedFunctionAlgebra.h * Real.sqrt GeneratedFunctionAlgebra.I * (GeneratedFunctionAlgebra.x ^ 6 * (GeneratedFunctionAlgebra.x ^ 6)⁻¹) := by rw [h_loc_14994, ha₀]; ring
      _ = 2 * GeneratedFunctionAlgebra.h * Real.sqrt GeneratedFunctionAlgebra.I := by rw [mul_inv_cancel₀ (pow_ne_zero 6 hx0.ne'), mul_one]
      _ ≤ 2 * (GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.h) := by linarith only [mul_le_mul_of_nonneg_left h_le_2998 h0]
  have h_le_4275 : (dist p₁ (yp ⊞₂ shi_101) + dist p₂ (p₁ ⊞₂ y2)) * W ≤ 16 * (GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.h) := by
    have hr : δ₀ / (1 + Θ + W) * W ≤ δ₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [h_le_5806, h_ne_zero_699])]
      linarith only [mul_nonneg prime_bound_le.le h_le_5806.le]
    have hδ1 : δ₀ ≤ 1 := by
      rw [h_arg_13908]
      exact inv_le_one_of_one_le₀ (by linarith only [hx1, mul_nonneg hx0.le hΘ])
    calc _ ≤ (16 * (δ₀ / (1 + Θ + W))) * W := mul_le_mul_of_nonneg_right (by linarith only [hlo_173, h_loc_19758]) h_ne_zero_699
      _ ≤ 16 * 1 := by linarith only [hr, hδ1]
      _ ≤ 16 * (GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.h) := by linarith only [mul_le_mul hI hh zero_le_one (by linarith only [hI] : (0 : ℝ) ≤ GeneratedFunctionAlgebra.I)]
  have h_mem_1858 : E * ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * isi_100 (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses) +
      E * ∑ p ∈ R.selected_support, GeneratedFunctionAlgebra.w.log_place_weight p.1 * isi_100 (R.generated_coordinate_element X SiegelGeometryCoreHypotheses) ≤ 22 * GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.h := by
    have h_loc_14366 := mul_le_mul_of_nonneg_left h_mem_1423 h_loc_1940
    have h_loc_19727 : E * W = 2 * (dist yp (R.padic_family_element X) * W) +
        2 * ((dist shi_101 (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) + dist y2 ((GeneratedFunctionAlgebra.x ^ 10).toNNReal • R.joint_observable_filtration X SiegelGeometryCoreHypotheses)) * W) +
        (dist p₁ (yp ⊞₂ shi_101) + dist p₂ (p₁ ⊞₂ y2)) * W := by rw [h_loc_18443]; ring
    linarith only [h_loc_14366, h_loc_19727, exists_normalized_moment_derivative, h_le_2192, h_le_4275]
  have hG : G = R.r' * GeneratedFunctionAlgebra.a₀ * ∑ b, interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (GeneratedFunctionAlgebra.ControlledFiberMap b) -
      GeneratedFunctionAlgebra.a₀ / 2 * ∑ ν : Fin GeneratedFunctionAlgebra.N, ∑ τ, ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u) := by
    simp only [h_loc_7129, Finset.sum_sub_distrib, ← Finset.mul_sum, hem]
  have hfin := RealRootBounds.block_evaluation_bound hh hI h_le_4437.le hx ha₀ hμ h_loc_22623 h_mem_538 h_le_1657 h_loc_6890 h_le_605 h_mem_1858
  rw [hG] at hfin
  linarith only [hfin]

end GaloisAction_6

end ExtendedRiemannHypothesis_1
