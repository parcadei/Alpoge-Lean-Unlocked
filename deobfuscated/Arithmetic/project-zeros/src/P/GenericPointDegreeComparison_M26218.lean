module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.ConfigurationMapNormalization_M39691
public import P.FlatSumLe_M33625
public import P.ValuationComparisonOfLinearForms_M01431
public import P.CoordinateModulusComparison_M62235
public import P.WeightBoundOfPointwiseLe_M11702

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisPrimeAnalysis

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem generic_point_degree_comparison (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ p ∈ R.selected_support, ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses → ∀ bi : Fin GeneratedFunctionAlgebra.I × Fin R.exists_denominator_dual_derivation_basis,
      haveI := GeneratedFunctionAlgebra.modulus_ne_zero;
      -(GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / (2 * (Fintype.card R.FinitePadicDifferentialData : ℝ))) ≤
        (R.equivariant_residue_model p.1).b (R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S (.inr bi)))) GeneratedFunctionAlgebra.q (X (.inr bi)))
          ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := AuxiliaryParameterBounds.configuration_map_normalization (L := L) β₀ A a K₀ Q cH
  obtain ⟨h_arg_9060, h_le_5518⟩ := GaloisFamily_1.valuation_comparison_of_linear_forms (L := L) β₀ A a K₀ Q cH
  obtain ⟨extension_set_of_finset, hL⟩ := BlowupSequenceOpenCover.coordinate_modulus_comparison hH 3 3
  refine ⟨max (max cF h_arg_9060) extension_set_of_finset, fun h_arg_5990 hc eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨modular_invariant_identity, pol_113⟩ := hF h_arg_5990 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨h_arg_6608, h_arg_4255⟩ := h_le_5518 h_arg_5990 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max (max modular_invariant_identity h_arg_6608) 1, fun GeneratedFunctionAlgebra R hx p hp X SiegelGeometryCoreHypotheses h_le_664 bi => ?_⟩
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  have hx1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_right _ _) hx
  have hx0 : max modular_invariant_identity h_arg_6608 ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_left _ _) hx
  obtain ⟨h_loc_8418, h_loc_12139, -, -, -, -, -, h_arg_1249, -, -, -, -⟩ := pol_113 GeneratedFunctionAlgebra R (le_trans (le_max_left _ _) hx0)
  obtain ⟨h_loc_19247, -, -, -, -, -, h_le_910, -⟩ := h_arg_4255 GeneratedFunctionAlgebra R (le_trans (le_max_right _ _) hx0) p
  have h_le_5518 := h_loc_19247 X SiegelGeometryCoreHypotheses h_le_664
  set E : BlowupSequenceOpenCover L := R.L' p with hE
  have h_loc_852 : E.AffineRelationSystem h_arg_5990 := R.local_affine_relations p.1 p.2
  have hP : E.P = Q := (Finset.mem_filter.mp hp).2
  have h_loc_3705 : (1 : ℝ) ≤ Q := by exact_mod_cast R.q_prime.one_lt.le
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) R.number_field_measure_eq
  have hh : 0 ≤ GeneratedFunctionAlgebra.h := le_trans (pow_nonneg (by linarith [R.number_field_measure_eq]) _) R.scale_pow_le_height
  have ha₀ : 0 ≤ GeneratedFunctionAlgebra.a₀ := by unfold ArithmeticEstimateData.a₀; exact mul_nonneg hh (by linarith)
  have h_loc_3333 : ∀ (b : Fin GeneratedFunctionAlgebra.I) τ u, ∑ i ∈ Finset.range (E.preserves_product_and_polynomial + 1), ∑ k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b},
      R.S k.1 (E.DifferentialGeneratingSystem ^ i * τ) (u + i * Real.log E.P) ≤ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) / 2 := by
    intro b τ u
    have := h_loc_12139 p b τ u
    simpa only [GaloisExtension_3.sum_filter_eq_sum_fiber R.differential_coordinate_index b] using this
  have h_le_5363 : (0 : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 := by positivity
  have h_le_7658 : ∀ τ j, E.flat GeneratedFunctionAlgebra.a₀ (R.S (.inr bi)) τ j ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := fun τ j => by
    have h1 : (E.flat GeneratedFunctionAlgebra.a₀ (R.S (.inr bi)) τ j : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 :=
      GaloisExtension_3.flat_weight_le (h_loc_8418 p (R.differential_coordinate_index (.inr bi))) h_le_5363 (h_loc_3333 (R.differential_coordinate_index (.inr bi))) ⟨.inr bi, rfl⟩ τ j
    have h2 : (E.flat GeneratedFunctionAlgebra.a₀ (R.S (.inr bi)) τ j : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := by
      linarith [show (0 : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible from Nat.cast_nonneg _]
    exact_mod_cast h2
  obtain ⟨hm1, h_loc_17113, -, -, -, -, -, h_loc_5708, -⟩ := id h_le_5518
  have h_loc_9256 : E.EncodingSizeBounds GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (E.exists_multiple_of_eigenvalue_mem (E.flat GeneratedFunctionAlgebra.a₀ (R.S (.inr bi)))) GeneratedFunctionAlgebra.q :=
    ⟨hm1, by exact_mod_cast le_trans h_loc_17113 R.scale_identity, h_loc_17113, BlowupSequenceOpenCover.NumberFieldMeasure_10.weight_bound_of_pointwise_le E h_le_7658, h_loc_5708⟩
  have h_loc_14989 : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.base_prime.two_le
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_le_4998 : 2 * (R.q₀ : ℝ) ^ 3 * GeneratedFunctionAlgebra.x ^ 2 ≤ E.Z := by
    have h1 : 2 * (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := by
      calc 2 * (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) * (R.q₀ : ℝ) ^ 3 := by gcongr
        _ = (R.q₀ : ℝ) ^ (3 + 1) := by ring
        _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
          pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith [R.parameter_nonneg])
    have h3 := R.power_product_le_z
    calc 2 * (R.q₀ : ℝ) ^ 3 * GeneratedFunctionAlgebra.x ^ 2
        ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := by
          gcongr
      _ ≤ E.Z := h3
  have hβ : E.g.β = GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x / (R.q₀ : ℝ) ^ 3 := by rw [← R.β_eq]; exact R.place_beta_eq p.1 p.2
  have h_le_4492 : 0 ≤ GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul := by unfold ArithmeticEstimateData.etale_solution_of_mem_span_pow_mul; positivity
  have h_le_2278 : GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul ≤ (E.A : ℝ) := by
    unfold BlowupSequenceOpenCover.A
    rw [Real.coe_toNNReal _ (by rw [hβ]; positivity)]
    unfold ArithmeticEstimateData.etale_solution_of_mem_span_pow_mul ArithmeticEstimateData.a₀
    rw [hβ]
    have hq3 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hq3]
    have := mul_le_mul_of_nonneg_left h_le_4998 (mul_nonneg hh (by linarith : (0 : ℝ) ≤ GeneratedFunctionAlgebra.x))
    nlinarith [this]
  have hdvd : E.P ^ R.r' ∣ R.q' := by
    rw [hP]; unfold AuxiliaryParameterBounds.q'; exact Dvd.intro _ rfl
  have h_linIndep_34 : (R.r' : ℝ) ≤ E.Z ^ 3 := by
    have hS := (h_arg_1249 p hp).2.1
    rw [hP] at hS
    have h_le_468 : 1 ≤ E.Υ ^ 4 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne _))
    have hQq : (Q : ℝ) ^ R.r' ≤ GeneratedFunctionAlgebra.q := by
      have : Q ^ R.r' ≤ GeneratedFunctionAlgebra.q := le_trans (Nat.le_mul_of_pos_right _ h_le_468) hS
      exact_mod_cast this
    have h_loc_2990 : 1 ≤ Real.log Q := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      have : (5 : ℝ) ≤ Q := by exact_mod_cast R.five_le_q
      linarith
    have hr : (R.r' : ℝ) ≤ 2 * GeneratedFunctionAlgebra.x ^ 2 := by
      have h1 : (R.r' : ℝ) * Real.log Q ≤ Real.log GeneratedFunctionAlgebra.q := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hQq
      have h2 := GeneratedFunctionAlgebra.log_modulus_le
      nlinarith [Nat.cast_nonneg (α := ℝ) R.r']
    have h4 : 2 * GeneratedFunctionAlgebra.x ^ 2 ≤ E.Z := by
      have h := one_le_pow₀ (n := 3) (by linarith : (1 : ℝ) ≤ R.q₀)
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg GeneratedFunctionAlgebra.x)]
    calc (R.r' : ℝ) ≤ E.Z := le_trans hr h4
      _ ≤ E.Z ^ 3 := le_self_pow₀ map_zeta_ratio (by norm_num)
  have h_loc_13970 := (hL E (h_loc_852.mono (le_trans (le_max_right _ _) hc)) R.differential_coordinate_index GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible GeneratedFunctionAlgebra.q R.q' X SiegelGeometryCoreHypotheses (h_loc_19247 X SiegelGeometryCoreHypotheses h_le_664)
    R.r' GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul h_le_4492 h_le_2278 hdvd h_linIndep_34 (E.exists_multiple_of_eigenvalue_mem (E.flat GeneratedFunctionAlgebra.a₀ (R.S (.inr bi)))) (.inr bi) h_loc_9256).2
  have dimension_eq_1 : E.coordinate_family_value R.differential_coordinate_index (E.P ^ R.r') X SiegelGeometryCoreHypotheses = R.joint_observable_filtration X SiegelGeometryCoreHypotheses := by rw [hP]; rfl
  rw [dimension_eq_1] at h_loc_13970
  have eva_108 : (0 : ℝ) < (Fintype.card R.FinitePadicDifferentialData : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨.inr bi⟩)
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have h_loc_10043 : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) ≤ E.Z := (id h_le_5518).2.1
  have h_loc_12586 : GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 ≤ E.Z * GeneratedFunctionAlgebra.a₀ := by
    unfold ArithmeticEstimateData.eventual_branched_fiber_bound
    have hPQ : ((p.1.1.P : ℕ) : ℝ) = Q := by exact_mod_cast hP
    rw [hPQ, div_le_iff₀ (by linarith)]
    calc (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) * GeneratedFunctionAlgebra.a₀ ≤ E.Z * GeneratedFunctionAlgebra.a₀ := mul_le_mul_of_nonneg_right h_loc_10043 ha₀
      _ ≤ E.Z * GeneratedFunctionAlgebra.a₀ * Q := le_mul_of_one_le_right (mul_nonneg h_diff.le ha₀) h_loc_3705
  have h_le_3716 : 0 ≤ GeneratedFunctionAlgebra.x ^ (-8 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hI : (1 : ℝ) ≤ GeneratedFunctionAlgebra.I := by exact_mod_cast R.I_pos
  have hlo_101 : E.g.β * (E.Z ^ 3)⁻¹ ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / (2 * (Fintype.card R.FinitePadicDifferentialData : ℝ)) := by
    have shifted_commutator_sandwich_eq_zero : E.g.β * (E.Z ^ 2)⁻¹ ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / 2 / (Fintype.card R.FinitePadicDifferentialData : ℝ) := by
      rw [le_div_iff₀ eva_108]; linarith [h_le_910]
    have mul_106 : E.g.β * (E.Z ^ 3)⁻¹ = E.g.β * (E.Z ^ 2)⁻¹ / E.Z := by ring
    have scaled_product_le_scaled_sq : GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 / E.Z ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ := by
      rw [div_le_iff₀ h_diff]
      nlinarith [le_mul_of_one_le_left ha₀ hI, mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ha₀ hI) h_diff.le]
    have connected_invariant_open_comparison : 0 ≤ GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / (2 * (Fintype.card R.FinitePadicDifferentialData : ℝ)) := by positivity
    calc E.g.β * (E.Z ^ 3)⁻¹ = E.g.β * (E.Z ^ 2)⁻¹ / E.Z := mul_106
      _ ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / 2 / (Fintype.card R.FinitePadicDifferentialData : ℝ) / E.Z := div_le_div_of_nonneg_right shifted_commutator_sandwich_eq_zero h_diff.le
      _ = GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 / E.Z * (GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / (2 * (Fintype.card R.FinitePadicDifferentialData : ℝ))) := by ring
      _ ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ * (GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / (2 * (Fintype.card R.FinitePadicDifferentialData : ℝ))) := mul_le_mul_of_nonneg_right scaled_product_le_scaled_sq connected_invariant_open_comparison
      _ = GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / (2 * (Fintype.card R.FinitePadicDifferentialData : ℝ)) := by ring
  have hR : E.S = R.equivariant_residue_model p.1 := rfl
  have hℛ : E.ℛ = R.ℛ := rfl
  rw [hR, hℛ] at h_loc_13970
  exact le_trans (neg_le_neg hlo_101) h_loc_13970

end ExtendedRiemannHypothesis_1.GaloisPrimeAnalysis

end
