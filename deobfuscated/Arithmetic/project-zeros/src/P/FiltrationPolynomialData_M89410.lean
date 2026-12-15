module

public import P.ConfigurationMapNormalization_M39691
public import P.PrimitiveElementLowerBound_M78216
public import P.ExistsUniformGaloisConstants_M91300
public import P.WeightBoundOfPointwiseLe_M11702
public import P.BilinearFormLowerBound_M42036
public import P.PolarFamilyComparison_M02951
public import P.ExistsPadicValuationOfWindow_M08279
public import P.AbsoluteValueExtensionEstimate_M07619
public import P.FlatSumLe_M33625
public import P.BlockEvaluationBound_M41365
public import P.ValuationMatrixLeSqrt_M33990

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem AuxiliaryParameterBounds.filtration_polynomial_data (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses →
      matrix_family_bilinear_form (R.padic_family_element X ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses) (R.joint_observable_filtration X SiegelGeometryCoreHypotheses) ≤ R.log_q_card_factor + GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ (-9 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := AuxiliaryParameterBounds.configuration_map_normalization (L := L) β₀ A a K₀ Q cH
  obtain ⟨cN, hN⟩ := AuxiliaryParameterBounds.primitive_element_lower_bound (L := L) β₀ A a K₀ Q cH
  obtain ⟨extension_set_of_finset, hL⟩ := BlowupSequenceOpenCover.exists_uniform_galois_constants (L := L) hH 4 1
  obtain ⟨h_mem_1595, hB⟩ := GaloisAbsoluteValue.absolute_value_extension_estimate (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max cF cN) (max extension_set_of_finset 8), fun h_arg_5990 hc eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  have hcF : cF ≤ h_arg_5990 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hle_103 : cN ≤ h_arg_5990 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have extension_size_le : extension_set_of_finset ≤ h_arg_5990 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_le_1215 : 8 ≤ h_arg_5990 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  obtain ⟨modular_invariant_identity, hxF⟩ := hF h_arg_5990 hcF eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨h_le_6819, h_loc_6434⟩ := hN h_arg_5990 hle_103 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max (max modular_invariant_identity h_le_6819) (max h_mem_1595 (100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1))),
    fun GeneratedFunctionAlgebra R hx X SiegelGeometryCoreHypotheses h_le_664 => ?_⟩
  have h_le_1419 : modular_invariant_identity ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_le_2412 : h_le_6819 ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_le_4918 : h_mem_1595 ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have h_loc_2944 : 100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1) ≤ GeneratedFunctionAlgebra.x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by
    have : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    exact_mod_cast this
  have h_loc_15761 : 100 ≤ GeneratedFunctionAlgebra.x := by nlinarith
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  have hx1 : 1 ≤ GeneratedFunctionAlgebra.x := by linarith
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  obtain ⟨h_loc_8418, h_loc_12139, h_arg_1022, h_loc_14658, h_arg_13196, h_arg_3413, h_arg_13861, -, h_arg_8179, hdi_100, h_le_5228, h_loc_12374⟩ := hxF GeneratedFunctionAlgebra R h_le_1419
  obtain ⟨-, -, -, -, -, h_loc_16020⟩ := h_loc_6434 GeneratedFunctionAlgebra R h_le_2412 X SiegelGeometryCoreHypotheses h_le_664
  have hX1 := hB eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 c B GeneratedFunctionAlgebra R h_le_4918
  have hlo_168 : Num_100 L ⟨R.q₀, R.base_prime⟩ := by
    show ¬ ((R.q₀ : ℕ) : ℤ) ∣ NumberField.discr L
    intro hdvd
    have eva_108 : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
    have h1 : R.q₀ ≤ (NumberField.discr L).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      rw [Int.natAbs_natCast] at this
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr eva_108) this
    have h2 : ((NumberField.discr L).natAbs : ℤ) ≤ K₀ := by
      rw [Int.natCast_natAbs]; exact R.nat_abs_discr_le_of_generator
    have h3 := R.threshold_lt_initial_q
    omega
  obtain ⟨p₀, hp₀⟩ := IntegralIdealChoice.exists_padic_valuation_of_window ⟨R.q₀, R.base_prime⟩ hlo_168
  have hP : (p₀.1.P : ℕ) = R.q₀ := by rw [hp₀]
  have hmem : p₀ ∈ R.supp := (R.mem_supp p₀).2 (Or.inl ⟨by rw [hP]; exact R.threshold_lt_initial_q,
    by rw [hP]; exact Nat.le_self_pow two_ne_zero _⟩)
  set p : R.supp := ⟨p₀, hmem⟩ with h_arg_135
  have hPp : (p.1.1.P : ℕ) = R.q₀ := hP
  set E : BlowupSequenceOpenCover L := R.L' p with hE
  have h_loc_852 : E.AffineRelationSystem h_arg_5990 := R.local_affine_relations p₀ hmem
  have h_loc_5202 : E.P = R.q₀ := hP
  set f : R.FinitePadicDifferentialData → BlowupSequenceOpenCover.PolynomialListBounds L := fun k => E.flat GeneratedFunctionAlgebra.a₀ (R.S k) with h_arg_849
  have h_loc_3333 : ∀ (b : Fin GeneratedFunctionAlgebra.I) τ u, ∑ i ∈ Finset.range (E.preserves_product_and_polynomial + 1), ∑ k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b},
      R.S k.1 (E.DifferentialGeneratingSystem ^ i * τ) (u + i * Real.log E.P) ≤ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) / 2 := by
    intro b τ u
    have := h_loc_12139 p b τ u
    simpa only [GaloisExtension_3.sum_filter_eq_sum_fiber R.differential_coordinate_index b] using this
  have h_loc_16917 : ∀ (b : Fin GeneratedFunctionAlgebra.I) τ u, ∑ i ∈ Finset.range (E.preserves_product_and_polynomial + 1), ∑ k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b},
      R.S k.1 (E.DifferentialGeneratingSystem ^ i * τ) (u + i * Real.log E.P) ≤ GeneratedFunctionAlgebra.sc.n := by
    intro b τ u
    have := h_arg_1022 p hPp b τ u
    simpa only [GaloisExtension_3.sum_filter_eq_sum_fiber R.differential_coordinate_index b] using this
  have h_le_5363 : (0 : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 := by positivity
  have h_le_7658 : ∀ k τ j, f k τ j ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := fun k τ j => by
    have h1 : (f k τ j : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 :=
      GaloisExtension_3.flat_weight_le (h_loc_8418 p (R.differential_coordinate_index k)) h_le_5363 (h_loc_3333 (R.differential_coordinate_index k)) ⟨k, rfl⟩ τ j
    have h2 : (f k τ j : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := by linarith [show (0 : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible from Nat.cast_nonneg _]
    exact_mod_cast h2
  have hdisj : ∀ k k', k ≠ k' → R.differential_coordinate_index k = R.differential_coordinate_index k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0 :=
    fun k k' h_le_515 hb τ j h0 => GaloisExtension_3.flat_eq_zero_of_disjoint (h_loc_8418 p (R.differential_coordinate_index k))
      (k := ⟨k, rfl⟩) (k' := ⟨k', hb.symm⟩) (fun h => h_le_515 (congrArg Subtype.val h)) τ j h0
  have h_loc_18428 : ∀ b V, E.conjugate_index_1 (fun τ j => ∑ k₁ ∈ Finset.univ.filter (fun k₁ => R.differential_coordinate_index k₁ = b), f k₁ τ j) V ≤
      GeneratedFunctionAlgebra.sc.n := by
    intro b V
    have h := GaloisExtension_3.flat_sum_le (h_loc_8418 p b) (h_loc_16917 b) V
    have he : (fun τ j => ∑ k₁ ∈ Finset.univ.filter (fun k₁ => R.differential_coordinate_index k₁ = b), f k₁ τ j) =
        (fun τ j => ∑ k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b}, E.flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j) := by
      funext τ j; exact GaloisExtension_3.sum_filter_eq_sum_fiber R.differential_coordinate_index b (fun k => f k τ j)
    rw [he]; exact_mod_cast h
  have ha := R.parameter_nonneg
  have map_zeta_ratio : (1 : ℝ) ≤ R.Z := by linarith [R.number_field_measure_eq]
  have h_le_4740 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.base_prime.one_lt.le
  have h_le_7687 : GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ h_le_4740
    have h3 : 0 ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    nlinarith [R.power_product_le_z]
  have h_loc_21712 : GeneratedFunctionAlgebra.x ^ (120 : ℕ) ≤ R.Z := by
    refine le_trans ?_ h_le_7687
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have h_le_4468 : GeneratedFunctionAlgebra.x ^ (4 : ℕ) ≤ R.Z := (pow_le_pow_right₀ hx1 (by norm_num)).trans h_loc_21712
  have h_loc_478 : R.Z ≤ R.Z ^ 4 := le_self_pow₀ map_zeta_ratio (by norm_num)
  have h_loc_2342 : (GeneratedFunctionAlgebra.I : ℝ) ≤ R.Z := by
    refine GeneratedFunctionAlgebra.mem_section_of_mem_ideal.trans (le_trans ?_ h_le_7687)
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_le_2021 : 0 < Real.log GeneratedFunctionAlgebra.x := Real.log_pos (by linarith)
  have h_le_2154 : Real.log GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have h_le_2206 : 1 ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := by
    unfold ArithmeticEstimateData.minpoly_eq_of_monic_irreducible; exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have h_loc_4474 : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) ≤ R.Z := by
    have h1 : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) < GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 + 1 := by
      unfold ArithmeticEstimateData.minpoly_eq_of_monic_irreducible; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ 2 := by gcongr
    have h3 : GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ 2 + 1 ≤ GeneratedFunctionAlgebra.x ^ 4 := by nlinarith
    linarith
  have h_loc_8460 : (100 : ℝ) ≤ R.q₀ := by
    have h1 : GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8)) := by
      conv_lhs => rw [← Real.rpow_one GeneratedFunctionAlgebra.x]
      exact Real.rpow_le_rpow_of_exponent_le hx1
        (by have : (0 : ℝ) ≤ (a + 12) * cH := by positivity
            linarith)
    linarith [R.generator_pow_le_threshold]
  have hτ : R.sc'.τ ≤ 1 := com_125.Field.Quantitative_1.GaloisExtension_5.tau_le_one_1 R.sc'
  have hD1 : (1 : ℝ) ≤ Fintype.card GeneratedFunctionAlgebra.w.D := by rw [← com_125.Field.Quantitative_1.GaloisExtension_5.card_galois_eq_card_index GeneratedFunctionAlgebra.w]; exact exists_normalized_moment_derivative
  have h_loc_12463 : (0 : ℝ) < R.q' := by exact_mod_cast NeZero.pos R.q'
  have h_loc_10235 : (R.q' : ℝ) ≤ GeneratedFunctionAlgebra.q := by
    have tan_101 : (0 : ℝ) ≤ GeneratedFunctionAlgebra.q := Nat.cast_nonneg _
    have h1 : (R.q' : ℝ) ≤ Fintype.card GeneratedFunctionAlgebra.w.D * R.q' := le_mul_of_one_le_left h_loc_12463.le hD1
    have h2 : R.sc'.τ * GeneratedFunctionAlgebra.q ≤ 1 * GeneratedFunctionAlgebra.q := mul_le_mul_of_nonneg_right hτ tan_101
    linarith [hdi_100]
  have h_mem_2316 : (Fintype.card (Fin GeneratedFunctionAlgebra.I) : ℝ) ≤ E.Z ^ 4 := by rw [Fintype.card_fin]; exact h_loc_2342.trans h_loc_478
  have h_loc_21733 : (Fintype.card R.FinitePadicDifferentialData : ℝ) ≤ E.Z ^ 4 := h_le_5228.trans h_loc_478
  have h_le_6846 : E.galois_weight_bound_3 R.FinitePadicDifferentialData GeneratedFunctionAlgebra.q ≤ E.Z ^ 4 := h_loc_12374.trans h_loc_478
  have h_mem_1325 : E.galois_weight_bound_3 (Fin GeneratedFunctionAlgebra.I) R.q' ≤ E.Z ^ 4 := by
    show (Fintype.card (Fin GeneratedFunctionAlgebra.I) : ℝ) * Fintype.card GeneratedFunctionAlgebra.w.D * Real.log R.q' ≤ R.Z ^ 4
    rw [Fintype.card_fin, ← com_125.Field.Quantitative_1.GaloisExtension_5.card_galois_eq_card_index GeneratedFunctionAlgebra.w]
    have hl : Real.log R.q' ≤ 2 * GeneratedFunctionAlgebra.x ^ 2 := (Real.log_le_log h_loc_12463 h_loc_10235).trans GeneratedFunctionAlgebra.log_modulus_le
    have hlo_200 : 0 ≤ Real.log R.q' := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne R.q'))
    have hdx : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ GeneratedFunctionAlgebra.x := by nlinarith
    have h_le_8747 : 2 * GeneratedFunctionAlgebra.x ^ 3 ≤ R.Z := by nlinarith
    calc (GeneratedFunctionAlgebra.I : ℝ) * Fintype.card (L ≃ₐ[ℚ] L) * Real.log R.q' ≤ R.Z * GeneratedFunctionAlgebra.x * (2 * GeneratedFunctionAlgebra.x ^ 2) := by gcongr
      _ = R.Z * (2 * GeneratedFunctionAlgebra.x ^ 3) := by ring
      _ ≤ R.Z * R.Z := mul_le_mul_of_nonneg_left h_le_8747 (by linarith)
      _ ≤ R.Z ^ 4 := by rw [← sq]; exact pow_le_pow_right₀ map_zeta_ratio (by norm_num)
  have h_loc_1951 : GeneratedFunctionAlgebra.q * E.Υ ≤ E.top := by
    have h1 : (GeneratedFunctionAlgebra.q : ℝ) * E.Υ ≤ Real.exp (R.Z ^ 2) := (h_arg_13861 p).2.2.2
    have h2 : Real.exp (R.Z ^ 2) ≤ Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) :=
      Real.exp_le_exp.2 ((pow_le_pow_right₀ map_zeta_ratio (by norm_num)).trans (Nat.le_ceil _))
    have h3 : Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) ≤ (E.P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by rw [h_loc_5202]; linarith [Real.exp_one_lt_d9]) _
    have h4 : ((GeneratedFunctionAlgebra.q * E.Υ : ℕ) : ℝ) ≤ (E.top : ℝ) := by
      have ht : (E.top : ℝ) = (E.P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
        show ((E.P ^ ⌈R.Z ^ 5⌉₊ : ℕ) : ℝ) = _
        exact Nat.cast_pow _ _
      rw [ht]; push_cast; linarith
    exact_mod_cast h4
  have h_loc_19247 : E.galois_coordinate_compatibility_1 4 R.differential_coordinate_index GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible GeneratedFunctionAlgebra.q R.q' X SiegelGeometryCoreHypotheses :=
    ⟨h_le_2206, h_loc_4474, h_le_664, h_mem_2316, h_loc_21733, h_le_6846, h_mem_1325, h_arg_13196, h_arg_3413, hdi_100, h_loc_1951, (h_arg_13861 p).2.2.1⟩
  have h_loc_23479 : E.RelativeDifferentialPointData GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible GeneratedFunctionAlgebra.sc.n R.q' := h_arg_8179 p hPp
  have hnx : (GeneratedFunctionAlgebra.sc.n : ℝ) ≤ 2 * GeneratedFunctionAlgebra.x ^ 2 := by
    have h1 : R.q₀ ^ GeneratedFunctionAlgebra.sc.n ≤ R.q' := by
      have := h_loc_23479.2.1
      rw [h_loc_5202] at this
      exact le_trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) this
    have h_loc_21736 : ((R.q₀ ^ GeneratedFunctionAlgebra.sc.n : ℕ) : ℝ) ≤ R.q' := by exact_mod_cast h1
    push_cast at h_loc_21736
    have h2 : (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n ≤ GeneratedFunctionAlgebra.q := h_loc_21736.trans h_loc_10235
    have level_ne_one : 1 ≤ Real.log R.q₀ := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1)
        ((Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 100)).trans h_loc_8460)
    have h3 : (GeneratedFunctionAlgebra.sc.n : ℝ) * Real.log R.q₀ ≤ Real.log GeneratedFunctionAlgebra.q := by
      rw [← Real.log_pow]; exact Real.log_le_log (pow_pos (by linarith only [h_loc_8460]) _) h2
    have h4 : (GeneratedFunctionAlgebra.sc.n : ℝ) ≤ GeneratedFunctionAlgebra.sc.n * Real.log R.q₀ := le_mul_of_one_le_right (Nat.cast_nonneg _) level_ne_one
    linarith only [h3, h4, GeneratedFunctionAlgebra.log_modulus_le]
  have h_loc_6305 : (GeneratedFunctionAlgebra.sc.n : ℝ) ≤ E.Z ^ 3 := by
    have h1 : 2 * GeneratedFunctionAlgebra.x ^ 2 ≤ R.Z := by
      have h_le_8449 : (2 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ 2 := by nlinarith only [h_loc_15761]
      calc 2 * GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ 2 * GeneratedFunctionAlgebra.x ^ 2 := mul_le_mul_of_nonneg_right h_le_8449 (sq_nonneg _)
        _ = GeneratedFunctionAlgebra.x ^ 4 := by ring
        _ ≤ R.Z := h_le_4468
    have h_loc_23581 : R.Z ≤ R.Z ^ 3 := le_self_pow₀ map_zeta_ratio (by norm_num)
    show (GeneratedFunctionAlgebra.sc.n : ℝ) ≤ R.Z ^ 3
    linarith
  have hq' : R.q' = Q ^ R.r' * E.P ^ GeneratedFunctionAlgebra.sc.n := by
    show Q ^ R.r' * R.q₀ ^ GeneratedFunctionAlgebra.sc.n = Q ^ R.r' * E.P ^ GeneratedFunctionAlgebra.sc.n
    rw [h_loc_5202]
  have hcop : (Q ^ R.r').Coprime E.P := by
    rw [h_loc_5202]
    exact Nat.Coprime.pow_left _ ((Nat.coprime_primes R.q_prime R.base_prime).2
      (by have := R.q_le_initial_bound; have := R.threshold_lt_initial_q; omega))
  have h_loc_8795 := hL E (h_loc_852.mono extension_size_le) R.differential_coordinate_index GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible GeneratedFunctionAlgebra.q R.q' X SiegelGeometryCoreHypotheses h_loc_19247 f h_le_7658 hdisj GeneratedFunctionAlgebra.sc.n (Q ^ R.r')
    h_loc_18428 h_loc_6305 h_loc_23479 hq' hcop
  have h_diff : 0 < R.Z := by linarith
  have hcR : 8 ≤ R.nat_matrix_to_real := le_trans h_le_1215 h_loc_852.1
  have hU : siegel_uniformization_1 (fun o (k : R.FinitePadicDifferentialData) => X k o) :=
    FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun o (k : R.FinitePadicDifferentialData) => X k o) (E' := fun o (b : Fin GeneratedFunctionAlgebra.I) => SiegelGeometryCoreHypotheses b o) h_le_664
  have h_loc_10156 : ∀ k, siegel_uniformization_1 (X k) := fun k => (joint_iff_marginals_and_independence.mp hU).1 k
  have hme_102 : ∀ k, SublatticeShiftAndTailConditions GeneratedFunctionAlgebra.w R.sc' R.nat_matrix_to_real R.B' GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (E.exists_multiple_of_eigenvalue_mem (f k)) := fun k =>
    ⟨(h_loc_14658 k).1, (h_loc_14658 k).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, BlowupSequenceOpenCover.NumberFieldMeasure_10.weight_bound_of_pointwise_le E (fun τ j => h_le_7658 k τ j)⟩
  set pair_condition_1 : R.FinitePadicDifferentialData → GeneratedFunctionAlgebra.w.W.M.F := fun k => R.ℛ.pow_100 (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k)) GeneratedFunctionAlgebra.q (X k) with h_loc_99
  set derivation_expansion_with_integral_remainder : R.FinitePadicDifferentialData → GeneratedFunctionAlgebra.w.W.M.F := fun k => R.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (f k)) GeneratedFunctionAlgebra.q (X k) with hyc
  have h_loc_16162 : R.padic_family_element X = prime_power_fiber_scaling_finset_sum Finset.univ pair_condition_1 := rfl
  have h_loc_12723 : dist (R.padic_family_element X) (prime_power_fiber_scaling_finset_sum Finset.univ derivation_expansion_with_integral_remainder) ^ 2 = ∑ k, dist (pair_condition_1 k) (derivation_expansion_with_integral_remainder k) ^ 2 := by
    rw [h_loc_16162]
    exact EquivariantArithmeticFamily.polar_cone_family_comparison_1 (w := GeneratedFunctionAlgebra.w) hU pair_condition_1 derivation_expansion_with_integral_remainder
      (fun k => R.ℛ.preserved_under_nonneg_shift (X k) (h_loc_14658 k) h_arg_13196 (h_loc_10156 k)) (fun k => R.ℛ.preserved_under_nonneg_shift (X k) (hme_102 k) h_arg_13196 (h_loc_10156 k))
      (fun k => R.ℛ.fix (X k) (h_loc_14658 k) h_arg_13196 (h_loc_10156 k)) (fun k => R.ℛ.fix (X k) (hme_102 k) h_arg_13196 (h_loc_10156 k))
  have hk : ∀ k, dist (pair_condition_1 k) (derivation_expansion_with_integral_remainder k) ^ 2 ≤
      galois_weight_pairing_1 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k)) (E.exists_multiple_of_eigenvalue_mem (f k)) + R.sc'.e * R.sc'.T ^ 2 :=
    fun k => R.ℛ.constant_radius_family_estimate (by omega) (by omega) (h_loc_14658 k) (hme_102 k) h_arg_13196 (h_loc_10156 k)
  have h_loc_11788 : ∀ b : Fin GeneratedFunctionAlgebra.I, ∑ k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b},
      galois_weight_pairing_1 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k.1)) (E.exists_multiple_of_eigenvalue_mem (f k.1)) ≤
        Fintype.card (L ≃ₐ[ℚ] L) * GeneratedFunctionAlgebra.sc.n * (8 * GeneratedFunctionAlgebra.x ^ (-27 : ℝ)) := by
    intro b
    refine le_trans (BlowupSequenceOpenCover.galois_step_sum_bound (h_loc_8418 p b) GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible) ?_
    exact mul_le_mul_of_nonneg_left (hX1 p hPp) (by positivity)
  have h_loc_4651 : ∑ k, galois_weight_pairing_1 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k)) (E.exists_multiple_of_eigenvalue_mem (f k)) ≤
      GeneratedFunctionAlgebra.I * (Fintype.card (L ≃ₐ[ℚ] L) * GeneratedFunctionAlgebra.sc.n * (8 * GeneratedFunctionAlgebra.x ^ (-27 : ℝ))) := by
    rw [← Fintype.sum_fiberwise R.differential_coordinate_index (fun k => galois_weight_pairing_1 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k)) (E.exists_multiple_of_eigenvalue_mem (f k)))]
    calc _ ≤ ∑ _b : Fin GeneratedFunctionAlgebra.I, (Fintype.card (L ≃ₐ[ℚ] L) * GeneratedFunctionAlgebra.sc.n * (8 * GeneratedFunctionAlgebra.x ^ (-27 : ℝ)) : ℝ) :=
          Finset.sum_le_sum fun b _ => h_loc_11788 b
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have pol_110 : (1 : ℝ) ≤ R.sc'.T := le_trans (by norm_num) R.sc'.hundred_le_thirtieth_power
  have adj_101 : 0 < R.sc'.T := by linarith
  have h_loc_6344 : R.sc'.e * R.sc'.T ^ 2 ≤ (R.Z ^ 2)⁻¹ := by
    have he : R.sc'.e ≤ (R.sc'.T ^ R.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
    have h_loc_20097 : R.sc'.T ^ 8 ≤ R.sc'.T ^ R.nat_matrix_to_real := pow_le_pow_right₀ pol_110 hcR
    have hZT : R.Z ^ 8 ≤ R.sc'.T := le_trans (pow_le_pow_right₀ map_zeta_ratio h_le_1215) h_loc_852.2.1
    calc R.sc'.e * R.sc'.T ^ 2 ≤ (R.sc'.T ^ 8)⁻¹ * R.sc'.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans (inv_anti₀ (pow_pos adj_101 8) h_loc_20097)) (sq_nonneg _)
      _ = (R.sc'.T ^ 6)⁻¹ := by
          rw [show R.sc'.T ^ 8 = R.sc'.T ^ 6 * R.sc'.T ^ 2 by ring, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 2 adj_101.ne'), mul_one]
      _ ≤ (R.sc'.T)⁻¹ := inv_anti₀ adj_101 (le_self_pow₀ pol_110 (by norm_num))
      _ ≤ (R.Z ^ 8)⁻¹ := inv_anti₀ (pow_pos h_diff 8) hZT
      _ ≤ (R.Z ^ 2)⁻¹ := inv_anti₀ (pow_pos h_diff 2) (pow_le_pow_right₀ map_zeta_ratio (by norm_num))
  have h_loc_22568 : (Fintype.card R.FinitePadicDifferentialData : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z⁻¹ := by
    calc (Fintype.card R.FinitePadicDifferentialData : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z * (R.Z ^ 2)⁻¹ :=
          mul_le_mul h_le_5228 h_loc_6344 (mul_nonneg R.sc'.ramification_index_pos.le (sq_nonneg _)) h_diff.le
      _ = R.Z⁻¹ := by rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ h_diff.ne', one_mul]
  have h_loc_8971 : GeneratedFunctionAlgebra.x ^ (-27 : ℝ) = (GeneratedFunctionAlgebra.x ^ 27)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have h_loc_6364 : (GeneratedFunctionAlgebra.sc.n : ℝ) * (GeneratedFunctionAlgebra.x ^ 27)⁻¹ ≤ 2 * (GeneratedFunctionAlgebra.x ^ 25)⁻¹ := by
    have hx2 : GeneratedFunctionAlgebra.x ^ 2 ≠ 0 := pow_ne_zero 2 hx0.ne'
    have h_loc_10886 : (0 : ℝ) ≤ (GeneratedFunctionAlgebra.x ^ 25)⁻¹ := inv_nonneg.2 (pow_nonneg hx0.le _)
    rw [show GeneratedFunctionAlgebra.x ^ 27 = GeneratedFunctionAlgebra.x ^ 25 * GeneratedFunctionAlgebra.x ^ 2 by ring, mul_inv, ← mul_assoc]
    calc (GeneratedFunctionAlgebra.sc.n : ℝ) * (GeneratedFunctionAlgebra.x ^ 25)⁻¹ * (GeneratedFunctionAlgebra.x ^ 2)⁻¹ ≤ 2 * GeneratedFunctionAlgebra.x ^ 2 * (GeneratedFunctionAlgebra.x ^ 25)⁻¹ * (GeneratedFunctionAlgebra.x ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnx h_loc_10886) (inv_nonneg.2 (sq_nonneg _))
      _ = 2 * (GeneratedFunctionAlgebra.x ^ 25)⁻¹ * (GeneratedFunctionAlgebra.x ^ 2 * (GeneratedFunctionAlgebra.x ^ 2)⁻¹) := by ring
      _ = 2 * (GeneratedFunctionAlgebra.x ^ 25)⁻¹ := by rw [mul_inv_cancel₀ hx2, mul_one]
  have hS2 : dist (R.padic_family_element X) (prime_power_fiber_scaling_finset_sum Finset.univ derivation_expansion_with_integral_remainder) ^ 2 ≤
      16 * GeneratedFunctionAlgebra.I * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (GeneratedFunctionAlgebra.x ^ 25)⁻¹ + R.Z⁻¹ := by
    rw [h_loc_12723]
    have hs1 : ∑ k, dist (pair_condition_1 k) (derivation_expansion_with_integral_remainder k) ^ 2 ≤ ∑ k, galois_weight_pairing_1 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k)) (E.exists_multiple_of_eigenvalue_mem (f k)) +
        Fintype.card R.FinitePadicDifferentialData * (R.sc'.e * R.sc'.T ^ 2) := by
      calc _ ≤ ∑ k, (galois_weight_pairing_1 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k)) (E.exists_multiple_of_eigenvalue_mem (f k)) + R.sc'.e * R.sc'.T ^ 2) :=
            Finset.sum_le_sum fun k _ => hk k
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hI0 : (0 : ℝ) ≤ GeneratedFunctionAlgebra.I := Nat.cast_nonneg _
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
    have h_loc_3471 : (GeneratedFunctionAlgebra.I : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) * GeneratedFunctionAlgebra.sc.n * (8 * GeneratedFunctionAlgebra.x ^ (-27 : ℝ))) ≤
        16 * GeneratedFunctionAlgebra.I * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (GeneratedFunctionAlgebra.x ^ 25)⁻¹ := by
      rw [h_loc_8971]
      have h_loc_9582 : (0 : ℝ) ≤ 8 * GeneratedFunctionAlgebra.I * Fintype.card (L ≃ₐ[ℚ] L) := by positivity
      calc (GeneratedFunctionAlgebra.I : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) * GeneratedFunctionAlgebra.sc.n * (8 * (GeneratedFunctionAlgebra.x ^ 27)⁻¹)) =
            8 * GeneratedFunctionAlgebra.I * Fintype.card (L ≃ₐ[ℚ] L) * ((GeneratedFunctionAlgebra.sc.n : ℝ) * (GeneratedFunctionAlgebra.x ^ 27)⁻¹) := by ring
        _ ≤ 8 * GeneratedFunctionAlgebra.I * Fintype.card (L ≃ₐ[ℚ] L) * (2 * (GeneratedFunctionAlgebra.x ^ 25)⁻¹) := mul_le_mul_of_nonneg_left h_loc_6364 h_loc_9582
        _ = _ := by ring
    linarith
  have h_le_4042 : matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ derivation_expansion_with_integral_remainder ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses) (R.joint_observable_filtration X SiegelGeometryCoreHypotheses) ≤ R.log_q_card_factor + (R.Z ^ 1)⁻¹ := h_loc_8795
  have hlip : matrix_family_bilinear_form (R.padic_family_element X ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses) (R.joint_observable_filtration X SiegelGeometryCoreHypotheses) - matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ derivation_expansion_with_integral_remainder ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses) (R.joint_observable_filtration X SiegelGeometryCoreHypotheses) ≤
      isi_100 (R.joint_observable_filtration X SiegelGeometryCoreHypotheses) * dist (R.padic_family_element X ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses) (prime_power_fiber_scaling_finset_sum Finset.univ derivation_expansion_with_integral_remainder ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses) := by
    rw [MetricCone.matrix_family_pairing_comm (R.padic_family_element X ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses), MetricCone.matrix_family_pairing_comm (prime_power_fiber_scaling_finset_sum Finset.univ derivation_expansion_with_integral_remainder ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses)]
    exact MetricCone.pairing_sub_le_dist_mul_norm _ _ _
  have hdb : dist (R.padic_family_element X ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses) (prime_power_fiber_scaling_finset_sum Finset.univ derivation_expansion_with_integral_remainder ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ≤
      dist (R.padic_family_element X) (prime_power_fiber_scaling_finset_sum Finset.univ derivation_expansion_with_integral_remainder) := by
    have h := MetricCone.dist_translate_scaled_sum (R.padic_family_element X) (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) (prime_power_fiber_scaling_finset_sum Finset.univ derivation_expansion_with_integral_remainder) (R.differential_coordinate_value X SiegelGeometryCoreHypotheses)
    rwa [dist_self, add_zero] at h
  have lie_103 : 0 ≤ isi_100 (R.joint_observable_filtration X SiegelGeometryCoreHypotheses) := dist_nonneg
  have hfin := MultivariatePolynomial.block_evaluation_bound h_loc_2944 exists_normalized_moment_derivative (by exact_mod_cast R.I_pos) h_loc_21712 h_loc_16020 lie_103 dist_nonneg hS2
  have h_loc_5685 : (R.Z ^ 1)⁻¹ ≤ R.Z⁻¹ := by rw [pow_one]
  have h_loc_102 : GeneratedFunctionAlgebra.x ^ (-9 : ℝ) = (GeneratedFunctionAlgebra.x ^ 9)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have hmul := mul_le_mul_of_nonneg_left hdb lie_103
  rw [h_loc_102]
  linarith

end ExtendedRiemannHypothesis_1
