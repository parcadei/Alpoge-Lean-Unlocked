module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.ConfigurationMapNormalization_M39691
public import P.GaloisCountingBounds_M46463
public import P.ValuationComparisonOfLinearForms_M01431
public import P.ExistsAevalCompatibleSpecialization_M61255
public import P.EigenvalueMultipleEq_M37910
public import P.CoordinateModulusComparison_M62235
public import P.WeightBoundOfPointwiseLe_M11702
public import P.UniformizationOfCompatibility_M82972
public import P.AuxiliaryPlaceFamilyEstimate_M25458
public import P.ScalarOfPreservesAnnihilator_M29616

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisPrimeAnalysis

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem auxiliary_galois_estimate_1 (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ p ∈ R.selected_support, ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses → ∀ ν : Fin GeneratedFunctionAlgebra.N,
      haveI := GeneratedFunctionAlgebra.modulus_ne_zero
      ∑ τ, ∑ j ∈ Finset.range (R.L' p).preserves_product_and_polynomial, (R.L' p).arithmetic_measure_constant * (R.L' p).measure_scale_2 j *
          ((R.r' : ℝ) * ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S (.inl ν)) τ j : ℝ) - ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S (.inl ν)) τ j : ℝ) * (((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S (.inl ν)) τ j : ℝ) - 1) / 2) - GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / (4 * (Fintype.card R.FinitePadicDifferentialData : ℝ)) ≤
        (R.equivariant_residue_model p.1).b (R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S (.inl ν)))) GeneratedFunctionAlgebra.q (X (.inl ν)))
          ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, h_loc_3372⟩ := BlowupSequenceOpenCover.bounded_index_family_estimate hH 2
  obtain ⟨cG, h_loc_5163⟩ := BlowupSequenceOpenCover.coordinate_modulus_comparison hH 3 2
  obtain ⟨isa_101, hA⟩ := AuxiliaryParameterBounds.configuration_map_normalization (L := L) β₀ A a K₀ Q cH
  obtain ⟨coordinate_transform, hB⟩ := GaloisFamily_1.valuation_comparison_of_linear_forms (L := L) β₀ A a K₀ Q cH
  obtain ⟨tot_100, hC⟩ := GaloisFamily_1.exists_aeval_compatible_specialization hH 2 β₀ A a K₀ Q cH
  obtain ⟨cS, hS⟩ := GaloisWitnesses.scalar_of_preserves_annihilator (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max (max cF cG) (max isa_101 coordinate_transform)) (max tot_100 cS), fun h_arg_5990 hc eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  have hcF : cF ≤ h_arg_5990 := le_trans (by simp) hc
  have combine_polynomial_atlases : cG ≤ h_arg_5990 := le_trans (by simp) hc
  obtain ⟨x₁, g₁⟩ := hA h_arg_5990 (le_trans (by simp) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₂, g₂⟩ := hB h_arg_5990 (le_trans (by simp) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₃, g₃⟩ := hC h_arg_5990 (le_trans (by simp) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₄, g₄⟩ := hS h_arg_5990 (le_trans (by simp) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max (max x₁ x₂) (max x₃ x₄), fun GeneratedFunctionAlgebra R hx p hp X SiegelGeometryCoreHypotheses h_le_664 ν => ?_⟩
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  obtain ⟨h_loc_8418, -, -, -, -, -, h_arg_13861, h_arg_8020, -, -, -, -⟩ := g₁ GeneratedFunctionAlgebra R (le_trans (by simp) hx)
  obtain ⟨h_le_5518, -, -, -, -, -, -, -⟩ := g₂ GeneratedFunctionAlgebra R (le_trans (by simp) hx) p
  obtain ⟨h_loc_9256, -⟩ := g₃ GeneratedFunctionAlgebra R (le_trans (by simp) hx) p
  obtain ⟨hnr, h_linIndep_34, h_loc_6305, h_loc_5708, h_le_4492, h_loc_24212, hra, hlo_101⟩ := g₄ GeneratedFunctionAlgebra R (le_trans (by simp) hx)
  have h_loc_5202 : (R.L' p).P = Q := (Finset.mem_filter.1 hp).2
  have h_loc_23208 : (R.L' p).AffineRelationSystem cF := BlowupSequenceOpenCover.AffineRelationSystem.mono hcF (R.local_affine_relations p.1 p.2)
  have h_loc_13728 : (R.L' p).AffineRelationSystem cG := BlowupSequenceOpenCover.AffineRelationSystem.mono combine_polynomial_atlases (R.local_affine_relations p.1 p.2)
  have hβ : (R.L' p).g.β = R.β := R.place_beta_eq p.1 p.2
  have map_zeta_ratio : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.number_field_measure_eq
  have h_le_7658 : ∀ τ j, (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S (.inl ν)) τ j ≤ GeneratedFunctionAlgebra.sc.n := fun τ j =>
    BlowupSequenceOpenCover.normalized_action_compare (h_loc_8418 p (R.differential_coordinate_index (.inl ν))) ⟨.inl ν, rfl⟩ τ j
  have h_loc_18428 : ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, x.2 < (R.L' p).preserves_product_and_polynomial → y.2 < (R.L' p).preserves_product_and_polynomial →
      (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S (.inl ν)) x.1 x.2 ≠ 0 → (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S (.inl ν)) y.1 y.2 ≠ 0 →
      (R.L' p).galois_index_step x = (R.L' p).galois_index_step y → x = y := fun x y _ _ hx hy ht =>
    BlowupSequenceOpenCover.galois_index_step_inj_on_support (h_loc_8418 p (R.differential_coordinate_index (.inl ν))) ⟨.inl ν, rfl⟩ hx hy ht
  have hei_109 : ∀ τ j, j < (R.L' p).preserves_product_and_polynomial → (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S (.inl ν)) τ j ≠ 0 →
      (R.r' : ℝ) * (R.L' p).measure_scale_2 j ≤ GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul := fun τ j _ hf =>
    (mul_le_mul_of_nonneg_left
      (GaloisFamilySize.auxiliary_place_family_estimate R p (h_loc_8418 p (R.differential_coordinate_index (.inl ν))) ⟨.inl ν, rfl⟩ τ j hf)
      (Nat.cast_nonneg _)).trans hra
  have h_le_1639 : GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul ≤ (R.L' p).g.β * (R.L' p).Z := by rw [hβ]; exact h_loc_24212
  have hnn : GeneratedFunctionAlgebra.sc.n ≤ (R.L' p).sc.n := by
    show GeneratedFunctionAlgebra.sc.n ≤ R.sc'.n
    rw [R.n'_eq]; exact_mod_cast h_loc_6305.trans (Nat.le_ceil _)
  have h_loc_14618 : (R.L' p).EncodingSizeBounds GeneratedFunctionAlgebra.sc.n ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S (.inl ν)))) GeneratedFunctionAlgebra.q :=
    ⟨GeneratedFunctionAlgebra.sc.one_le_parameter, hnn, h_loc_6305, BlowupSequenceOpenCover.NumberFieldMeasure_10.weight_bound_of_pointwise_le (R.L' p) h_le_7658, h_loc_5708⟩
  have h_loc_1951 : (GeneratedFunctionAlgebra.q : ℝ) * (R.L' p).Υ ≤ Real.exp ((R.L' p).Z ^ 2) := (h_arg_13861 p).2.2.2
  have hX : siegel_uniformization_1 (X (.inl ν)) := R.uniformization_of_compatibility h_le_664 _
  have hF := h_loc_3372 (R.L' p) h_loc_23208 GeneratedFunctionAlgebra.sc.n R.r' GeneratedFunctionAlgebra.q ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S (.inl ν))) GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul (X (.inl ν))
    GeneratedFunctionAlgebra.sc.one_le_parameter hnr h_linIndep_34 h_le_7658 h_loc_18428 hei_109 h_le_1639 h_loc_14618 (h_arg_8020 p hp) h_loc_1951 hX
  have htA : GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul ≤ ((R.L' p).A : ℝ) := h_le_1639.trans (Real.le_coe_toNNReal _)
  have hdvd : (R.L' p).P ^ R.r' ∣ R.q' := by rw [h_loc_5202]; exact dvd_mul_right _ _
  have h_loc_19593 : (R.r' : ℝ) ≤ (R.L' p).Z ^ 3 := h_linIndep_34.trans (le_self_pow₀ map_zeta_ratio (by norm_num))
  have hG := (h_loc_5163 (R.L' p) h_loc_13728 R.differential_coordinate_index GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible GeneratedFunctionAlgebra.q R.q' X SiegelGeometryCoreHypotheses (h_le_5518 X SiegelGeometryCoreHypotheses h_le_664) R.r' GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul h_le_4492 htA hdvd h_loc_19593
    ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S (.inl ν)))) (.inl ν) (h_loc_9256 (.inl ν))).1
  have h_loc_20310 : (R.L' p).coordinate_family_value R.differential_coordinate_index ((R.L' p).P ^ R.r') X SiegelGeometryCoreHypotheses = R.joint_observable_filtration X SiegelGeometryCoreHypotheses := by rw [h_loc_5202]; rfl
  have key : (R.equivariant_residue_model p.1).b (R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S (.inl ν)))) GeneratedFunctionAlgebra.q (X (.inl ν)))
        ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) =
      (R.L' p).S.b ((R.L' p).ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S (.inl ν)))) GeneratedFunctionAlgebra.q (X (.inl ν)))
        ((R.L' p).S.exists_fixed_tripotent_of_idempotent (GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul.toNNReal • (R.L' p).coordinate_family_value R.differential_coordinate_index ((R.L' p).P ^ R.r') X SiegelGeometryCoreHypotheses)) := by
    rw [h_loc_20310]; rfl
  have h_loc_12056 : (R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹ + (R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹ ≤
      GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / (4 * (Fintype.card R.FinitePadicDifferentialData : ℝ)) := by
    rw [hβ]; show R.β * (R.Z ^ 2)⁻¹ + R.β * (R.Z ^ 2)⁻¹ ≤ _; linarith
  rw [key]
  linarith

end ExtendedRiemannHypothesis_1.GaloisPrimeAnalysis

end
