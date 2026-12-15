module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.GaloisFieldMeasureCondition_M09036
public import P.ExistsThresholdBound_M60244
public import P.ExistsLargeGeneratedParameter_M64965
public import P.AbsSubLeMulDist_M30507

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisCompositum.GaloisMatrix

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mul_le_of_sq_decay {I s x d D : ℝ} (hI : 0 ≤ I) (hx : 1 ≤ x) (has_matrix_derivative_at_ratio : 0 ≤ d) (hD0 : 0 ≤ D)
    (hd : d ^ 2 ≤ I * x ^ (-25 : ℝ)) (hD : D ≤ s * Real.sqrt I * x ^ 2) :
    d * D ≤ I * s * x ^ (-8 : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hsq : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI
  have hlo_156 : (x ^ (-10 : ℝ)) ^ 2 = x ^ (-20 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h_loc_10886 : x ^ (-25 : ℝ) ≤ x ^ (-20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have he : 0 ≤ Real.sqrt I * x ^ (-10 : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hx0.le _)
  have h_le_4336 : d ≤ Real.sqrt I * x ^ (-10 : ℝ) := by
    have h2 : d ^ 2 ≤ (Real.sqrt I * x ^ (-10 : ℝ)) ^ 2 := by
      rw [mul_pow, hsq, hlo_156]; exact hd.trans (mul_le_mul_of_nonneg_left h_loc_10886 hI)
    nlinarith
  have h_loc_9582 : x ^ (-10 : ℝ) * x ^ 2 = x ^ (-8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num
  calc d * D ≤ (Real.sqrt I * x ^ (-10 : ℝ)) * (s * Real.sqrt I * x ^ 2) := mul_le_mul h_le_4336 hD hD0 he
    _ = Real.sqrt I ^ 2 * s * (x ^ (-10 : ℝ) * x ^ 2) := by ring
    _ = I * s * x ^ (-8 : ℝ) := by rw [hsq, h_loc_9582]

theorem exists_arithmetic_threshold (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ v : R.supp → Fin GeneratedFunctionAlgebra.I → BlowupSequenceOpenCover.PrimeSumParameters_1 L, (∀ p b, (R.L' p).witt_root_prime_sum_condition GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1) (v p b)) →
    ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses →
      ∀ p ∈ R.lie_102,
        (R.equivariant_residue_model p.1).b (R.padic_family_element X ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)) ≤
          (R.equivariant_residue_model p.1).b
              ((haveI := GeneratedFunctionAlgebra.modulus_ne_zero
                prime_power_fiber_scaling_finset_sum Finset.univ fun k => R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k)) ⊞₂
                R.differential_coordinate_value X SiegelGeometryCoreHypotheses)
              ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)) +
            GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hc₁⟩ := ExtendedRiemannHypothesis_1.GaloisGrowth.exists_threshold_bound (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, hc₂⟩ := ExtendedRiemannHypothesis_1.ArchimedeanEstimates.eventually_arithmetic_estimate (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun h_arg_5990 h_arg_5637 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₁ h_arg_5990 (le_of_max_le_left h_arg_5637) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₂, hx₂⟩ := hc₂ h_arg_5990 (le_of_max_le_right h_arg_5637) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max 1 (max x₁ x₂), fun GeneratedFunctionAlgebra R hx v wed_100 X SiegelGeometryCoreHypotheses h_le_664 p hp => ?_⟩
  have hx1 : 1 ≤ GeneratedFunctionAlgebra.x := (le_max_left _ _).trans hx
  have hd := hx₁ GeneratedFunctionAlgebra R ((le_max_left _ _).trans ((le_max_right _ _).trans hx)) p X SiegelGeometryCoreHypotheses h_le_664
  have hN := hx₂ GeneratedFunctionAlgebra R ((le_max_right _ _).trans ((le_max_right _ _).trans hx)) p hp (v p) (fun b => wed_100 p b)
    X SiegelGeometryCoreHypotheses h_le_664
  have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal (GeneratedFunctionAlgebra.w.W.M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact GeneratedFunctionAlgebra.w.W.mass
  have hvol := ((R.equivariant_residue_model p.1).exists_alg_closed_valuation_extension.filtration_projection_properties (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses) (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)).2.1
  have hdn : dist ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)) ProjectiveKobayashiChain.o ≤ isi_100 (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses) := by
    have h0 := (R.equivariant_residue_model p.1).exists_alg_closed_valuation_extension.dist_basepoint_eq_filtration_value (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)
    have h2 := Mri_100.centered_norm_sq h_loc_18941 (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)
    have h3 := matrix_norm_nonneg (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses).exists_maximal_ideal_of_valuation
    have h4 := matrix_norm_nonneg (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)
    have h5 : isi_100 (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses).exists_maximal_ideal_of_valuation ≤ isi_100 (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses) := by
      nlinarith [sq_nonneg (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses).mul_volume_ball_le_lintegral_of_circle_average]
    exact h0.le.trans h5
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  have hl := ExtendedRiemannHypothesis_1.GaloisCorrespondence_2.abs_sub_le_mul_dist (R.equivariant_residue_model p.1) (R.padic_family_element X ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses)
    ((prime_power_fiber_scaling_finset_sum Finset.univ fun k => R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k)) ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses)
    hvol
  have height_bound_scaled_monomial : dist (R.padic_family_element X ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses)
      ((prime_power_fiber_scaling_finset_sum Finset.univ fun k => R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k)) ⊞₂
        R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ≤
      dist (R.padic_family_element X) (prime_power_fiber_scaling_finset_sum Finset.univ fun k => R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k)) := by
    simpa using dist_translate_scaled_sum (R.padic_family_element X) (R.differential_coordinate_value X SiegelGeometryCoreHypotheses)
      (prime_power_fiber_scaling_finset_sum Finset.univ fun k => R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k)) (R.differential_coordinate_value X SiegelGeometryCoreHypotheses)
  have hI : (0 : ℝ) ≤ GeneratedFunctionAlgebra.I := Nat.cast_nonneg _
  have key := mul_le_of_sq_decay hI hx1 dist_nonneg dist_nonneg hd (hdn.trans hN)
  have hm := mul_le_mul_of_nonneg_right height_bound_scaled_monomial (dist_nonneg (x := (R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses))
    (y := ProjectiveKobayashiChain.o))
  rw [abs_le] at hl
  linarith [hl.2, hm, key]

end ExtendedRiemannHypothesis_1.GaloisCompositum.GaloisMatrix

end
