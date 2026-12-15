module
public import P.EqZeroOfGridVanishing_M91130
public import P.DivisibilityScaleBound_M95805
public import P.ExistsModularScaleThreshold_M70062
public import P.CombineResidueCoordinatesBijective_M39592
public import P.ExistsScaleParameter_M83513
public import P.UltrascaleBoundsAnti_M01033
public import P.SiegelUniformizationFstOfProd_M67785
public import P.SeparatedScaleBounds_M23067

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities

theorem modular_scale_induction (hH : com_125.galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∀ BoundedProjectionData cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale)
    (h η ε Θ : ℝ) (m κ kl linear_approximation_filter N R : ℕ) [NeZero N], ∀ hS : ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R,
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), weight_encoding_condition BoundedProjectionData 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (NormalizedWeightCoordinates κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc Q ((root_enumeration_certificate_at_scale η m α.2).concatenate_intervals h η),
          Le (translate_weight_coordinates 𝓔 N Q) (Inv_100.smul (m : ℝ≥0) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)) (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R)
            (δ * Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData * sc.T ^ cs ≤ N →
          ((BoundedProjectionData : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc N₁ (finite_ball_weight_3 hS.eq_zero_of_grid_vanishing kl kl linear_approximation_filter α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
          Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := N₁)) (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R) (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α => (ζ α).toInv_100)) e₁) →
      dist_le_of_observable_family_close (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R) S Λ e → cartier_image_condition (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R) R' D o →
      prime_power_residue_family_condition.siegel_scale_bounds sc (fun α : NormalizedWeightCoordinates κ m => (scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η) (normalized_invariant_siegel_family (w := w) 𝓔 N (nonnegative_scale_2 h) R) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (C * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 9) ∧
        (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData * sc.T ^ cs ≤ N →
          ((BoundedProjectionData : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc N₁ (finite_ball_weight_3 hS.eq_zero_of_grid_vanishing kl kl linear_approximation_filter α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
            Le combine_residue_families_1 (normalized_invariant_siegel_family (w := w) 𝓔 N (nonnegative_scale_2 h) R) (Inv_100.wei_100 fun α => (ζ α).toInv_100) (e₁ + prime_power_residue_family_condition.neg_mul_error_bound sc 9)) ∧
        dist_le_of_observable_family_close (normalized_invariant_siegel_family (w := w) 𝓔 N (nonnegative_scale_2 h) R) S (Λ + 2) (e + prime_power_residue_family_condition.neg_mul_error_bound sc 9) ∧
        cartier_image_condition (normalized_invariant_siegel_family (w := w) 𝓔 N (nonnegative_scale_2 h) R) (R' + Θ ^ C) ((5 * m : ℝ)⁻¹ * D + sc.T ^ c) (o + sc.T ^ (-(49 / 50 : ℝ))) := by
  obtain ⟨a₀, hA⟩ := FiniteResidueFamily.exists_modular_scale_threshold_3 hH
  obtain ⟨u₀, hU⟩ := FiniteResidueFamily.exists_modular_scale_threshold_1 hH
  obtain ⟨r₀, h_loc_3178⟩ := FiniteResidueFamily.exists_uniform_modular_scale_threshold hH
  refine ⟨max a₀ (max u₀ r₀), fun ce hce BoundedProjectionData cs => ?_⟩
  obtain ⟨C₁, c₁, h₁⟩ := hA ce (le_of_max_le_left hce) BoundedProjectionData cs
  obtain ⟨C₂, c₂, h₂⟩ := hU ce (le_of_max_le_left (le_of_max_le_right hce)) BoundedProjectionData cs
  obtain ⟨C₃, c₃, h₃⟩ := h_loc_3178 ce (le_of_max_le_right (le_of_max_le_right hce)) BoundedProjectionData cs
  refine ⟨max C₁ (max C₂ C₃), max c₁ (max c₂ c₃), ?_⟩
  intro B x w sc h η ε Θ m κ kl linear_approximation_filter N R _ hS 𝓔 hE U δ e₁ S Λ e R' D o H1 H2 binary_cubic_covariant valuation_absolute_value_bound_2 polynomial_descent_property binary_polynomial_absolute_value_condition RingOfIntegers_1 polynomial_derivative_bound DedekindArithmetic_2 MonomialCoordinates ProjectiveHeightPolynomials NumberFieldValuations
    IntegralValuations_4 PolynomialCoefficients_7 NumberFieldSubextension_2 h_arg_7041 h_arg_3278 h_arg_3150 h_arg_13633
  have hx : 0 ≤ x := by
    have h2 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by omega) (hS.log_bound.trans hS.exists_normal_closure_valuations.scale_error_le_fourth_pow)
    have h3 : ((1 : ℕ) : ℝ) < x := Nat.lt_ceil.1 h2
    norm_num at h3
    linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hS.exists_small_power_specialization.1
  have h_le_3732 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ pol_110) hS.exists_normal_closure_valuations.scale_pow_le_2
  have h_loc_16353 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.hundred_le_theta
  have hpre : (0 : ℝ) ≤ (N : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData := by positivity
  have h_loc_16445 : ∀ c' : ℕ, c' ≤ max c₁ (max c₂ c₃) →
      (N : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData * (h * sc.T) ^ c' ≤ Real.exp (3 * sc.n * Real.log sc.Y) :=
    fun c' hc' => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_loc_16353 hc') hpre) H1
  have h_loc_3312 : ∀ c' : ℕ, ∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) →
      (N : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData * (h * sc.T) ^ c' ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q →
      Real.log Q ≤ U →
      ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc Q ((root_enumeration_certificate_at_scale η m α.2).concatenate_intervals h η),
        Le (translate_weight_coordinates 𝓔 N Q) (Inv_100.smul (m : ℝ≥0) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)) (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R)
          (δ * Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m))) := by
    intro c' Q _ hk _ hlo height_linear_forms_le J
    have hQ : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
    refine h_arg_7041 Q hk (le_trans H1 ?_) hlo height_linear_forms_le J
    rw [← Real.exp_log hQ]
    exact Real.exp_le_exp.2 hlo
  have hS₁ := hS.mono hx (C' := C₁) (c' := c₁) (le_max_left _ _) (le_max_left _ _)
  have hS₂ := hS.mono hx (C' := C₂) (c' := c₂) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans (le_max_right _ _))
  have h_loc_18089 := hS.mono hx (C' := C₃) (c' := c₃) ((le_max_right _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  have A := h₁ B x w sc h η ε Θ m κ kl linear_approximation_filter N R hS₁ 𝓔 hE U δ e₁ S Λ e R' D o
    (h_loc_16445 c₁ (le_max_left _ _)) H2 binary_cubic_covariant valuation_absolute_value_bound_2 polynomial_descent_property binary_polynomial_absolute_value_condition RingOfIntegers_1 polynomial_derivative_bound DedekindArithmetic_2 MonomialCoordinates ProjectiveHeightPolynomials NumberFieldValuations IntegralValuations_4 PolynomialCoefficients_7 NumberFieldSubextension_2 (h_loc_3312 c₁) h_arg_3278 h_arg_3150 h_arg_13633
  have bounded_lattice_pairs_of_mem := h₂ B x w sc h η ε Θ m κ kl linear_approximation_filter N R hS₂ 𝓔 hE U δ e₁ S Λ e R' D o
    (h_loc_16445 c₂ ((le_max_left _ _).trans (le_max_right _ _))) H2 binary_cubic_covariant valuation_absolute_value_bound_2 polynomial_descent_property binary_polynomial_absolute_value_condition RingOfIntegers_1 polynomial_derivative_bound DedekindArithmetic_2 MonomialCoordinates ProjectiveHeightPolynomials NumberFieldValuations IntegralValuations_4 PolynomialCoefficients_7 NumberFieldSubextension_2
    (h_loc_3312 c₂) h_arg_3278 h_arg_3150 h_arg_13633
  have conjugate_orbit_condition := h₃ B x w sc h η ε Θ m κ kl linear_approximation_filter N R h_loc_18089 𝓔 hE U δ e₁ S Λ e R' D o
    (h_loc_16445 c₃ ((le_max_right _ _).trans (le_max_right _ _))) H2 binary_cubic_covariant valuation_absolute_value_bound_2 polynomial_descent_property binary_polynomial_absolute_value_condition RingOfIntegers_1 polynomial_derivative_bound DedekindArithmetic_2 MonomialCoordinates ProjectiveHeightPolynomials NumberFieldValuations IntegralValuations_4 PolynomialCoefficients_7 NumberFieldSubextension_2
    (h_loc_3312 c₃) h_arg_3278 h_arg_3150 h_arg_13633
  refine ⟨?_, bounded_lattice_pairs_of_mem, conjugate_orbit_condition.1, ?_⟩
  · intro Q _ hQ exh_100 J
    refine family_le_mono (A Q hQ exh_100 J) ?_
    have hC : ((C₁ : ℕ) : ℝ) ≤ ((max C₁ (max C₂ C₃) : ℕ) : ℝ) := Nat.cast_le.2 (le_max_left _ _)
    have := mul_le_mul_of_nonneg_right hC NumberFieldValuations
    gcongr
  · refine cartier_image_condition_mono conjugate_orbit_condition.2 ?_ ?_ le_rfl
    · gcongr
      exact (le_max_right _ _).trans (le_max_right _ _)
    · gcongr
      exact (le_max_right _ _).trans (le_max_right _ _)

end ExtendedRiemannHypothesis_1.Base
