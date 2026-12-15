module

public import P.ValCombineDigits_M82504
public import P.ExistsInjectiveResidueLift_M30793
public import P.ExistsGeometricBoundOfGenerators_M19704
public import P.LargeParameterRatioBound_M40472
public import P.EventualGaloisFieldEstimate_M93934
public import P.SiegelUniformizationFstOfProd_M63204
public import P.SiegelUniformizationFstOfProd_M67785
public import P.EquivariantBijectionTransfer_M27969
public import P.AnalyticMatrixBoundsMono_M00916
public import P.ScaleEstimateOfCardAndLogBounds_M88786
public import P.NonnegOfInvariantApproximation_M63565

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem exists_common_modulus_approximation_3 (hH : galois_field_measure_condition) (hR : galois_number_field_condition_4) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset),
    RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (sc' : RationalUltrascale) (g' : FiniteSetWithZeroAndFinset), 4 * valuation_range * sc.T ^ 20 ≤ (2 : ℝ) ^ sc'.n → RationalMatrixAlgebraConditions c sc' g' → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → g'.β = 10 * ϖ →
      2 * (1 - 3 / sc.T) ≤ Real.exp (g'.K * g'.η) → Real.exp (g'.K * g'.η) ≤ 2 * (1 - 1 / sc.T) →
    ∀ k : Fin (m + 1) → ℕ, denominator_growth_condition ((g'.β * sc'.T) ^ c) (fun i => 2 ^ k i) →
      (∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ i, valuation_range * (g'.β * sc'.T) ^ c ≤ (2 : ℝ) ^ k i) → (∀ i, sc'.n ≤ k i) →
      (∀ i, sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (c * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i) →
      ((fun μ => ∑ j ∈ Finset.range g'.K, (g'.tendsto_centered_value_log j).indicator 1 μ) =
        (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0)) →
    ∀ J : ∀ i, w.InvariantPairApproximation sc' (2 ^ k i) (com_125.Cone.pri_103 sc'.n ((Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0))),
    ∀ δ₀ : ℝ, Le (scale_valuation_representation (𝓔 := 𝓔) (N := N) (Q := fun i => 2 ^ k i) 1)
        (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α : NormalizedWeightCoordinates κ m => (J α.2).toEquivariantApproximation.toInv_100))
        (SurjectiveParabolicLieEndomorphism (w := w) 𝓔 N ϖ R) δ₀ →
      Le (fun (A : NormalizedWeightCoordinates κ m → ZMod (2 ^ sc'.n)) (x : EquivariantDomainMap 𝓔 N) =>
          fun α => A α + ((domain_weight_vector 𝓔 N x α : ℤ) : ZMod (2 ^ sc'.n)))
        (Inv_100.differential_height_data_of_coordinates_2 (5 * m : ℝ≥0)) (SurjectiveParabolicLieEndomorphism (w := w) 𝓔 N ϖ R) (δ₀ + Θ ^ C * sc.T ^ (-(1 / 81 : ℝ))) := by
  obtain ⟨OrthogonalParitySystem, matrix_reduction_of_auxiliary_bounds, hTop⟩ := eventual_galois_field_estimate hH hR
  refine ⟨OrthogonalParitySystem + 10, matrix_reduction_of_auxiliary_bounds + 3000, ?_⟩
  intro w sc g hE ε Θ r κ m N h_loc_25007 ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_loc_7091 h_loc_15062 R hR1 h_le_389 sc' g' hn' hle_121 hω hT' hG hβ
    he1 intertwine_transformed_operator k h_loc_19363 h_arg_4599 h_loc_23798 analytic_bound_of_normalizer_reduction h_loc_23163 h_loc_18428 J δ₀ hle
  obtain ⟨⟨-, -⟩, -, -, h_loc_22088, -⟩ := hle_121.log_terms_le_fractional_powers
  obtain ⟨h_loc_434, -, -⟩ := hle_121.exists_small_power_specialization
  have h_loc_22210 : (100 : ℝ) ≤ sc'.T := sc'.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc'.T := le_trans (by norm_num) h_loc_22210
  have h_le_1699 : 1 ≤ g'.β := le_trans (one_le_pow₀ pol_110) h_loc_22088
  have h_loc_8098 : 1 ≤ g'.β * sc'.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_loc_2028 : FiniteMeasureScaleBounds matrix_reduction_of_auxiliary_bounds sc' g' := FiniteMeasureScaleBounds.mono (by omega) hle_121.log_terms_le_fractional_powers
  have hrp : sc'.T ^ (1 / 1000 : ℝ) ≤ sc'.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have adj_101 : (0 : ℝ) ≤ sc'.T := le_trans (by norm_num) pol_110
  have h_le_8587 : 0 ≤ sc'.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg adj_101 _
  have h_le_7928 : ∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun i => by
    rw [hT']; exact h_arg_4599 i
  have htop : ∀ i, ∀ B : characteristic_locus → ZMod (2 ^ k i), siegel_uniformization_1 B →
      dist (filtration_level_condition_bounded_filtration_map (fun o => ((B o).val : ZMod (2 ^ sc'.n)))
          ((J i).Y B ⊞₂ (sc'.T ^ 2).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (B o).val / 2 ^ sc'.n))
        (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => ((B o).val : ZMod (2 ^ sc'.n))) ^ 2 ≤ OrthogonalParitySystem * sc'.n / sc'.T := by
    intro i B hB
    have hY : sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (matrix_reduction_of_auxiliary_bounds * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i := by
      have hmono : (g'.β * sc'.T) ^ (matrix_reduction_of_auxiliary_bounds * (sc'.n + 1)) ≤ (g'.β * sc'.T) ^ ((matrix_reduction_of_auxiliary_bounds + 3000) * (sc'.n + 1)) :=
        pow_le_pow_right₀ h_loc_8098 (Nat.mul_le_mul_right (sc'.n + 1) (by omega : matrix_reduction_of_auxiliary_bounds ≤ matrix_reduction_of_auxiliary_bounds + 3000))
      rcases le_total (sc'.Y ^ sc'.n) 0 with hy | hy
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hy (by positivity)) (by positivity)
      · exact le_trans (mul_le_mul_of_nonneg_left hmono hy) (h_loc_23163 i)
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : (2 : ℝ) ^ k i ≤ Real.exp sc'.T := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ k i)]
      exact Real.exp_le_exp.2 (by linarith only [h_le_7928 i, hrp, h_le_8587])
    have h1 := hTop w sc' g' h_loc_2028 (by rw [hT']; exact he1) (by rw [hT']; exact intertwine_transformed_operator) (k i) (analytic_bound_of_normalizer_reduction i) hY parabolic_lie_automorphism_exp_of_nilpotent_ad
    rw [h_loc_18428] at h1
    exact h1 (J i) B hB
  clear hTop
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_theta]
  have h_loc_10017 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.index_le_radius) hS.r_le
  have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) = κ * (m + 1) := by
    simp [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
  have hν : (sc'.n : ℝ) * Real.log 2 ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := by
    have h0 : (sc'.n : ℝ) ≤ k 0 := by exact_mod_cast analytic_bound_of_normalizer_reduction 0
    calc (sc'.n : ℝ) * Real.log 2 ≤ k 0 * Real.log 2 :=
          mul_le_mul_of_nonneg_right h0 (Real.log_nonneg (by norm_num))
      _ = Real.log ((2 : ℝ) ^ k 0) := (Real.log_pow _ _).symm
      _ ≤ _ := h_le_7928 0
  have h_loc_2990 : ∀ α : NormalizedWeightCoordinates κ m, Real.log ((2 ^ k α.2 : ℕ) : ℝ) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun α => by
    push_cast; exact h_le_7928 α.2
  have h_le_646 : ∀ α : NormalizedWeightCoordinates κ m, 0 ≤ Real.log ((2 ^ k α.2 : ℕ) : ℝ) := fun α =>
    Real.log_nonneg (by push_cast; exact one_le_pow₀ (by norm_num))
  obtain ⟨hσ, h_le_4907, hτ1, hnum⟩ := LogarithmicResidueSums.large_parameter_ratio_bound (T := sc'.T) (Θ := Θ) (θ := ((5 * m : ℝ≥0) : ℝ))
    (I := (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ)) (R := max valuation_range 0) (P := (2 : ℝ) ^ sc'.n)
    (S := ∑ α : NormalizedWeightCoordinates κ m, Real.log ((2 ^ k α.2 : ℕ) : ℝ)) (ν := (sc'.n : ℝ)) (C := (OrthogonalParitySystem : ℝ))
    h_loc_434 hS.hundred_le_theta
    (by rw [hT']; exact le_trans (pow_le_pow_right₀ h_le_5806 (by omega)) hS.theta_pow_le_scale)
    (by positivity) (by push_cast; linarith only [h_loc_10017])
    (by positivity)
    (by
      rw [hcard]
      have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
        mul_le_mul hS.kappa_le_theta (by linarith only [h_loc_10017]) (by positivity) (by linarith only [h_le_5806])
      nlinarith only [h1, h_le_5806])
    (le_max_right _ _)
    (by rcases le_total valuation_range 0 with h | h
        · rw [max_eq_right h]; simp
        · rw [max_eq_left h, hT']; exact hn')
    (by positivity)
    (Finset.sum_nonneg fun α _ => h_le_646 α)
    (by
      calc ∑ α : NormalizedWeightCoordinates κ m, Real.log ((2 ^ k α.2 : ℕ) : ℝ) ≤ ∑ _α : NormalizedWeightCoordinates κ m, sc'.T ^ (1 / 1000 : ℝ) :=
            Finset.sum_le_sum fun α _ => by linarith only [h_loc_2990 α, h_le_8587]
        _ = _ := by simp)
    (by positivity) hν (by positivity)
    (by have := hS.size_const_le_iterate; push_cast at this; linarith only [this])
  have h1 := FiniteIndexData.family_le_reindex hle (LogarithmicResidueSums.subspace_top_equiv (κ := κ) analytic_bound_of_normalizer_reduction)
  have hM := FiniteIndexData.analytic_matrix_bounds_map_1 (FiniteIndexData.uniform_fibers_of_equiv (LogarithmicResidueSums.subspace_top_equiv (κ := κ) analytic_bound_of_normalizer_reduction))
    (FiniteIndexData.analytic_matrix_bounds_smul_1 (5 * m : ℝ≥0) (prime_power_residue_family_condition.scale_estimate_of_card_and_log_bounds (sc := sc') hle_121.exists_small_power_specialization (by rwa [hT'] at hσ ⊢)
      (Q := fun α : NormalizedWeightCoordinates κ m => 2 ^ k α.2) (fun α => by linarith only [h_loc_2990 α, h_le_8587]) (fun α => J α.2) le_rfl))
  have h2 := FiniteIndexData.filtered_pair_density_bound h1 (LogarithmicResidueSums.residue_parameterization_bijective 𝓔 N) h_le_4907 hτ1
    (by
      first
      | exact LogarithmicResidueSums.card_filtered_polynomial_pairs (κ := κ) (N := N) analytic_bound_of_normalizer_reduction (𝓔 := 𝓔) h_loc_7091
      | (convert LogarithmicResidueSums.card_filtered_polynomial_pairs (κ := κ) (N := N) analytic_bound_of_normalizer_reduction (𝓔 := 𝓔) h_loc_7091 using 4 <;> rfl)
      | (convert LogarithmicResidueSums.card_filtered_polynomial_pairs (κ := κ) (N := N) analytic_bound_of_normalizer_reduction (𝓔 := 𝓔) h_loc_7091 using 2 <;> simp)) hM
  have h3 := FiniteIndexData.lintegral_le_of_exceptional_set h2 (FiniteIndexData.FiniteModelMeasure.invariant_family_comparison_zero (w := w) (LogarithmicResidueSums.residue_parameterization_bijective 𝓔 N)
    ((5 * m : ℝ≥0) * (sc'.T ^ 2).toNNReal) Prod.snd (fun _ _ => rfl))
  have h4 := FiniteIndexData.invariant_product_action (h_loc_16278 := fun (A : NormalizedWeightCoordinates κ m → ZMod (2 ^ sc'.n)) (x : EquivariantDomainMap 𝓔 N) =>
      fun α => A α + ((domain_weight_vector 𝓔 N x α : ℤ) : ZMod (2 ^ sc'.n)))
    (fun x => (Equiv.addRight fun α => ((domain_weight_vector 𝓔 N x α : ℤ) : ZMod (2 ^ sc'.n))).bijective)
    (fun _ _ => rfl) h3
  have h5 := FiniteIndexData.action_bound_of_square_error h4 (LogarithmicResidueSums.dyadic_uniformization_family analytic_bound_of_normalizer_reduction J (5 * m : ℝ≥0) htop)
  have hz : FiniteIndexData.SquareCornerBounds (FiniteIndexData.add (SurjectiveParabolicLieEndomorphism (w := w) 𝓔 N ϖ R) FiniteIndexData.exists_bounded_local_ideal_expansion) (SurjectiveParabolicLieEndomorphism (w := w) 𝓔 N ϖ R) 0 := by
    intro X hX
    simp [FiniteIndexData.add, Inv_100.combine_siegel_families, FiniteIndexData.exists_bounded_local_ideal_expansion]
  have abv_100 := FiniteIndexData.le_of_square_corner_bounds h5 hz
  refine FiniteIndexData.family_le_mono abv_100 ?_
  have ten_101 : Θ ^ 10 ≤ Θ ^ (OrthogonalParitySystem + 10) := pow_le_pow_right₀ h_le_5806 (by omega)
  have h_loc_10516 : 0 ≤ sc.T ^ (-(1 / 81 : ℝ)) := Real.rpow_nonneg (by rw [← hT']; exact adj_101) _
  rw [hT'] at hnum
  simp only [prime_power_residue_family_condition.neg_mul_error_bound]
  rw [hT']
  linarith only [hnum, mul_le_mul_of_nonneg_right ten_101 h_loc_10516]

end ExtendedRiemannHypothesis_1.Filter
