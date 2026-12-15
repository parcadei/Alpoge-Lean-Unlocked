module
public import P.CombineResidueCoordinatesSpec_M58629
public import P.ResidueCellEstimate_M85243
public import P.RationalUltrascale_M24752
public import P.LocalExponentSumSubCorrection_M52190
public import P.PrimeUltrascaleBounds_M93821
public import P.ExistsMeasureScaleThreshold_M71258
public import P.ExistsResidueScaleThreshold_M44085
public import P.ExistsEndpointEstimateExponent_M24790
public import P.InvariantBoxEstimate_M17302
public import P.ExistsParameterizedFamilyBound_M94291
public import P.JointUniformizationCoordinates_M05737
public import P.NonnegOfInvariantApproximation_M63565

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem large_scale_uniform_estimate (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      (∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) →
        dist ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (B' o) (Z o)) ⊞₂
            witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
          ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ (sc.T ^ c₁)⁻¹) ∧
      (∀ Z : characteristic_locus → Box N, siegel_uniformization_1 Z →
        |isi_100 ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z) ^ 2 - stage_measure_bound sc.n st| ≤ (sc.T ^ c₁)⁻¹) ∧
      (∀ Z : characteristic_locus → Box N, siegel_uniformization_1 Z → ∀ B : FilteredNilpotentGenerators, B.Is Z → isi_100 (B.top w.A.toNormalizedMeasureAction) ^ 2 ≤ sc.T ^ 2 →
        -(∑ α, weight_family_integral sc.n (st α)) - (sc.T ^ c₁)⁻¹ ≤
          matrix_family_bilinear_form ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z) (B.exi_106 w.A.toNormalizedMeasureAction)) ∧
      (∀ Z : characteristic_locus → Box N, siegel_uniformization_1 Z →
        w.WeightedFiberEstimate ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z) (sc.G ^ 5) (sc.G ^ 5) (sc.T ^ c₁)⁻¹) ∧
      (∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], PrimeUltrascaleBounds c sc g e st m l L q₀ N Q' H →
        ∀ J' : ∀ α, w.InvariantPairApproximation sc (Q' α) (st α),
          FiniteIndexData.SquareCornerBounds (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N)
            (box_siegel_family_1 e (fun α => (J' α).toEquivariantApproximation.toInv_100) u N) (sc.T ^ c₁)⁻¹) := by
  obtain ⟨c1, h1⟩ := ResidueMeasures_1.exists_measure_scale_threshold_1 hS c₁
  obtain ⟨c2, h2⟩ := ResidueMeasures_1.exists_residue_scale_threshold_1 hS c₁
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, h3⟩ := ResidueMeasures_1.exists_endpoint_estimate_exponent hS c₁
  obtain ⟨integer_ring_criterion_of_saturation, h4⟩ := ResidueMeasures_1.galois_box_reduction hS c₁
  obtain ⟨curve_point_bound_of_auxiliary_bounds, h5⟩ := ResidueMeasures_1.exists_parameterized_family_bound hS c₁
  refine ⟨max c1 (max c2 (max curve_point_vanishing_of_fiber_hypotheses (max integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds))), ?_⟩
  intro c hc w sc g hR hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu
  exact ⟨h1 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h2 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h3 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h4 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h5 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu⟩

theorem PrimeUltrascaleBounds.mono {c c' : ℕ} (hcc : c ≤ c') {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (hR : FiniteMeasureScaleBounds c' sc g)
    {Pl h_arg_11590 σ : Type} [Fintype σ] {e : endpoint_order_condition Pl h_arg_11590 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ}
    {H : ℝ} (h : PrimeUltrascaleBounds c' sc g e st m l L q₀ N Q H) : PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have h_le_1699 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ pol_110) hR.2.2.2.1
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have ten_101 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ pol_110 hcc
  have h_exists_94 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_loc_8098 hcc
  have hH : 0 ≤ H := le_trans zero_le_one h.one_le_height_3
  refine { h with
    eight_le_level := fun α => le_trans (mul_le_mul_of_nonneg_left ten_101 (by positivity)) (h.eight_le_level α)
    hundred_le_Q := fun α => le_trans (mul_le_mul_of_nonneg_left ten_101 (Nat.cast_nonneg _)) (h.hundred_le_Q α)
    measure_family := fun α => ?_
    mul_weight_bound := fun π => le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h_exists_94 hH) zero_le_one) (Nat.cast_nonneg _)) (h.mul_weight_bound π) }
  rcases le_total 0 (sc.Y ^ sc.n) with hY | hY
  · exact le_trans (mul_le_mul_of_nonneg_left h_exists_94 hY) (h.measure_family α)
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hY (pow_nonneg (le_trans zero_le_one h_loc_8098) _))
      (Nat.cast_nonneg _)

theorem exists_uniform_family_bound (hS : galois_field_measure_condition) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (ζ : ∀ α, ResidueCellEstimate w sc (N α) (st α)) (PrimeToLevelData : ℝ), 2 ≤ PrimeToLevelData →
      multiplicity_scale_condition e N (|u| * PrimeToLevelData) 1 →
      FiniteIndexData.SquareCornerBounds (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N) (siegel_family_product e (fun α => (ζ α).toInv_100) u)
        (√(Fintype.card σ) * (5 * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + 10 / sc.T)) := by
  obtain ⟨c₀, h₀⟩ := ResidueMeasures_1.exists_endpoint_ball_exponent hS
  refine ⟨c₀, ?_⟩
  intro c hc w sc g hR hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have h_le_1699 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ pol_110) hR.2.2.2.1
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  exact h₀ w sc g (FiniteMeasureScaleBounds.mono hc hR) ((pow_le_pow_right₀ h_loc_8098 hc).trans hG) e st m l L q₀ N Q H
    (hC.mono hc hR)

end ExtendedRiemannHypothesis_1.BlockNormalForm
