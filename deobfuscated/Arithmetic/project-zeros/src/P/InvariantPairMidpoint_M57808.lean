module

public import P.NegMulErrorBound_M48366
public import P.MidpointApproximationComparison_M84415

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}

theorem dist_pair_approximations_le (J : w.InvariantPairApproximation sc q a) (J' : w.InvariantPairApproximation sc q b) {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) :
    dist (J.Y X) (J'.Y X) ≤ √(weight_pair_discrepancy sc.n a b) + 20 * √(sc.e * sc.T) := by
  have h1 := J.abs_sq_sub_profile_le w hX
  have h2 := J'.abs_sq_sub_profile_le w hX
  have h3 := J.pairing_sub_profile_bound w J' hX
  have hd := dist_sq_eq_symm_integral (J.Y X) (J'.Y X)
  have he : 0 ≤ sc.e * sc.T := by have := sc.ramification_index_pos; have := sc.hundred_le_thirtieth_power; positivity
  unfold weight_pair_discrepancy
  set D := profile_comparison sc.n a a + profile_comparison sc.n b b - 2 * profile_comparison sc.n a b with hD
  have hsq : dist (J.Y X) (J'.Y X) ^ 2 ≤ D + 400 * (sc.e * sc.T) := by
    rw [hd, hD]
    have := abs_le.mp h1; have := abs_le.mp h2; have := abs_le.mp h3
    nlinarith
  have hs1 := Real.sqrt_nonneg D
  have det_eq_weight_two_minor := Real.sqrt_nonneg (sc.e * sc.T)
  have h_le_7763 := Real.sq_sqrt he
  have h_le_3096 : D ≤ √D ^ 2 := by
    rcases le_or_gt 0 D with h0 | h0
    · rw [Real.sq_sqrt h0]
    · nlinarith [sq_nonneg (√D)]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  nlinarith

theorem invariant_pair_midpoint {Q : ℕ} [NeZero Q] (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : modular_divisibility_data_condition_1 sc)
    (MatrixParameterBounds : w.InvariantPairApproximation sc Q a) (SiegelAnalyticHypotheses : w.InvariantPairApproximation sc Q b)
    (coordinate_relation_set : w.InvariantPairApproximation sc Q ((1 / 2 : ℝ≥0) • (a + b))) {h_arg_13010 : ResidueCellEstimate w sc q ((1 / 2 : ℝ≥0) • (a + b))} (h_loc_3135 : ResidueMomentBounds h_arg_13010)
    {ζ : ResidueCellEstimate w sc q a} {ζ' : ResidueCellEstimate w sc q b} (hζ : ResidueMomentBounds ζ)
    (hζ' : ResidueMomentBounds ζ') {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) :
    dist (ζ.Y X) (ζ'.Y X) ≤ √(weight_pair_discrepancy sc.n a b) + √(2 / sc.T + neg_mul_error_bound sc 2 ^ 2 / 50) := by
  have h1 := hζ.norm_sq_eq_step_sum X hX
  have h2 := hζ'.norm_sq_eq_step_sum X hX
  have h3 := midpoint_approximation_comparison hQ h_loc_21966 hT MatrixParameterBounds SiegelAnalyticHypotheses coordinate_relation_set h_loc_3135 hζ hζ' hX
  have hd := dist_sq_eq_symm_integral (ζ.Y X) (ζ'.Y X)
  have hT : 0 < sc.T := by have := sc.hundred_le_thirtieth_power; linarith
  have hc : 0 ≤ neg_mul_error_bound sc 1 := by unfold neg_mul_error_bound; positivity
  have he : 0 ≤ 2 / sc.T + neg_mul_error_bound sc 2 ^ 2 / 50 := by positivity
  unfold weight_pair_discrepancy
  set D := profile_comparison sc.n a a + profile_comparison sc.n b b - 2 * profile_comparison sc.n a b with hD
  set E := 2 / sc.T + neg_mul_error_bound sc 2 ^ 2 / 50 with hE
  have hsq : dist (ζ.Y X) (ζ'.Y X) ^ 2 ≤ D + E := by
    rw [hd, hD, hE]
    have := abs_le.mp h1; have := abs_le.mp h2; have := abs_le.mp h3
    have : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
    nlinarith
  have hs1 := Real.sqrt_nonneg D
  have det_eq_weight_two_minor := Real.sqrt_nonneg E
  have h_le_7763 := Real.sq_sqrt he
  have h_le_3096 : D ≤ √D ^ 2 := by
    rcases le_or_gt 0 D with h0 | h0
    · rw [Real.sq_sqrt h0]
    · nlinarith [sq_nonneg (√D)]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  nlinarith

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
