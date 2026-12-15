module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.ValuationMatrixNormLeSqrt_M12812
public import P.ConeSumLeAdd_M07095
public import P.RationalPointEstimate_M01803

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_6

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem truncated_profile_comparison (h_le_5931 : θ ≤ 1) (hT : modular_divisibility_data_condition_1 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (h_arg_285 : w.InvariantPairApproximation sc Q (fun m μ => min (a m μ) θ)) (h_arg_1653 : w.InvariantPairApproximation sc Q (fun m μ => a m μ - θ))
    {h_arg_13010 : ResidueCellEstimate w sc q (fun m μ => min (a m μ) θ)} {h_arg_11793 : ResidueCellEstimate w sc q' (fun m μ => a m μ - θ)} (h_loc_3135 : ResidueMomentBounds h_arg_13010) (h_loc_11328 : ResidueMomentBounds h_arg_11793)
    {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o)) :
    dist (h_arg_13010.Y Z ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') (h_arg_11793.Y X') ≤ sc.T ^ (1 / 100 : ℝ) := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  set s := sc.T ^ (1 / 1000 : ℝ) with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow pol_110 (by norm_num)
  have h_loc_3952 : ∀ {b : ℕ → ℝ → ℝ≥0} {Q₀ : ℕ} [NeZero Q₀], w.InvariantPairApproximation sc Q₀ b → profile_comparison sc.n b b ≤ s := by
    intro b Q₀ _ J
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h1 := sc.ω.sum_fiber_eq_sum_sigma
      rw [h] at h1
      simp at h1
    have hw := sc.exists_computable_growth_exponent P hP
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.seven_le_mem P hP
    have h_le_6454 : (1 : ℝ) ≤ sc.Y := by linarith [hw.2]
    calc profile_comparison sc.n b b ≤ sc.n * Real.log sc.Y :=
          profile_comparison_self_le_log J.concatenate_intervals.1 J.le_one h_le_6454
            (fun m μ h => ⟨(J.supp m μ h).1, (J.supp m μ h).2.trans_le (hw.1.trans hw.2)⟩)
      _ ≤ s := hT.2.1
  have hcell : ∀ {b : ℕ → ℝ → ℝ≥0} {q₀ : ℕ} [NeZero q₀] (ζ : ResidueCellEstimate w sc q₀ b), ResidueMomentBounds ζ →
      profile_comparison sc.n b b ≤ s → ∀ X : characteristic_locus → ZMod q₀, siegel_uniformization_1 X → isi_100 (ζ.Y X) ≤ 2 * s := by
    intro b q₀ _ ζ hζ hg X hX
    have h1 := (abs_le.mp (hζ.norm_sq_eq_step_sum X hX)).2
    have h_loc_21124 : 1 / sc.T ≤ 1 := (div_le_one adj_101).2 pol_110
    have hn := matrix_norm_nonneg (ζ.Y X)
    nlinarith
  have int_109 : siegel_uniformization_1 Z := siegel_uniformization_1.exists_level_three_translate (E := Z) (E' := X') h_loc_11117
  have hX' : siegel_uniformization_1 X' := siegel_uniformization_1.snd (E := Z) (E' := X') h_loc_11117
  have h_le_4804 : Real.log q' ≤ s := by
    have h_loc_12463 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have integral_base_eq : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ pol_110
    have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
    have h_mem_1226 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h1 : (q' : ℝ) ≤ Q := by nlinarith
    exact (Real.log_le_log h_loc_12463 h1).trans h_loc_21966
  have hF : isi_100 (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') ≤ s := by
    rw [gauss_valuation_smul]
    have h1 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') ≤ √s :=
      com_125.valuation_matrix_norm_le_sqrt w.A.toNormalizedMeasureAction hX' id h_le_4804
    have h2 : √s ≤ s := by
      have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ s by linarith)
      have h4 := Real.sqrt_nonneg s
      nlinarith
    have hθ : (θ : ℝ) ≤ 1 := by exact_mod_cast h_le_5931
    have h5 := matrix_norm_nonneg (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X')
    have abv_100 := θ.2
    nlinarith
  have hm := hcell h_arg_13010 h_loc_3135 (h_loc_3952 h_arg_285) Z int_109
  have hr := hcell h_arg_11793 h_loc_11328 (h_loc_3952 h_arg_1653) X' hX'
  have height_bound_scaled_monomial := com_125.FinitePrimeSets_1.cone_sum_le_add (h_arg_13010.Y Z) (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X')
  have hd := com_125.dist_le_add_local_test_norms (h_arg_13010.Y Z ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') (h_arg_11793.Y X')
  have hfin : 5 * s ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hsplit : sc.T ^ (1 / 100 : ℝ) = s * sc.T ^ (9 / 1000 : ℝ) := by
      rw [hs, ← Real.rpow_add adj_101]
      norm_num
    have hlo_156 : (10 : ℝ) ^ (45 : ℝ) ≤ sc.T ^ (9 / 1000 : ℝ) := by
      have e1 : (10 : ℝ) ^ (45 : ℝ) = ((10 : ℝ) ^ (5000 : ℝ)) ^ (9 / 1000 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      have e2 : (10 : ℝ) ^ (5000 : ℝ) = (10 : ℝ) ^ (5000 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (10 : ℝ) 5000
      rw [e1, e2]
      exact Real.rpow_le_rpow (by positivity) hT.1 (by norm_num)
    have h_le_2079 : (5 : ℝ) ≤ (10 : ℝ) ^ (45 : ℝ) := by
      have spe_100 : (10 : ℝ) ^ (45 : ℝ) = (10 : ℝ) ^ (45 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (10 : ℝ) 45
      rw [spe_100]
      norm_num
    rw [hsplit]
    nlinarith
  linarith

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_6
