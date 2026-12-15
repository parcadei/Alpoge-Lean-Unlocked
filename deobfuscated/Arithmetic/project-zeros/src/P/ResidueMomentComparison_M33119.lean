module
public import P.ResidueDerivationData_M23050
public import P.ExistsUniformWeightPowerBound_M38826
public import P.ValuationMatrixNormLeSqrt_M12812
public import P.ConeSumLeAdd_M07095
public import P.RationalPointEstimate_M01803

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem residue_moment_comparison (H : ResidueDerivationData w sc transfer_invariant_valuation_predicate q q' p g g' top lam)
    {h_loc_22486 : ResidueCellEstimate w sc q p} {h_arg_12674 : ResidueCellEstimate w sc q' ((1 - lam) • g')} {h_arg_10995 : ResidueCellEstimate w sc q ((1 - lam) • g)}
    (h_loc_16132 : prime_power_residue_family_condition.ResidueMomentBounds h_loc_22486) (h_arg_2282 : prime_power_residue_family_condition.ResidueMomentBounds h_arg_12674) (h_arg_464 : prime_power_residue_family_condition.ResidueMomentBounds h_arg_10995)
    {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o)) :
    dist (h_loc_22486.Y Z ⊞₂ lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') (h_arg_12674.Y X' ⊞₂ h_arg_10995.Y Z) ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hT := H.exists_small_power_specialization
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  set s := sc.T ^ (1 / 1000 : ℝ) with hs
  set x := sc.T ^ (1 / 2000 : ℝ) with hx
  have hxs : x ≤ s := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hx0 : 0 ≤ x := Real.rpow_nonneg adj_101.le _
  have h_loc_3903 : 1 ≤ Real.log sc.T := by
    have he : Real.exp 1 ≤ sc.T := by linarith [Real.exp_one_lt_d9, sc.hundred_le_thirtieth_power]
    have h := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  have hx1 : x + 1 ≤ s := by linarith [H.log_terms_le_fractional_powers]
  set Q : ℕ := ⌈Real.exp x⌉₊ with h_loc_22225
  have h_lt_421 : 0 < Q := Nat.ceil_pos.mpr (Real.exp_pos x)
  haveI : NeZero Q := ⟨h_lt_421.ne'⟩
  have h_loc_3705 : Real.exp x ≤ (Q : ℝ) := Nat.le_ceil _
  have h_le_3344 : (Q : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  have h_loc_8283 : x ≤ Real.log Q :=
    calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
      _ ≤ Real.log Q := Real.log_le_log (Real.exp_pos x) h_loc_3705
  have h_le_947 : Real.log Q ≤ s := by
    have h_ne_zero_368 : (0 : ℝ) < Q := by exact_mod_cast h_lt_421
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx0
    have h3 : (Q : ℝ) ≤ Real.exp (x + 1) := by
      rw [Real.exp_add]
      nlinarith
    have h4 : Real.log Q ≤ x + 1 := by
      have h5 := Real.log_le_log h_ne_zero_368 h3
      rwa [Real.log_exp] at h5
    linarith
  obtain ⟨J⟩ := (H.exists_uniform_prime_thresholds top H.concatenate_intervals.2.2.2 H.tiles.2.2.2 fun _ _ => le_rfl).1 Q h_loc_8283 h_le_947
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.sum_fiber_eq_sum_sigma
    rw [h] at h1
    simp at h1
  have hw := sc.exists_computable_growth_exponent P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.seven_le_mem P hP
  have h_le_6454 : (1 : ℝ) ≤ sc.Y := by linarith [hw.2]
  have h_loc_3952 : ∀ b : ℕ → ℝ → ℝ≥0, (∀ m, Measurable (b m)) → (∀ m μ, b m μ ≤ top m μ) →
      profile_comparison sc.n b b ≤ s := by
    intro b dedekind_bound_of_eliminant hbt
    calc profile_comparison sc.n b b ≤ sc.n * Real.log sc.Y :=
          profile_comparison_self_le_log dedekind_bound_of_eliminant (fun m μ => (hbt m μ).trans (J.le_one m μ)) h_le_6454 fun m μ h => by
            have h' : top m μ ≠ 0 := fun h0 => h (le_antisymm ((hbt m μ).trans h0.le) zero_le)
            obtain ⟨h1, h2⟩ := J.supp m μ h'
            exact ⟨h1, h2.trans_le (hw.1.trans hw.2)⟩
      _ ≤ s := hT.2.1
  have hft : ∀ m μ, (1 - lam) * g' m μ ≤ top m μ := fun m μ => le_trans le_add_self (H.le_top m μ)
  have hgp := h_loc_3952 p H.concatenate_intervals.1.1 fun m μ => le_trans le_self_add (H.le_top m μ)
  have hgf := h_loc_3952 ((1 - lam) • g') (fun m => (H.concatenate_intervals.2.2.1.1 m).const_smul (1 - lam)) fun m μ => hft m μ
  have hgh := h_loc_3952 ((1 - lam) • g) (fun m => (H.concatenate_intervals.2.1.1 m).const_smul (1 - lam)) fun m μ =>
    le_trans (mul_le_mul_of_nonneg_left (H.standard_growth_le m μ) zero_le) (hft m μ)
  have hcell : ∀ {b : ℕ → ℝ → ℝ≥0} {q₀ : ℕ} [NeZero q₀] (ζ : ResidueCellEstimate w sc q₀ b), prime_power_residue_family_condition.ResidueMomentBounds ζ →
      profile_comparison sc.n b b ≤ s → ∀ X : characteristic_locus → ZMod q₀, siegel_uniformization_1 X → isi_100 (ζ.Y X) ≤ 2 * s := by
    intro b q₀ _ ζ hζ hg X hX
    have h1 := (abs_le.mp (hζ.norm_sq_eq_step_sum X hX)).2
    have h_loc_21124 : 1 / sc.T ≤ 1 := (div_le_one adj_101).2 pol_110
    have hs1 : 1 ≤ s := Real.one_le_rpow pol_110 (by norm_num)
    have hn := matrix_norm_nonneg (ζ.Y X)
    nlinarith
  have int_109 : siegel_uniformization_1 Z := siegel_uniformization_1.exists_level_three_translate (E := Z) (E' := X') h_loc_11117
  have hX' : siegel_uniformization_1 X' := siegel_uniformization_1.snd (E := Z) (E' := X') h_loc_11117
  have h_le_4804 : Real.log q' ≤ s := by
    have h_loc_12463 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
    have h1 : (q' : ℝ) ≤ q := by nlinarith [H.qq]
    exact (Real.log_le_log h_loc_12463 h1).trans (H.augmented_variable.trans hxs)
  have hF : isi_100 (lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') ≤ s := by
    rw [gauss_valuation_smul]
    have h1 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') ≤ √s := com_125.valuation_matrix_norm_le_sqrt w.A.toNormalizedMeasureAction hX' id h_le_4804
    have hs1 : 1 ≤ s := Real.one_le_rpow pol_110 (by norm_num)
    have h2 : √s ≤ s := by
      have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ s by linarith)
      have h4 := Real.sqrt_nonneg s
      nlinarith
    have hl : (lam : ℝ) ≤ 1 := by exact_mod_cast H.bounded_basis_of_large_gap
    have h5 := matrix_norm_nonneg (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X')
    have abv_100 := lam.2
    nlinarith
  have hp := hcell h_loc_22486 h_loc_16132 hgp Z int_109
  have hf := hcell h_arg_12674 h_arg_2282 hgf X' hX'
  have hh := hcell h_arg_10995 h_arg_464 hgh Z int_109
  have hA := com_125.FinitePrimeSets_1.cone_sum_le_add (h_loc_22486.Y Z) (lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X')
  have hB := com_125.FinitePrimeSets_1.cone_sum_le_add (h_arg_12674.Y X') (h_arg_10995.Y Z)
  have hd := com_125.dist_le_add_local_test_norms (h_loc_22486.Y Z ⊞₂ lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') (h_arg_12674.Y X' ⊞₂ h_arg_10995.Y Z)
  have hfin : 7 * s ≤ sc.T ^ (1 / 100 : ℝ) := by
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
    have h_le_2079 : (7 : ℝ) ≤ (10 : ℝ) ^ (45 : ℝ) := by
      have spe_100 : (10 : ℝ) ^ (45 : ℝ) = (10 : ℝ) ^ (45 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (10 : ℝ) 45
      rw [spe_100]
      norm_num
    have hs0 : 0 ≤ s := Real.rpow_nonneg adj_101.le _
    rw [hsplit]
    nlinarith
  linarith

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures
