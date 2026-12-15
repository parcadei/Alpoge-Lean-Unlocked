module
public import P.ResidueDerivationData_M23050
import P.ExistsUniformWeightPowerBound_M38826
import P.SevenLeScale_M02033

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

namespace ResidueMeasure_14

theorem one_le_log_of_hundred_le {T : ℝ} (hT : 100 ≤ T) : 1 ≤ Real.log T := by
  have he : Real.exp 1 ≤ T := le_trans (by linarith [Real.exp_one_lt_d9]) hT
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he

theorem exists_large_scale_nat {T : ℝ} (hT : 100 ≤ T)
    (h_loc_2028 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ) := by
  have adj_101 : 0 < T := by linarith
  set lo : ℝ := T ^ (1 / 2000 : ℝ) with hlo
  have hle_130 : 0 ≤ lo := Real.rpow_nonneg adj_101.le _
  have hL := one_le_log_of_hundred_le hT
  have he1 : 1 ≤ Real.exp lo := Real.one_le_exp hle_130
  have tangent_size_one_of_height_axioms : Real.exp lo ≤ (⌈Real.exp lo⌉₊ : ℝ) := Nat.le_ceil _
  have rat_norm_inv_two_le_one : (⌈Real.exp lo⌉₊ : ℝ) < Real.exp lo + 1 := Nat.ceil_lt_add_one (by positivity)
  have tan_101 : (0 : ℝ) < (⌈Real.exp lo⌉₊ : ℝ) := lt_of_lt_of_le (by norm_num) (he1.trans tangent_size_one_of_height_axioms)
  refine ⟨⌈Real.exp lo⌉₊, by exact_mod_cast tan_101, ?_, ?_⟩
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log (⌈Real.exp lo⌉₊ : ℝ) := Real.log_le_log (Real.exp_pos lo) tangent_size_one_of_height_axioms
  · have h_loc_809 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hle : (⌈Real.exp lo⌉₊ : ℝ) ≤ Real.exp (lo + 1) := by
      rw [Real.exp_add]; nlinarith [Real.exp_pos lo]
    have h3 : Real.log (⌈Real.exp lo⌉₊ : ℝ)    ≤ lo + 1 :=
      (Real.log_le_log tan_101 hle).trans (Real.log_exp _).le
    linarith

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}

theorem residue_moment_estimate_1 (hT : modular_divisibility_data_condition_1 sc) {Q r : ℕ} [NeZero Q] [NeZero r]
    {top a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc Q top) (ha : ∀ m, Measurable (a m)) (hle : ∀ m μ, a m μ ≤ top m μ)
    {ζ : ResidueCellEstimate w sc r a} (hζ : ResidueMomentBounds ζ) {X : characteristic_locus → ZMod r} (hX : siegel_uniformization_1 X) :
    isi_100 (ζ.Y X) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by
  have h_le_6454 : 1 ≤ sc.Y := by linarith [sc.seven_le_scale]
  have h1 : ∀ m μ, a m μ ≤ 1 := fun m μ => (hle m μ).trans (J.le_one m μ)
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h => by
    have htop : top m μ ≠ 0 := fun h0 => h (le_antisymm ((hle m μ).trans h0.le) zero_le)
    exact ⟨(J.supp m μ htop).1, lt_of_lt_of_le (J.supp m μ htop).2 sc.lower_scale_le_height⟩
  have hg : profile_comparison sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) := (profile_comparison_self_le_log ha h1 h_le_6454 hs).trans hT.2.1
  have hn := (abs_le.mp (hζ.norm_sq_eq_step_sum X hX)).2
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h1t : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  linarith

end ResidueMeasure_14

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem residue_observable_size_le (H : ResidueDerivationData w sc transfer_invariant_valuation_predicate q q' p g g' top lam)
    {ζ : ResidueCellEstimate w sc q (p + (1 - lam) • g)} (hζ : prime_power_residue_family_condition.ResidueMomentBounds ζ)
    {Z : characteristic_locus → ZMod q} (int_109 : siegel_uniformization_1 Z) :
    isi_100 (ζ.Y Z) ≤ 10 * sc.T ^ (1 / 2000 : ℝ) := by
  have hT := H.exists_small_power_specialization
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  obtain ⟨Q, h_ne_zero_368, h_loc_8283, h_le_947⟩ := ResidueMeasure_14.exists_large_scale_nat h_loc_22210 H.log_terms_le_fractional_powers
  haveI : NeZero Q := ⟨h_ne_zero_368.ne'⟩
  obtain ⟨J⟩ := (H.exists_uniform_prime_thresholds top H.concatenate_intervals.2.2.2 H.tiles.2.2.2 (fun _ _ => le_rfl)).1 Q h_loc_8283 h_le_947
  have hle : ∀ j μ, (p + (1 - lam) • g) j μ ≤ top j μ := fun j μ => by
    have h := H.le_top j μ
    have hg := H.standard_growth_le j μ
    show p j μ + (1 - lam) * g j μ ≤ top j μ
    exact le_trans (by gcongr) h
  have hm : ∀ m, Measurable ((p + (1 - lam) • g) m) := fun m => by
    have h := (H.concatenate_intervals.1.1 m).add ((H.concatenate_intervals.2.1.1 m).const_smul (1 - lam))
    exact h
  have hn := ResidueMeasure_14.residue_moment_estimate_1 hT J hm hle hζ int_109
  set s : ℝ := sc.T ^ (1 / 2000 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg adj_101.le _
  have hss : s ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have h0 : 0 ≤ isi_100 (ζ.Y Z) := dist_nonneg
  by_contra hc
  push_neg at hc
  have := mul_self_lt_mul_self (by positivity) hc
  nlinarith

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures
