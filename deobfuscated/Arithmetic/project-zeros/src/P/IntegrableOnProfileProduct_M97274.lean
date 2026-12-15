module

public import P.AdjointInvariantProjector_M93831
public import P.ExistsUniformWeightPowerBound_M38826
public import P.ProfileComparisonSelfLe_M45505

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueIntegral

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

private theorem profile_integrand_indicator_bound {g : FiniteSetWithZeroAndFinset} {a b : ℕ → ℝ → ℝ≥0} (ht : g.is_ball_bound a)
    (h1 : ∀ m μ, a m μ ≤ 1) (h_loc_21736 : ∀ m μ, b m μ ≤ 1) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    |(a m μ : ℝ) * b m μ / μ| ≤
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun μ : ℝ => μ⁻¹) μ := by
  by_cases hI : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hI]
    have h0 : (0 : ℝ) ≤ a m μ := (a m μ).2
    have h_loc_23187 : (0 : ℝ) ≤ b m μ := (b m μ).2
    have harnack_imaginary_part : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
    have hb1 : (b m μ : ℝ) ≤ 1 := by exact_mod_cast h_loc_21736 m μ
    rw [abs_of_nonneg (by positivity), div_eq_mul_inv]
    have : (a m μ : ℝ) * b m μ ≤ 1 := by nlinarith
    have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ.le
    nlinarith
  · rw [Set.indicator_of_notMem hI, g.profile_zero_outside_interval ht m hI]
    simp

private theorem integral_inv_indicator_exp_interval (g : FiniteSetWithZeroAndFinset) :
    IntegrableOn ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun μ : ℝ => μ⁻¹) (Set.Ioi 0) ∧
      ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun μ : ℝ => μ⁻¹) μ =
        g.K * g.η := by
  set B := g.β * Real.exp (g.K * g.η) with hB
  have hβ := g.beta_condition
  have h_le_7586 : g.β ≤ B := le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.inv_sq_pos; positivity))
  have hon : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc g.β B) := by
    have hcont : ContinuousOn (fun μ : ℝ => μ⁻¹) (Set.Icc g.β B) :=
      continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hβ hx.1)
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  refine ⟨(hon.integrable_indicator measurableSet_Ioc).integrableOn, ?_⟩
  calc ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β B).indicator (fun μ : ℝ => μ⁻¹) μ
      = ∫ μ in Set.Ioc g.β B, μ⁻¹ := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
        congr 1
        rw [Set.inter_eq_left.mpr]
        exact fun x hx => lt_trans hβ hx.1
    _ = Real.log (B / g.β) := by
        rw [← intervalIntegral.integral_of_le h_le_7586, integral_inv_of_pos hβ (lt_of_lt_of_le hβ h_le_7586)]
    _ = g.K * g.η := by
        rw [hB, mul_div_cancel_left₀ _ (ne_of_gt hβ), Real.log_exp]

private theorem integrable_on_profile_product {g : FiniteSetWithZeroAndFinset} {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m))
    (hb : ∀ m, Measurable (b m)) (ht : g.is_ball_bound a) (h1 : ∀ m μ, a m μ ≤ 1) (h_loc_21736 : ∀ m μ, b m μ ≤ 1)
    (m : ℕ) : IntegrableOn (fun μ : ℝ => (a m μ : ℝ) * b m μ / μ) (Set.Ioi 0) := by
  have hmeas : Measurable fun μ : ℝ => (a m μ : ℝ) * b m μ / μ := by
    have := ha m
    have := hb m
    fun_prop
  refine Integrable.mono' (integral_inv_indicator_exp_interval g).1 hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
  rw [Real.norm_eq_abs]
  exact profile_integrand_indicator_bound ht h1 h_loc_21736 m hμ

private theorem profile_difference_estimate {g : FiniteSetWithZeroAndFinset} {a a' : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m))
    (ha' : ∀ m, Measurable (a' m)) (ht : g.is_ball_bound a) (ht' : g.is_ball_bound a') (h1 : ∀ m μ, a m μ ≤ 1)
    (h_loc_21736 : ∀ m μ, a' m μ ≤ 1) {δ : ℝ} (hδ : ∀ m μ, |(a m μ : ℝ) - a' m μ| ≤ δ) (m : ℕ) :
    (∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ) + (∫ μ in Set.Ioi (0 : ℝ), (a' m μ : ℝ) * a' m μ / μ) -
        2 * ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a' m μ / μ ≤ g.K * g.η * δ ^ 2 := by
  set u := (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun μ : ℝ => μ⁻¹ with hu
  have ist_101 := integrable_on_profile_product ha ha ht h1 h1 m
  have ite_101 := integrable_on_profile_product ha' ha' ht' h_loc_21736 h_loc_21736 m
  have ite_102 := integrable_on_profile_product ha ha' ht h1 h_loc_21736 m
  obtain ⟨valuation_int_eq_one_of_not_dvd_1, h_loc_24123⟩ := integral_inv_indicator_exp_interval g
  have one_le_secondary_scale : IntegrableOn (fun μ : ℝ => (a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ) (Set.Ioi 0) :=
    ist_101.add ite_101
  rw [← integral_add ist_101 ite_101, ← integral_const_mul, ← integral_sub one_le_secondary_scale (ite_102.const_mul 2)]
  have hbound : ∀ μ ∈ Set.Ioi (0 : ℝ),
      (a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ - 2 * ((a m μ : ℝ) * a' m μ / μ) ≤ δ ^ 2 * u μ := by
    intro μ hμ
    have hμ0 : (0 : ℝ) < μ := hμ
    have heq : (a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ - 2 * ((a m μ : ℝ) * a' m μ / μ) =
        ((a m μ : ℝ) - a' m μ) ^ 2 / μ := by
      field_simp
      ring
    rw [heq]
    by_cases hI : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
    · rw [hu, Set.indicator_of_mem hI, ← div_eq_mul_inv]
      have hd := hδ m μ
      have hsq : ((a m μ : ℝ) - a' m μ) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      exact div_le_div_of_nonneg_right hsq hμ0.le
    · rw [hu, Set.indicator_of_notMem hI, g.profile_zero_outside_interval ht m hI,
        g.profile_zero_outside_interval ht' m hI]
      simp
  calc ∫ μ in Set.Ioi (0 : ℝ),
        ((a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ - 2 * ((a m μ : ℝ) * a' m μ / μ))
      ≤ ∫ μ in Set.Ioi (0 : ℝ), δ ^ 2 * u μ :=
        setIntegral_mono_on (one_le_secondary_scale.sub (ite_102.const_mul 2)) (valuation_int_eq_one_of_not_dvd_1.const_mul _) measurableSet_Ioi hbound
    _ = g.K * g.η * δ ^ 2 := by
        rw [integral_const_mul, h_loc_24123]
        ring

theorem profile_perturbation_bound {g : FiniteSetWithZeroAndFinset} {n : ℕ} {a a' : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m))
    (ha' : ∀ m, Measurable (a' m)) (ht : g.is_ball_bound a) (ht' : g.is_ball_bound a') (h1 : ∀ m μ, a m μ ≤ 1)
    (h_loc_21736 : ∀ m μ, a' m μ ≤ 1) {δ : ℝ} (hδ : ∀ m μ, |(a m μ : ℝ) - a' m μ| ≤ δ) :
    profile_comparison n a a + profile_comparison n a' a' - 2 * profile_comparison n a a' ≤ n * g.K * g.η * δ ^ 2 := by
  unfold profile_comparison
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  calc ∑ m ∈ Finset.range n, ((∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ) +
          (∫ μ in Set.Ioi (0 : ℝ), (a' m μ : ℝ) * a' m μ / μ) -
          2 * ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a' m μ / μ)
      ≤ ∑ _m ∈ Finset.range n, (g.K * g.η * δ ^ 2 : ℝ) :=
        Finset.sum_le_sum fun m _ => profile_difference_estimate ha ha' ht ht' h1 h_loc_21736 hδ m
    _ = n * g.K * g.η * δ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

theorem observable_dist_sq_le_profiles (w : FlatUltrafilterModel) {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q a)
    (J' : w.InvariantPairApproximation sc q a') {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) :
    dist (J.Y X) (J'.Y X) ^ 2 ≤
      profile_comparison sc.n a a + profile_comparison sc.n a' a' - 2 * profile_comparison sc.n a a' + 400 * sc.e * sc.T := by
  rw [MetricCone.dist_sq_eq_symm_integral]
  have h1 := abs_le.1 (J.abs_sq_sub_profile_le w hX)
  have h2 := abs_le.1 (J'.abs_sq_sub_profile_le w hX)
  have h3 := abs_le.1 (J.pairing_sub_profile_bound w J' hX)
  have he := sc.ramification_index_pos
  have hT := sc.hundred_le_thirtieth_power
  nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end ExtendedRiemannHypothesis_1.ResidueIntegral

end
