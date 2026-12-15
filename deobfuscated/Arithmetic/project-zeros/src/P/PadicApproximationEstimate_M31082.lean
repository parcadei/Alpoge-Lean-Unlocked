module

public import P.RationalBoxApproximation_M51188
public import P.NegMulErrorBound_M48366
public import P.SiegelUniformizationCoordinate_M48199
public import P.RankPreservingEvaluationBound_M62856
public import P.FiltrationLevelConditionBoundedFiltrat_M52114
public import P.NormKroneckerEqMul_M72247

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FiniteEnumeration_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem padic_approximation_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ]
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α))
    (g : Γ → Box Q) (hg : padic_coefficient_condition g) {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hR : (Fintype.card σ : ℝ) * ((t : ℝ) * sc.G + 2) ≤ R) :
    wit_102 (exi_108 g hg (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)) (R / t) (Fintype.card σ * sc.e) := by
  intro X hX
  have h_loc_9987 : siegel_uniformization_1 fun o => g (X o) := uniformization_comp_1 hg X hX
  have h_loc_2770 : ∀ α, siegel_uniformization_1 fun o => g (X o) α := com_125.siegel_uniformization_coordinate_3 (X := fun α o => g (X o) α) h_loc_9987
  choose u hu hd using fun α => (J α).toEquivariantApproximation.approx _ (h_loc_2770 α)
  refine ⟨prime_power_fiber_scaling_finset_sum Finset.univ u, ?_, ?_⟩
  · have height_bound_scaled_monomial : filtration_level_condition (prime_power_fiber_scaling_finset_sum Finset.univ u) (∑ _α : σ, sc.G) :=
      relation_finset_sum (r := fun x a => filtration_level_condition x a) WeightFiltrationSplitting.zero_mem_filtration_zero
        (fun x a y b hx hy => hx.box hy) (fun α _ => (hu α).range)
    refine height_bound_scaled_monomial.mono ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le_div_iff₀ (by exact_mod_cast ht)]
    have hσ : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    nlinarith
  · calc dist (prime_power_fiber_scaling_finset_sum Finset.univ u) ((exi_108 g hg (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)).Y X)
        ≤ ∑ α : σ, dist (u α) ((J α).Y fun o => g (X o) α) := dist_finset_sum_le_sum_dist_1 _ _ _
      _ ≤ ∑ _α : σ, sc.e := Finset.sum_le_sum fun α _ => hd α
      _ = Fintype.card σ * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FiniteEnumeration_2
