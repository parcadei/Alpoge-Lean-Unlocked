module

public import P.Eval2PderivSumSmulMap_M00513
public import P.NegMulErrorBound_M48366
public import P.SiegelUniformizationFstOfProd_M67785
public import P.ResidueModuliFamilyEstimate_M67368
public import P.PadicCoefficientUncurry_M90552
public import P.CombineResidueCoordinatesInjective_M19433
public import P.TranslatedFiberCoefficientCondition_M94052

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q q Q' q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (Q' α)] [∀ α, NeZero (q' α)]

theorem invariant_family_comparison {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (v : marked_geometric_fiber) (wed_100 : ∀ u : ℤ, v = some u → |u| ≤ 2) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (ξ : Inv_100 w (∀ α, ZMod (Q α))) (Y : Inv_100 w (∀ α, ZMod (q α))) {δ S Λ e : ℝ}
    (h : Le combine_residue_families_1 ξ Y δ) (hξ : dist_le_of_observable_family_close ξ S Λ e) (hS : Real.log (∏ α, (Q α : ℝ)) ≤ S)
    (hQ' : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α)
    (hq : ∀ α β, 3 ^ r * (r + 1) * (q' β : ℝ) * sc.T ^ 4 ≤ q α)
    (exh_100 : Real.log (∏ α, (Q' α : ℝ)) + Real.log (∏ α, (Q α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le combine_residue_families_1 (eval2_pderiv_sum_smul_map Q' v ρ₀ ξ) (eval2_pderiv_sum_smul_map q' v ρ₀ Y)
      (δ + e + Λ * int_to_lex_product (sc.T ^ (-3 : ℝ)) S + prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  classical
  have hbij : ∀ {a b : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (a α)] (d : ∀ α, ZMod (b α)),
      Function.Bijective fun x : (∀ α, ZMod (a α)) => combine_residue_families_1 x d := by
    intro a b _ d
    refine ⟨fun x y hxy => ?_, fun z => ⟨fun α => z α - ((d α).val : ZMod (a α)), ?_⟩⟩
    · funext α
      have h1 := congrFun hxy α
      simpa [combine_residue_families_1] using h1
    · funext α
      simp [combine_residue_families_1]
  have h_loc_16211 : ∀ d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)),
      Function.Bijective fun p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => (combine_residue_families_1 p.1 d.1, combine_residue_families_1 p.2 d.2) :=
    fun d => (hbij d.1).prodMap (hbij d.2)
  have pol_110 : (1 : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
    exact h1.trans aev_102.1
  have hτ1 : sc.T ^ (-3 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
  have hA := ModularDistribution_5.le_of_analytic_bounds h hξ (τ := sc.T ^ (-3 : ℝ)) (by positivity) hτ1
    (fun p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => residue_translate p.2 (fiber_weight_transform v (lift p.1)))
    (ModularDistribution_5.translated_fiber_coefficient_condition v)
    (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => residue_translate p.2 (fiber_weight_transform v (lift p.1)))
    (ModularDistribution_5.translated_fiber_coefficient_condition v) h_loc_16211
    (fun P R hPR => ModularDistribution_5.uniform_residue_translate_1 v P R hPR)
    (fun P R hPR => ModularDistribution_5.residue_moduli_family_estimate aev_102 v wed_100 hQ' hq hnm P R hPR)
  have hB := ModularDistribution_5.combine_residue_map_bound (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q') v ρ₀
  have hAB := lintegral_le_of_exceptional_set hA hB
  have hE : Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)))
        (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => (combine_residue_families_1 p.1 d.1, combine_residue_families_1 p.2 d.2))
      (invariant_siegel_product (q' := Q') v ρ₀ ξ) (invariant_siegel_product (q' := q') v ρ₀ Y)
      (δ + e + Λ * int_to_lex_product (sc.T ^ (-3 : ℝ)) S + 0) := by
    refine ⟨hAB.1, fun A X h_le_5470 => ?_⟩
    have h2 := hAB.2 A X h_le_5470
    simpa only [add, Inv_100.combine_siegel_families, exi_108, Inv_100.exi_108, exists_bounded_local_ideal_expansion, invariant_siegel_product, siegel_family_statistic, MetricCone.zero_box_add_1] using h2
  have hP := uniform_action_fst (hbij (a := Q') (b := q')) (fun _ _ => rfl) hE
  have hlo_101 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  exact family_le_mono hP (by linarith)

end ExtendedRiemannHypothesis_1.complex_period_condition
