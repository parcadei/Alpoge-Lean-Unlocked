module
public import P.AnalyticMatrixBoundsMono_M00916
public import P.DistFinsetSumCharacterLe_M33631
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteProbability_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

theorem analytic_bounds_weighted_product {N : ℕ} {Γ : Type} [Fintype Γ] {F : Fin N → Inv_100 w Γ} {S Λ e : ℝ}
    (h : ∀ l, dist_le_of_observable_family_close (F l) S Λ e) : dist_le_of_observable_family_close (Inv_100.wei_100 F) S (N * Λ) (N * e) := by
  intro X X' hX hX' τ h_le_4907 hτ1 hpr
  have h_loc_4242 : ∀ l, siegel_uniformization_1 fun o => X o l := fun l =>
    ((joint_iff_marginals_and_independence (E := fun l o => X o l)).mp hX).1 l
  have h_loc_20405 : ∀ l, siegel_uniformization_1 fun o => X' o l := fun l =>
    ((joint_iff_marginals_and_independence (E := fun l o => X' o l)).mp hX').1 l
  have h_loc_12221 : ∀ l, thi_100 (fun o => X o l ≠ X' o l) ≤ τ := fun l =>
    le_trans (measureReal_mono fun o (ho : X o l ≠ X' o l) (hc : X o = X' o) => ho (congrFun hc l)) hpr
  have hl : ∀ l, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l) ≤ e + Λ * int_to_lex_product τ S :=
    fun l => h l _ _ (h_loc_4242 l) (h_loc_20405 l) τ h_le_4907 hτ1 (h_loc_12221 l)
  show dist (Inv_100.evaluate_siegel_family F X) (Inv_100.evaluate_siegel_family F X') ≤ N * e + N * Λ * int_to_lex_product τ S
  unfold Inv_100.evaluate_siegel_family
  refine (PrimeLogarithm.dist_finset_sum_character_le _ _ _).trans ?_
  calc ∑ l ∈ Finset.univ, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l)
      ≤ ∑ _l : Fin N, (e + Λ * int_to_lex_product τ S) := Finset.sum_le_sum fun l _ => hl l
    _ = N * e + N * Λ * int_to_lex_product τ S := by simp; ring

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteProbability_1
