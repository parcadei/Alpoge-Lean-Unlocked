module

public import P.Eval2PderivSumSmulMap_M00513
public import P.NegMulErrorBound_M48366
public import P.ReversedWeightSumApply_M63341

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.FiniteMeasureIntegration

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition

variable {w : com_125.FlatUltrafilterModel}

theorem exists_positive_pairing_family {Γ : Type} [Fintype Γ] {Θ : Type} (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) (g : ℕ → Γ → Θ)
    (hg : ∀ i j, i ≤ j → ∀ a b, g j a = g j b → g i a = g i b) :
    ∃ 𝒦 : Set w.A.M.F, AdditivePairingCone 𝒦 ∧ ∀ i, witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => g i (X o)) ∈ 𝒦 := by
  obtain ⟨I, hI⟩ := hX.1
  set Y : ℕ → RelationTerm prime_measure_index := fun i => Setoid.ker fun o => g i (X o) with hY
  have hon : ∀ i, (Y i).power_series_evaluation_condition I := by
    intro i
    rw [RelationTerm.power_series_evaluation_condition, Setoid.le_def]
    intro ω ω' h
    show g i (X ω) = g i (X ω')
    congr 1
    exact hI fun m hm => congrFun h ⟨m, hm⟩
  have anti : Antitone Y := by
    intro i j hij
    rw [Setoid.le_def]
    intro ω ω' h
    exact hg i j hij _ _ h
  have : Finite (Setoid Γ) :=
    Finite.of_injective (fun s : Setoid Γ => s.r) fun a b h => by cases a; cases b; cases h; rfl
  have hfin : (Set.range Y).Finite := by
    refine (Set.finite_range fun s : Setoid Γ => Setoid.comap X s).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨Setoid.ker (g i), Setoid.ext fun a b => Iff.rfl⟩
  obtain ⟨m, hm⟩ := hfin.exists_minimal (Set.range_nonempty Y)
  obtain ⟨n, hn⟩ := hm.prop
  have trace_span_of_paired_scalars : ∀ i, n ≤ i → Y i = Y n := fun i hi =>
    le_antisymm (anti hi) (hn ▸ hm.2 ⟨i, rfl⟩ (hn ▸ anti hi))
  obtain ⟨𝒦, h_loc_5357, hmem⟩ := exists_common_additive_pairing_cone w.A.toNormalizedMeasureAction hon anti trace_span_of_paired_scalars
  exact ⟨𝒦, h_loc_5357, fun i => hmem i⟩

end ExtendedRiemannHypothesis_1.complex_period_condition.FiniteMeasureIntegration
