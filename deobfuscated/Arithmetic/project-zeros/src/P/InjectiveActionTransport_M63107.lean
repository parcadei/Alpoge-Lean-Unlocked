module
public import P.SquareCornerBounds_M08298
public import P.BoundedParameterSetOfLoc_M68071
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteIndexData.CountingMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem injective_action_transport {Θ scale_eq_1 : Type} [Fintype Θ] [Fintype scale_eq_1] {act : Γ → Δ → Γ}
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → scale_eq_1)
    (b : scale_eq_1 → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (square_corner_bounds_map ρ φ (exists_bounded_local_ideal_expansion : Inv_100 w Γ)) (square_corner_bounds_map ρ ψ (exists_bounded_local_ideal_expansion : Inv_100 w Δ)) 0 := by
  refine ⟨hact, fun A X h_le_5470 => ?_⟩
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hact d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hact d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  have h_loc_16997 : siegel_uniformization_1 (exi_114 (fun o => act (A o) (X o)) X) :=
    siegel_uniformization_1.comp h_le_5470 (uniform_fibers_of_equiv (Equiv.ofBijective _ hg))
  have hI : Indep A X := (uniform_pair_iff.1 h_le_5470).2.2
  have hI' : Indep (fun o => act (A o) (X o)) X := (uniform_pair_iff.1 h_loc_16997).2.2
  have blo_104 : Indep (fun o => φ (A o)) (fun o => ψ (X o)) :=
    hI.mono (fun ω ω' h => by simp only [h]) (fun ω ω' h => by simp only [h])
  have hJ' : Indep (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)) :=
    hI'.mono (fun ω ω' h => by simp only [h]) (fun ω ω' h => by simp only [h])
  have hC : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o))) =
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (fun o => φ (A o)) (fun o => ψ (X o))) := by
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [exi_114, hφ, h1, h2]
    · simp only [exi_114, Prod.mk.injEq, hφ] at h ⊢
      obtain ⟨h1, h2⟩ := h
      rw [h2] at h1
      exact ⟨hb _ h1, h2⟩
  have key : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => φ (act (A o) (X o))) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => ψ (X o)) =
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => φ (A o)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => ψ (X o)) := by
    rw [← (independent_sum_and_orthogonality blo_104).1, ← (independent_sum_and_orthogonality hJ').1, hC]
  simp only [square_corner_bounds_map, exists_bounded_local_ideal_expansion, MetricCone.zero_box_add_1]
  rw [← MetricCone.smul_metric_cone_box, ← MetricCone.smul_metric_cone_box, key, dist_self]

end ExtendedRiemannHypothesis_1.FiniteIndexData.CountingMeasure
