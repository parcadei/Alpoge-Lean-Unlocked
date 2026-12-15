module
public import P.SquareCornerBounds_M08298

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteIndexData.FiniteIndexFibers

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

private theorem uniformization_of_bijective_action {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) {A : characteristic_locus → Γ}
    {X : characteristic_locus → Δ} (h : siegel_uniformization_1 fun o => (A o, X o)) : siegel_uniformization_1 fun o => (act (A o) (X o), X o) := by
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hb d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  exact siegel_uniformization_1.comp h (uniform_fibers_of_equiv (Equiv.ofBijective _ hg))

private theorem family_add_interchange {A : characteristic_locus → Γ} {X : characteristic_locus → Δ} (h : siegel_uniformization_1 fun o => (A o, X o)) (ξ coordinate_values : Inv_100 w Γ)
    (y y' : Inv_100 w Δ) :
    (ξ.Y A ⊞₂ coordinate_values.Y A) ⊞₂ (y.Y X ⊞₂ y'.Y X) = (ξ.Y A ⊞₂ y.Y X) ⊞₂ (coordinate_values.Y A ⊞₂ y'.Y X) := by
  obtain ⟨hA, hX, hi⟩ := uniform_pair_iff.1 h
  have hm : (ξ.Y A ⊞₂ coordinate_values.Y A).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.filtration_sum_projection, ξ.mean A hA, coordinate_values.mean A hA, add_zero]
  exact ((polar_cone_of_indep (W := w.A.toNormalizedMeasureAction) hi (mem_polar_cone_of_action_eq_zero (ξ.mean A hA)) (mem_polar_cone_of_action_eq_zero (coordinate_values.mean A hA))
    (mem_polar_cone_of_action_eq_zero hm) (ξ.fix A hA) (coordinate_values.fix A hA) (y.fix X hX) (y'.fix X hX)).2.2).symm

private theorem family_add_assoc {A : characteristic_locus → Γ} {X : characteristic_locus → Δ} (h : siegel_uniformization_1 fun o => (A o, X o)) (ξ : Inv_100 w Γ)
    (y p : Inv_100 w Δ) : ξ.Y A ⊞₂ (y.Y X ⊞₂ p.Y X) = (ξ.Y A ⊞₂ y.Y X) ⊞₂ p.Y X := by
  obtain ⟨hA, hX, hi⟩ := uniform_pair_iff.1 h
  exact (indep_dist_and_assoc (W := w.A.toNormalizedMeasureAction) hi (mem_polar_cone_of_action_eq_zero (ξ.mean A hA)) (ξ.fix A hA) (y.fix X hX)
    (p.fix X hX)).2

theorem lintegral_le_of_exceptional_set {act : Γ → Δ → Γ} {ξ coordinate_values : Inv_100 w Γ} {y y' : Inv_100 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ)
    (h' : Le act coordinate_values y' δ') : Le act (add ξ coordinate_values) (add y y') (δ + δ') := by
  refine ⟨h.1, fun A X h_le_5470 => ?_⟩
  have h_loc_16997 := uniformization_of_bijective_action h.1 h_le_5470
  show dist ((ξ.Y A ⊞₂ coordinate_values.Y A) ⊞₂ (y.Y X ⊞₂ y'.Y X))
    ((ξ.Y (fun o => act (A o) (X o)) ⊞₂ coordinate_values.Y (fun o => act (A o) (X o))) ⊞₂ (y.Y X ⊞₂ y'.Y X)) ≤ δ + δ'
  rw [family_add_interchange h_le_5470, family_add_interchange h_loc_16997]
  exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add (h.2 A X h_le_5470) (h'.2 A X h_le_5470))

theorem le_add_right_1 {act : Γ → Δ → Γ} {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (p : Inv_100 w Δ) : Le act ξ (add y p) δ := by
  refine ⟨h.1, fun A X h_le_5470 => ?_⟩
  have h_loc_16997 := uniformization_of_bijective_action h.1 h_le_5470
  show dist (ξ.Y A ⊞₂ (y.Y X ⊞₂ p.Y X)) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ (y.Y X ⊞₂ p.Y X)) ≤ δ
  rw [family_add_assoc h_le_5470, family_add_assoc h_loc_16997]
  have h1 := dist_translate_scaled_sum (ξ.Y A ⊞₂ y.Y X) (p.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) (p.Y X)
  rw [dist_self, add_zero] at h1
  exact h1.trans (h.2 A X h_le_5470)

end ExtendedRiemannHypothesis_1.FiniteIndexData.FiniteIndexFibers
