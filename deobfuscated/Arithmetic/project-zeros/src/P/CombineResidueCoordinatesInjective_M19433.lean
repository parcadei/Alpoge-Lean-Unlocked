module

public import P.Eval2PderivSumSmulMap_M00513
public import P.NegMulErrorBound_M48366
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.ModularDistribution_5

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q q Q' q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (Q' α)] [∀ α, NeZero (q' α)]

private theorem comparison_congr {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ coordinate_values : Inv_100 w Γ} {y y' : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hξ : ∀ A, ξ.Y A = coordinate_values.Y A) (hy : ∀ X, y.Y X = y'.Y X) : Le act coordinate_values y' δ := by
  refine ⟨h.1, fun A X h_le_5470 => ?_⟩
  rw [← hξ, ← hξ, ← hy]
  exact h.2 A X h_le_5470

private theorem combine_residue_coordinates_injective {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Injective fun a : ∀ α, ZMod (Q α) => combine_residue_families_1 a d := by
  intro a a' h
  funext α
  have h' := congrFun h α
  simp only [combine_residue_families_1] at h'
  exact add_right_cancel h'

omit [DecidableEq Φ] [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] in
private theorem combine_residue_coordinates_prod (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) :
    Function.Bijective fun p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) =>
      (combine_residue_families_1 p.1 d.1, combine_residue_families_1 p.2 d.2) := by
  rw [← Finite.injective_iff_bijective]
  intro p p' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (combine_residue_coordinates_injective d.1 h.1) (combine_residue_coordinates_injective d.2 h.2)

private theorem restrict_prefix_le (i : ℕ) :
    Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (combine_residue_families_1 p.1 d.1, combine_residue_families_1 p.2 d.2))
      (square_corner_bounds_map 1 (fun a : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => restrict_residue_prefix i a.2) (exists_bounded_local_ideal_expansion : Inv_100 w _))
      (square_corner_bounds_map 1 (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => restrict_residue_prefix i d.2) (exists_bounded_local_ideal_expansion : Inv_100 w _)) 0 :=
  injective_action_transport combine_residue_coordinates_prod 1 _ _ (fun e x => combine_residue_families_1 x e) (fun e => combine_residue_coordinates_injective e)
    (fun _ _ => rfl)

private theorem scaled_projection_le (ρ₀ : ℝ≥0) :
    Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (combine_residue_families_1 p.1 d.1, combine_residue_families_1 p.2 d.2))
      (square_corner_bounds_map ρ₀ (fun a : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => a.2) (exists_bounded_local_ideal_expansion : Inv_100 w _))
      (square_corner_bounds_map ρ₀ (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => d.2) (exists_bounded_local_ideal_expansion : Inv_100 w _)) 0 :=
  injective_action_transport combine_residue_coordinates_prod ρ₀ _ _ (fun e x => combine_residue_families_1 x e) (fun e => combine_residue_coordinates_injective e)
    (fun _ _ => rfl)

private theorem exists_prefix_fold_family (L : List ℕ) :
    ∃ (ξ : Inv_100 w ((∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))))
      (y : Inv_100 w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))),
      (∀ A, ξ.Y A = (L.map fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (A o).2).foldr (· ⊞₂ ·) 0) ∧
      (∀ X, y.Y X = (L.map fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (X o).2).foldr (· ⊞₂ ·) 0) ∧
      Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (combine_residue_families_1 p.1 d.1, combine_residue_families_1 p.2 d.2)) ξ y 0 := by
  induction L with
  | nil =>
    refine ⟨exists_bounded_local_ideal_expansion, exists_bounded_local_ideal_expansion, fun _ => rfl, fun _ => rfl, combine_residue_coordinates_prod, fun A X _ => ?_⟩
    show dist ((0 : w.A.M.F) ⊞₂ 0) (0 ⊞₂ 0) ≤ 0
    rw [dist_self]
  | cons i L ih =>
    obtain ⟨ξ, y, hξ, hy, hle⟩ := ih
    refine ⟨add (square_corner_bounds_map 1 (fun a : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => restrict_residue_prefix i a.2) exists_bounded_local_ideal_expansion) ξ,
      add (square_corner_bounds_map 1 (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => restrict_residue_prefix i d.2) exists_bounded_local_ideal_expansion) y,
      fun A => ?_, fun X => ?_, ?_⟩
    · show ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • _) ⊞₂ ξ.Y A = _
      rw [hξ, zero_box_add_1, one_smul]
      rfl
    · show ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • _) ⊞₂ y.Y X = _
      rw [hy, zero_box_add_1, one_smul]
      rfl
    · have h := lintegral_le_of_exceptional_set (restrict_prefix_le (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q') i) hle
      rwa [add_zero] at h

theorem combine_residue_map_bound (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) :
    Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (combine_residue_families_1 p.1 d.1, combine_residue_families_1 p.2 d.2))
      (invariant_siegel_product (q' := Q') v ρ₀ (exists_bounded_local_ideal_expansion : Inv_100 w (∀ α, ZMod (Q α))))
      (invariant_siegel_product (q' := q') v ρ₀ (exists_bounded_local_ideal_expansion : Inv_100 w (∀ α, ZMod (q α)))) 0 := by
  obtain ⟨ξ, y, hξ, hy, hle⟩ := exists_prefix_fold_family (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q')
    (Finset.range r).toList
  have h := lintegral_le_of_exceptional_set hle (scaled_projection_le (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q') ρ₀)
  rw [add_zero] at h
  refine comparison_congr h (fun A => ?_) (fun X => ?_)
  · show ξ.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = (0 : w.A.M.F) ⊞₂ (_ ⊞₂ _)
    rw [hξ, zero_box_add_1, zero_box_add_1]
    rfl
  · show y.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = (0 : w.A.M.F) ⊞₂ (_ ⊞₂ _)
    rw [hy, zero_box_add_1, zero_box_add_1]
    rfl

end ExtendedRiemannHypothesis_1.complex_period_condition.ModularDistribution_5
