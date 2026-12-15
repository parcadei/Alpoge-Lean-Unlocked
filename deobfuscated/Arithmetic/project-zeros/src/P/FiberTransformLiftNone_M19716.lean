module
public import P.SumEqZeroOfMomentsEqZero_M24467

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.MatrixMeasure_11

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

variable {Φ : Type} {κ m k : ℕ}

private theorem fiber_transform_add (v : marked_geometric_fiber) (Z Z' : Fin (m + 1) → ℤ) : fiber_transform v (Z + Z') = fiber_transform v Z + fiber_transform v Z' := by
  cases v with
  | none => rfl
  | some s => exact Matrix.mulVec_add (scalar_step_matrix m s) Z Z'

private theorem fiber_transform_sub (v : marked_geometric_fiber) (Z Z' : Fin (m + 1) → ℤ) : fiber_transform v (Z - Z') = fiber_transform v Z - fiber_transform v Z' := by
  cases v with
  | none => rfl
  | some s => exact Matrix.mulVec_sub (scalar_step_matrix m s) Z Z'

private theorem fiber_transform_smul (v : marked_geometric_fiber) (c : ℤ) (Z : Fin (m + 1) → ℤ) : fiber_transform v (c • Z) = c • fiber_transform v Z := by
  cases v with
  | none => rfl
  | some s => exact Matrix.mulVec_smul (scalar_step_matrix m s) c Z

theorem restrict_initial_add (v : marked_geometric_fiber) (i : ℕ) (x y : Φ × Fin (m + 1) → ℤ) :
    restrict_initial_coordinates v i (x + y) = restrict_initial_coordinates v i x + restrict_initial_coordinates v i y := by
  funext p
  exact congrFun (fiber_transform_add v (fun l => x (p.1, l)) (fun l => y (p.1, l))) p.2

theorem restrict_initial_sub (v : marked_geometric_fiber) (i : ℕ) (x y : Φ × Fin (m + 1) → ℤ) :
    restrict_initial_coordinates v i (x - y) = restrict_initial_coordinates v i x - restrict_initial_coordinates v i y := by
  funext p
  exact congrFun (fiber_transform_sub v (fun l => x (p.1, l)) (fun l => y (p.1, l))) p.2

theorem restrict_initial_coordinates_smul (v : marked_geometric_fiber) (i : ℕ) (c : ℤ) (x : Φ × Fin (m + 1) → ℤ) :
    restrict_initial_coordinates v i (c • x) = c • restrict_initial_coordinates v i x := by
  funext p
  exact congrFun (fiber_transform_smul v c (fun l => x (p.1, l))) p.2

private theorem fiber_transform_lift_weight (s : ℤ) (global_bound_of_local_estimates_1 : k ≤ m) (D : NormalizedWeightCoordinates κ k → ℤ) (φ : Fin κ) (l : Fin (m + 1))
    (hl : (l : ℕ) ≤ k) :
    fiber_transform (some s) (fun j => lift_weight_function (m := m) k D (φ, j)) l =
      fiber_transform (some s) (fun j => D (φ, j)) ⟨l, Nat.lt_succ_of_le hl⟩ := by
  set g : ℕ → ℤ := fun j => if h : j ≤ k then ((j.choose l : ℕ) : ℤ) * s ^ (j - l) * D (φ, ⟨j, Nat.lt_succ_of_le h⟩)
    else 0 with hg
  have h1 : fiber_transform (some s) (fun j => lift_weight_function (m := m) k D (φ, j)) l = ∑ j : Fin (m + 1), g j := by
    simp only [fiber_transform, exists_unique_power_series_lift, Matrix.mulVec, dotProduct, scalar_step_matrix, lift_weight_function, hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have h2 : fiber_transform (some s) (fun j => D (φ, j)) ⟨l, Nat.lt_succ_of_le hl⟩ = ∑ j : Fin (k + 1), g j := by
    simp only [fiber_transform, exists_unique_power_series_lift, Matrix.mulVec, dotProduct, scalar_step_matrix, hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.lt_succ_iff.mp j.2, ↓reduceDIte]
  rw [h1, h2, Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
  simp only [Finset.mem_range] at hj
  have hjk : ¬ j ≤ k := by omega
  simp only [hg, hjk, ↓reduceDIte]

theorem restrict_lift_some (s : ℤ) {i : ℕ} (hi : i ≤ k) (global_bound_of_local_estimates_1 : k ≤ m) {D D' : NormalizedWeightCoordinates κ k → ℤ}
    (h : restrict_initial_coordinates (some s) i D = restrict_initial_coordinates (some s) i D') :
    restrict_initial_coordinates (some s) i (lift_weight_function (m := m) k D) = restrict_initial_coordinates (some s) i (lift_weight_function (m := m) k D') := by
  funext p
  have hl : ((p.2 : Fin (m + 1)) : ℕ) ≤ k := le_trans p.2.2 hi
  have e := congrFun h (p.1, ⟨⟨p.2, Nat.lt_succ_of_le hl⟩, p.2.2⟩)
  simp only [restrict_initial_coordinates] at e ⊢
  rw [fiber_transform_lift_weight s global_bound_of_local_estimates_1 D p.1 p.2 hl, fiber_transform_lift_weight s global_bound_of_local_estimates_1 D' p.1 p.2 hl]
  exact e

private theorem fiber_transform_lift_none (D : NormalizedWeightCoordinates κ k → ℤ) (φ : Fin κ) (l : Fin (m + 1)) :
    fiber_transform none (fun j => lift_weight_function (m := m) k D (φ, j)) l =
      if h : m - (l : ℕ) ≤ k then D (φ, ⟨m - l, Nat.lt_succ_of_le h⟩) else 0 := by
  simp only [fiber_transform, Function.comp, lift_weight_function, Fin.val_rev]
  split_ifs with h1 h2 h2
  · congr 3; omega
  · omega
  · omega
  · rfl

theorem restrict_lift_none {i : ℕ} (hi : i + k < m) (D : NormalizedWeightCoordinates κ k → ℤ) :
    restrict_initial_coordinates none i (lift_weight_function (m := m) k D) = 0 := by
  funext p
  have hl := p.2.2
  simp only [restrict_initial_coordinates, Pi.zero_apply]
  have hk : ¬ m - ((p.2 : Fin (m + 1)) : ℕ) ≤ k := by omega
  rw [fiber_transform_lift_none]
  simp only [hk, ↓reduceDIte]

theorem restrict_lift_none_of_le {i : ℕ} (hi : m ≤ i + k) (global_bound_of_local_estimates_1 : k ≤ m) {D D' : NormalizedWeightCoordinates κ k → ℤ}
    (h : restrict_initial_coordinates none (i + k - m) D = restrict_initial_coordinates none (i + k - m) D') :
    restrict_initial_coordinates none i (lift_weight_function (m := m) k D) = restrict_initial_coordinates none i (lift_weight_function (m := m) k D') := by
  funext p
  have hl := p.2.2
  have hlm := p.2.1.2
  simp only [restrict_initial_coordinates]
  rw [fiber_transform_lift_none, fiber_transform_lift_none]
  by_cases hk : m - ((p.2 : Fin (m + 1)) : ℕ) ≤ k
  · simp only [hk, ↓reduceDIte]
    have e := congrFun h (p.1, ⟨⟨(p.2 : ℕ) - (m - k), by omega⟩, by simp only; omega⟩)
    simp only [restrict_initial_coordinates, fiber_transform, Function.comp, Fin.rev] at e
    have hidx : k - ((p.2 : ℕ) - (m - k)) = m - (p.2 : ℕ) := by omega
    convert e using 3 <;> simp [hidx]
  · simp only [hk, ↓reduceDIte]

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.MatrixMeasure_11
