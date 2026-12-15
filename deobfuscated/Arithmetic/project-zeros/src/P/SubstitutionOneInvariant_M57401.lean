module

public import P.LiftedCoordinateUpdate_M42605

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies

open ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies.FiniteResidues_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

section Carry
variable {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : endpoint_order_condition Pl h_arg_11590 σ)
  {M m : σ → ℕ}

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem substitution_one_invariant (a : ℕ) (c : Pl → ℤ) (b : Box M) (d : Box m) (π : Pl) :
    box_place_difference e a (single_variable_substitution e 1 c b) d π = box_place_difference e a b d π := by
  simp only [box_place_difference, lifted_coordinate_update]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem box_transform_invariant (a : ℕ) (b : Box M) (d : Box m) (π : Pl) :
    box_place_difference e a (e.transform_box b) (e.transform_box d) π = box_place_difference e a b d π := by
  simp [box_place_difference, endpoint_order_condition.transform_box, not_residue_index_up e π]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem abs_box_coefficient_le_one {a : ℕ} (ha : 1 ≤ a) (b : Box M) (d : Box m) (π : Pl) :
    |(box_place_difference e a b d π : ℝ)| ≤ 1 := by
  have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
  set x : ℤ := (((b (e.up π)).val : ℤ) - ((d (e.up π)).val : ℤ)) % (a : ℤ)
  set y : ℤ := (((d (e.up π)).val % a : ℕ) : ℤ)
  have hx0 : 0 ≤ x := Int.emod_nonneg _ ha0.ne'
  have hx1 : x < a := Int.emod_lt_of_pos _ ha0
  have hy0 : 0 ≤ y := Int.natCast_nonneg _
  have hy1 : y < a := by
    have := Nat.mod_lt ((d (e.up π)).val) (by omega : 0 < a)
    simp only [y]
    exact_mod_cast this
  have h0 : 0 ≤ (x + y) / (a : ℤ) := Int.ediv_nonneg (by omega) ha0.le
  have h1 : (x + y) / (a : ℤ) ≤ 1 := by
    rw [Int.ediv_le_iff_le_mul ha0]
    omega
  have : box_place_difference e a b d π = (x + y) / (a : ℤ) := rfl
  rw [this, abs_le]
  constructor
  · have : (0 : ℝ) ≤ (((x + y) / (a : ℤ) : ℤ) : ℝ) := by exact_mod_cast h0
    linarith
  · exact_mod_cast h1

def shifted_box_point (a : ℕ) (s : Finset Pl) (b : Box M) (d : Box m) : Box M :=
  single_variable_substitution e 1 (fun π => if π ∈ s then -box_place_difference e a b d π else 0) b

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem box_update_empty (a : ℕ) (b : Box M) (d : Box m) : shifted_box_point e a ∅ b d = b := by
  have : (fun π : Pl => if π ∈ (∅ : Finset Pl) then -box_place_difference e a b d π else 0) = 0 := by
    funext π
    simp
  rw [shifted_box_point, this, substitution_zero]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem box_update_insert (a : ℕ) {s : Finset Pl} {π : Pl} (hπ : π ∉ s) (b : Box M) (d : Box m) :
    shifted_box_point e a (insert π s) b d =
      box_translation e π (fun c => -box_place_difference e a c.1 c.2 π) (shifted_box_point e a s b d) d := by
  unfold box_translation shifted_box_point
  rw [substitution_add]
  congr 1
  funext π'
  simp only [Pi.add_apply, transform_box_substitution_one, box_transform_invariant, Finset.mem_insert]
  by_cases h : π' = π
  · subst h
    simp [hπ]
  · simp [h]

omit [Fintype σ] [DecidableEq σ] in
theorem box_substitution_singleton (a : ℕ) (b : Box M) (d : Box m) :
    shifted_box_point e a Finset.univ b d = single_variable_substitution e 1 (fun π => -box_place_difference e a b d π) b := by
  simp [shifted_box_point]

end Carry

section Loop
variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : endpoint_order_condition Pl h_arg_11590 σ) {M m : σ → ℕ} [∀ α, NeZero (M α)] [∀ α, NeZero (m α)]

theorem trace_bound_of_large_coordinates {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.InvariantPairApproximation sc (M α) (st' α)) (y₀ : Inv_100 w (Box m))
    {a : ℕ} (ha : 1 ≤ a) {A : characteristic_locus → Box M} {X : characteristic_locus → Box m} (h_le_5470 : siegel_uniformization_1 (exi_114 A X)) {δ₁ : ℝ}
    (hM : ∀ π, 4 ≤ M (e.lo π))
    (hδ : ∀ π, 50 * sc.e + 20 * exists_uniform_approximation_exponent (2 * (1 / (M (e.lo π) : ℝ)) + 2 * sc.τ) sc.T ≤ δ₁)
    (hH : H (exi_114 (fun o => e.transform_box (A o)) (fun o => e.transform_box (X o))) ≤ sc.G) (s : Finset Pl) :
    siegel_uniformization_1 (exi_114 (fun o => shifted_box_point e a s (A o) (X o)) X) ∧
      dist ((square_corner_bounds_map 1 e.transform_box (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100)).Y A ⊞₂ (square_corner_bounds_map 1 e.transform_box y₀).Y X)
        ((square_corner_bounds_map 1 e.transform_box (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100)).Y (fun o => shifted_box_point e a s (A o) (X o)) ⊞₂
          (square_corner_bounds_map 1 e.transform_box y₀).Y X) ≤ s.card * δ₁ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [box_update_empty, dist_self, Finset.card_empty, Nat.cast_zero, zero_mul, le_refl, and_true]
    exact h_le_5470
  | insert π s hπ ih =>
    obtain ⟨hu, hd⟩ := ih
    have heq : (fun o => shifted_box_point e a (insert π s) (A o) (X o)) =
        fun o => box_translation e π (fun c => -box_place_difference e a c.1 c.2 π) (shifted_box_point e a s (A o) (X o)) (X o) :=
      funext fun o => box_update_insert e a hπ (A o) (X o)
    rw [heq]
    refine ⟨coordinate_shift_family e hu π _, ?_⟩
    have height_linear_forms_le : (fun o => e.transform_box (shifted_box_point e a s (A o) (X o))) = fun o => e.transform_box (A o) :=
      funext fun o => transform_box_substitution_one e _ _
    have h_le_7456 : H (exi_114 (fun o => e.transform_box (shifted_box_point e a s (A o) (X o))) (fun o => e.transform_box (X o))) ≤ sc.G := by
      rw [height_linear_forms_le]
      exact hH
    have step := box_shift_uniform_bound e J' y₀ hu π (fun c => -box_place_difference e a c.1 c.2 π)
      (fun c => by push_cast; rw [abs_neg]; exact abs_box_coefficient_le_one e ha c.1 c.2 π) (hM π) h_le_7456
    rw [Finset.card_insert_of_notMem hπ]
    push_cast
    linarith [dist_triangle ((square_corner_bounds_map 1 e.transform_box (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100)).Y A ⊞₂ (square_corner_bounds_map 1 e.transform_box y₀).Y X)
      ((square_corner_bounds_map 1 e.transform_box (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100)).Y (fun o => shifted_box_point e a s (A o) (X o)) ⊞₂
          (square_corner_bounds_map 1 e.transform_box y₀).Y X)
      ((square_corner_bounds_map 1 e.transform_box (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100)).Y
          (fun o => box_translation e π (fun c => -box_place_difference e a c.1 c.2 π) (shifted_box_point e a s (A o) (X o)) (X o)) ⊞₂
          (square_corner_bounds_map 1 e.transform_box y₀).Y X), hδ π]

end Loop
end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies
