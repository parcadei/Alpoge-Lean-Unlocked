module

public import P.ResidueBasisLiftsOfInjectiveMatrix_M65889
import P.PrimeDegreeBoundsMapCastIntMatrix_M64225

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace DenseRationalPlaceSystem
open HasComplexityBound
variable (A : DenseRationalPlaceSystem) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def subobject_measure_bound (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a₀ : Fin n → ℝ), (∀ j, U j ∈ A.arithmetic_bounds_of_common_scale) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ) (X : ℝ≥0∞) (y : ℝ),
      A.LogBoundInduction (ι ⊕ μ) (is_big_o_finset_sum S S') (Sum.elim 0 a') 0 X y →
      ∃ X' y', X ≤ X' ∧ y - B + A.weighted_subspace_sum U a₀ ≤ y' ∧
        A.LogBoundInduction (Fin n ⊕ μ) (is_big_o_finset_sum (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) S') (Sum.elim a₀ a') 0 X' y'

def submodule_scale_condition (S : A.M.Sub ι) (α s : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a : Fin n → ℝ) (X : ℝ≥0∞) (y : ℝ), (∀ j, U j ∈ A.arithmetic_bounds_of_common_scale) ∧
    A.LogBoundInduction (ι ⊕ Fin n) (is_big_o_finset_sum S (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U)) (Sum.elim (fun _ => α) a) 0 X y ∧
    (X = ∞ ∨ s ≤ X.toReal + y - A.weighted_subspace_sum U a)

variable {A}
private theorem degree_bound_iff {S : A.M.Sub ι} {B : ℝ} : A.subobject_measure_bound S B ↔ A.respects_degree_bound S B := by
  constructor
  · rintro ⟨n, U, a, hU, h⟩
    refine ⟨Fin n, inferInstance, U, a, hU, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc'⟩ := h S' a' X y hc
    exact ⟨X', y', hX, by linarith, hc'⟩
  · rintro ⟨ν, _, U, a, hU, h⟩
    let e := Fintype.equivFin ν
    refine ⟨_, U ∘ e.symm, a ∘ e.symm, fun j => hU _, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc'⟩ :=
      (h S' a').trans (ResidueBasisLifts.left (b := a ∘ e.symm) e (weighted_sum_reindex e U) fun i => by simp) X y hc
    exact ⟨X', y', hX, by rw [weighted_subspace_sum_reindex]; linarith, hc'⟩

private theorem weighted_sum_error_bound {S : A.M.Sub ι} {α s : ℝ} {U : μ → A.M.Sub Unit} {a : μ → ℝ} {X y}
    (hU : ∀ j, U j ∈ A.arithmetic_bounds_of_common_scale) (hc : A.LogBoundInduction (ι ⊕ μ) (is_big_o_finset_sum S (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U)) (Sum.elim (fun _ => α) a) 0 X y)
    (hs : X ≠ ∞ → s ≤ X.toReal + y - A.weighted_subspace_sum U a) : A.submodule_scale_condition S α s := by
  let e := Fintype.equivFin μ
  obtain ⟨X', y', hX, hy, hc'⟩ := ResidueBasisLifts.right (b := a ∘ e.symm) e (weighted_sum_reindex e U) (fun i => by simp) X y hc
  refine ⟨_, U ∘ e.symm, a ∘ e.symm, X', y', fun j => hU _, hc', or_iff_not_imp_left.2 fun hX' => ?_⟩
  have := hs (ne_top_of_le_ne_top hX' hX)
  have := ENNReal.toReal_mono hX' hX
  rw [weighted_subspace_sum_reindex]
  linarith

theorem generated_sublattice_has_witness {S : A.M.Sub ι} (h : A.GeneratedSublattice S) : ∃ B, A.subobject_measure_bound S B :=
  (exists_degree_bound_of_generated h).imp fun _ => degree_bound_iff.2
theorem subobject_measure_bound.le {S : A.M.Sub ι} {B : ℝ} (h : A.subobject_measure_bound S B) (n : ℕ) {s : ℝ}
    (hs : A.submodule_scale_condition (weighted_product_bound_2 n S) 0 s) : s ≤ n * B := by
  obtain ⟨m, V, c, X, y, hV, hc, hs⟩ := hs
  obtain ⟨hX, hle⟩ := ((degree_bound_iff.1 h).weighted_product_bound_2 n).bound hV hc
  exact (hs.resolve_left hX).trans hle
theorem matrix_index_ne_top (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.GeneratedSublattice S) : A.matrix_subspace_measure t S ≠ ∞ := by
  classical
  obtain ⟨B, hB⟩ := exists_degree_bound_of_generated (generated_sublattice_map_2 (cast_int_matrix ℚ (Matrix.fromRows t (1 : Matrix ι ι ℤ))) h)
  exact ne_top_of_le_ne_top hB.left_projection_measure_finite (graph_projection_measure t S)

variable {α s s' : ℝ}
theorem submodule_scale_condition.mono {S : A.M.Sub ι} (h : A.submodule_scale_condition S α s) (hs : s' ≤ s) : A.submodule_scale_condition S α s' := by
  obtain ⟨n, U, a, X, y, hU, hc, hX⟩ := h
  exact ⟨n, U, a, X, y, hU, hc, hX.imp id fun h => hs.trans h⟩
theorem submodule_scale_condition.exists_perm_iff_constant_on_classes {S : A.M.Sub ι} (h : A.submodule_scale_condition S α s) (e : ι ≃ κ) : A.submodule_scale_condition (exists_perm_iff_constant_on_classes e S) α s := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  refine ⟨n, U, a, X, y, hU, hc.exists_integral_reindexing (e.sumCongr (Equiv.refl _)) ?_ (by rintro (i | i) <;> rfl), hs⟩
  rw [reindex_direct_sum, reindex_refl_1]
theorem submodule_scale_condition.constant_weight_log_bound (S : A.M.Sub ι) (α : ℝ) : A.submodule_scale_condition S α (α * Fin_101.eta_100 S) := by
  obtain ⟨X, hc⟩ := LogBoundInduction.constant_weight_log_bound S α
  refine weighted_sum_error_bound (μ := Empty) (U := isEmptyElim) (a := 0) isEmptyElim (hc.exists_integral_reindexing (Equiv.sumEmpty ι Empty).symm
    (reindex_symm_of_eq reindex_sum_empty) fun _ => rfl) fun _ => ?_
  rw [weighted_subspace_sum_empty, sub_zero]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg
theorem submodule_scale_condition.exists_log_bound_of_flat {S : A.M.Sub (ι ⊕ κ)} (h' : A.submodule_scale_condition (flat S) α s') (h : A.submodule_scale_condition (height_bound_of_log_estimate S) α s) :
    A.submodule_scale_condition S α (s + s' + (A.matrix_subspace_measure (left_projection_matrix ι κ) S).toReal) := by
  obtain ⟨n', U', a', X', y', hU', hc', hs'⟩ := h'
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X'', hX, combined_constant_le⟩ := hc'.log_bound_induction_step hc
  have hα : Sum.elim (fun _ : ι => α) (fun _ : κ => α) = fun _ => α := Sum.elim_const_const α
  rw [← weighted_transform_derivative_congr, hα] at combined_constant_le
  refine weighted_sum_error_bound (Sum.forall.2 ⟨hU, hU'⟩) combined_constant_le fun hfin => ?_
  obtain ⟨h₁, h_loc_16121⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  obtain ⟨h_arg_9153, hτ⟩ := ENNReal.add_ne_top.1 h₁
  have hle := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h₁ h_loc_16121, ENNReal.toReal_add h_arg_9153 hτ] at hle
  have := hs.resolve_left h_loc_16121
  have := hs'.resolve_left h_arg_9153
  rw [weighted_subspace_sum_sum]
  linarith
theorem submodule_scale_condition.residue_basis_lifts_of_injective_matrix {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {β : ℝ}
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ α - β) (h : A.submodule_scale_condition (prime_degree_bounds_map_cast_int_matrix g S) β s) :
    A.submodule_scale_condition S α (s + (A.matrix_subspace_measure g S).toReal - integer_matrix_height g) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := hc.residue_basis_lifts_of_injective_matrix (a := fun _ => α) hg hab
  have combined_constant_le := hc'.exists_integral_reindexing (b := Sum.elim (fun _ => α) (Sum.elim (fun _ => β) a)) _ finset_sum_assoc
    (by rintro ((i | i) | i) <;> rfl)
  rw [← submodule_sum_bot, ← weighted_transform_derivative_congr] at combined_constant_le
  refine weighted_sum_error_bound (Sum.forall.2 ⟨fun _ => A.bottom_satisfies_arithmetic_bounds, hU⟩) combined_constant_le fun hfin => ?_
  obtain ⟨h_loc_16121, hτ⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  have hle := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h_loc_16121 hτ] at hle
  have := hs.resolve_left h_loc_16121
  rw [weighted_subspace_sum_sum, weighted_subspace_sum_bot]
  linarith
theorem submodule_scale_condition.scaled_box_comparison {S : A.M.Sub ι} {U : μ → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.arithmetic_bounds_of_common_scale)
    (h : A.submodule_scale_condition (is_big_o_finset_sum S (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U)) α s) : A.submodule_scale_condition S α (s - A.weighted_subspace_sum U fun _ => α) := by
  obtain ⟨n, V, a, X, y, hV, hc, hs⟩ := h
  have hc' := hc.exists_integral_reindexing (b := Sum.elim (fun _ => α) (Sum.elim (fun _ => α) a)) _ finset_sum_assoc
    (by rintro ((i | i) | i) <;> rfl)
  rw [← weighted_transform_derivative_congr] at hc'
  refine weighted_sum_error_bound (Sum.forall.2 ⟨hU, hV⟩) hc' fun hfin => ?_
  have := hs.resolve_left hfin
  rw [weighted_subspace_sum_sum]
  linarith

end DenseRationalPlaceSystem
end Ari_102
