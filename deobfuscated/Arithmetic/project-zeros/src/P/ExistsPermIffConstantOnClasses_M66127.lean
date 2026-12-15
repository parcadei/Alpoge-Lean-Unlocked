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
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a : Fin n → ℝ) (X : ℝ≥0∞) (y : ℝ),
    (∀ j, U j ∈ A.arithmetic_bounds_of_common_scale) ∧
    A.LogBoundInduction (ι ⊕ Fin n) (is_big_o_finset_sum S (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U)) (Sum.elim (fun _ => α) a) 0 X y ∧
    (X = ∞ ∨ s ≤ X.toReal + y - A.weighted_subspace_sum U a)

variable {A}
private theorem degree_bound_iff {S : A.M.Sub ι} {B : ℝ} : A.subobject_measure_bound S B ↔ A.respects_degree_bound S B := by
  constructor
  · rintro ⟨n, U, a₀, hU, h⟩
    refine ⟨Fin n, inferInstance, U, a₀, hU, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc⟩ := h S' a' X y hc
    exact ⟨X', y', hX, by linarith, hc⟩
  · rintro ⟨ν, _, U, a₀, hU, h⟩
    let e := Fintype.equivFin ν
    refine ⟨_, U ∘ e.symm, a₀ ∘ e.symm, fun _ => hU _, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc⟩ := ((h S' a').trans (ResidueBasisLifts.left (b := a₀ ∘ e.symm) e
      (HasComplexityBound.weighted_sum_reindex e U) fun i => congrArg a₀ (e.symm_apply_apply i))) X y hc
    have := weighted_subspace_sum_reindex (A := A) e.symm U a₀
    exact ⟨X', y', hX, by linarith, hc⟩

private theorem weighted_sum_error_bound {S : A.M.Sub ι} {α s : ℝ} {U : μ → A.M.Sub Unit} {a : μ → ℝ} {X y}
    (hU : ∀ j, U j ∈ A.arithmetic_bounds_of_common_scale)
    (hc : A.LogBoundInduction (ι ⊕ μ) (is_big_o_finset_sum S (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U)) (Sum.elim (fun _ => α) a) 0 X y)
    (hs : X ≠ ∞ → s ≤ X.toReal + y - A.weighted_subspace_sum U a) : A.submodule_scale_condition S α s := by
  let e := Fintype.equivFin μ
  refine ⟨_, U ∘ e.symm, a ∘ e.symm, X, y, fun _ => hU _, hc.exists_integral_reindexing ((Equiv.refl ι).sumCongr e)
    (by rw [HasComplexityBound.reindex_direct_sum, HasComplexityBound.reindex_refl_1, HasComplexityBound.weighted_sum_reindex]) (by simp), ?_⟩
  rw [weighted_subspace_sum_reindex]
  exact (em (X = ∞)).imp_right hs

theorem generated_sublattice_has_witness {S : A.M.Sub ι} (h : A.GeneratedSublattice S) : ∃ B, A.subobject_measure_bound S B :=
  (exists_degree_bound_of_generated h).imp fun _ => degree_bound_iff.2

theorem subobject_measure_bound.le {S : A.M.Sub ι} {B : ℝ} (h : A.subobject_measure_bound S B) (n : ℕ) {s : ℝ}
    (hs : A.submodule_scale_condition (weighted_product_bound_2 n S) 0 s) : s ≤ n * B := by
  obtain ⟨m, U, a, X, y, hU, hc, hs⟩ := hs
  obtain ⟨hX, hb⟩ := ((degree_bound_iff.1 h).weighted_product_bound_2 n).bound hU hc
  exact hs.elim (absurd · hX) fun hs => by linarith

theorem matrix_index_ne_top (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.GeneratedSublattice S) : A.matrix_subspace_measure t S ≠ ∞ := by
  classical
  obtain ⟨B, hB⟩ := exists_degree_bound_of_generated h
  obtain ⟨B', hB'⟩ := hB.prime_degree_bounds_map_cast_int_matrix (g := Matrix.fromRows t 1) fun v w hvw => by
    have := congrArg (· ∘ Sum.inr) hvw
    simp only [Matrix.fromRows_mulVec, Sum.elim_comp_inr] at this
    convert this using 1 <;> exact (Matrix.one_mulVec _).symm
  exact ne_top_of_le_ne_top hB'.left_projection_measure_finite (graph_projection_measure t S)

variable {α s s' : ℝ}
theorem submodule_scale_condition.mono {S : A.M.Sub ι} (h : A.submodule_scale_condition S α s) (hs : s' ≤ s) :
    A.submodule_scale_condition S α s' := by
  obtain ⟨n, U, a, X, y, hU, hc, h⟩ := h
  exact ⟨n, U, a, X, y, hU, hc, h.imp_right hs.trans⟩

theorem submodule_scale_condition.exists_perm_iff_constant_on_classes {S : A.M.Sub ι} (h : A.submodule_scale_condition S α s) (e : ι ≃ κ) :
    A.submodule_scale_condition (exists_perm_iff_constant_on_classes e S) α s := by
  obtain ⟨n, U, a, X, y, hU, hc, h⟩ := h
  exact ⟨n, U, a, X, y, hU, hc.exists_integral_reindexing (e.sumCongr (Equiv.refl _))
    (by rw [HasComplexityBound.reindex_direct_sum, HasComplexityBound.reindex_refl_1]) (by simp), h⟩

theorem submodule_scale_condition.constant_weight_log_bound (S : A.M.Sub ι) (α : ℝ) : A.submodule_scale_condition S α (α * Fin_101.eta_100 S) := by
  obtain ⟨X, hc⟩ := LogBoundInduction.constant_weight_log_bound S α
  refine ⟨0, Fin.elim0, Fin.elim0, X, _, fun j => j.elim0, hc.exists_integral_reindexing
    (Equiv.sumEmpty ι (Fin 0)).symm (HasComplexityBound.reindex_symm_of_eq HasComplexityBound.reindex_sum_empty) fun _ => rfl, .inr ?_⟩
  rw [weighted_subspace_sum_empty]
  linarith [ENNReal.toReal_nonneg (a := X)]

theorem submodule_scale_condition.exists_log_bound_of_flat {S : A.M.Sub (ι ⊕ κ)} (h' : A.submodule_scale_condition (flat S) α s')
    (h : A.submodule_scale_condition (height_bound_of_log_estimate S) α s) :
    A.submodule_scale_condition S α (s + s' + (A.matrix_subspace_measure (left_projection_matrix ι κ) S).toReal) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨n', U', a', X', y', hU', hc', hs'⟩ := h'
  obtain ⟨X'', hX, combined_constant_le⟩ := LogBoundInduction.log_bound_induction_step hc' hc
  rw [← HasComplexityBound.weighted_transform_derivative_congr, Sum.elim_lam_const_lam_const] at combined_constant_le
  refine weighted_sum_error_bound (U := Sum.elim U U') (a := Sum.elim a a') (Sum.forall.2 ⟨hU, hU'⟩) combined_constant_le
    fun hfin => ?_
  obtain ⟨h12, h0⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 h12
  have := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h12 h0, ENNReal.toReal_add h1 h2] at this
  rw [weighted_subspace_sum_sum]
  linarith [hs.resolve_left h0, hs'.resolve_left h1]

theorem submodule_scale_condition.residue_basis_lifts_of_injective_matrix {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι}
    {β : ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ α - β)
    (h : A.submodule_scale_condition (prime_degree_bounds_map_cast_int_matrix g S) β s) :
    A.submodule_scale_condition S α (s + (A.matrix_subspace_measure g S).toReal - integer_matrix_height g) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := LogBoundInduction.residue_basis_lifts_of_injective_matrix (a := fun _ => α) (b := fun _ => β) hg hab hc
  refine weighted_sum_error_bound (U := Sum.elim (fun _ : κ => ⊥) U) (a := Sum.elim (fun _ => β) a)
    (Sum.forall.2 ⟨fun _ => A.bottom_satisfies_arithmetic_bounds, hU⟩) (hc'.exists_integral_reindexing (Equiv.sumAssoc ι κ (Fin n))
      (by rw [HasComplexityBound.finset_sum_assoc, HasComplexityBound.weighted_transform_derivative_congr, HasComplexityBound.submodule_sum_bot]) (by simp))
    fun hfin => ?_
  obtain ⟨h0, h1⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  have := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h0 h1] at this
  rw [weighted_subspace_sum_sum, weighted_subspace_sum_bot]
  linarith [hs.resolve_left h0]

theorem submodule_scale_condition.scaled_box_comparison {S : A.M.Sub ι} {U : μ → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.arithmetic_bounds_of_common_scale)
    (h : A.submodule_scale_condition (is_big_o_finset_sum S (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U)) α s) :
    A.submodule_scale_condition S α (s - A.weighted_subspace_sum U fun _ => α) := by
  obtain ⟨n, V, a, X, y, hV, hc, hs⟩ := h
  refine weighted_sum_error_bound (U := Sum.elim U V) (a := Sum.elim (fun _ => α) a) (Sum.forall.2 ⟨hU, hV⟩)
    (hc.exists_integral_reindexing (Equiv.sumAssoc ι μ (Fin n)) (by rw [HasComplexityBound.finset_sum_assoc, HasComplexityBound.weighted_transform_derivative_congr])
      (by simp)) fun hfin => ?_
  rw [weighted_subspace_sum_sum]
  linarith [hs.resolve_left hfin]

end DenseRationalPlaceSystem
end Ari_102
