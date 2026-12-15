module

public import P.ResidueBasisLifts_M15178

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace DenseRationalPlaceSystem
open HasComplexityBound
variable {A : DenseRationalPlaceSystem} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

variable (A) in
def respects_degree_bound (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (U : ν → A.M.Sub Unit) (a₀ : ν → ℝ), (∀ j, U j ∈ A.arithmetic_bounds_of_common_scale) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
      A.ResidueBasisLifts (is_big_o_finset_sum S S') (Sum.elim 0 a') (is_big_o_finset_sum (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) S') (Sum.elim a₀ a') (A.weighted_subspace_sum U a₀ - B)

namespace respects_degree_bound
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {B B' : ℝ}

theorem con_101 {U : A.M.Sub Unit} (hU : U ∈ A.arithmetic_bounds_of_common_scale) : A.respects_degree_bound U (A.weighted_subspace_sum (fun _ : Unit => U) 0) := by
  refine ⟨Unit, inferInstance, fun _ => U, 0, fun _ => hU, fun S' a' => ?_⟩
  rw [submodule_sum_unit, sub_self]
  exact ResidueBasisLifts.exists_integral_reindexing (Equiv.refl _) reindex_refl_1 fun _ => rfl

theorem empty [IsEmpty ι] (S : A.M.Sub ι) : A.respects_degree_bound S 0 := by
  refine ⟨ι, inferInstance, isEmptyElim, 0, isEmptyElim, fun S' a' => ?_⟩
  rw [weighted_subspace_sum_empty, sub_self, sub_eq_of_is_empty (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum _) S]
  exact ResidueBasisLifts.exists_integral_reindexing (Equiv.refl _) reindex_refl_1 fun _ => rfl

theorem respects_degree_bound_of_sum_estimate (h : A.respects_degree_bound S B) (hT : ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
    A.ResidueBasisLifts (is_big_o_finset_sum T S') (Sum.elim 0 a') (is_big_o_finset_sum S S') (Sum.elim 0 a') 0) : A.respects_degree_bound T B := by
  obtain ⟨ν, _, U, a₀, hU, h⟩ := h
  exact ⟨ν, inferInstance, U, a₀, hU, fun S' a' => ((hT S' a').trans (h S' a')).mono (by simp)⟩

theorem exists_perm_iff_constant_on_classes (h : A.respects_degree_bound S B) (e : ι ≃ κ) : A.respects_degree_bound (exists_perm_iff_constant_on_classes e S) B :=
  h.respects_degree_bound_of_sum_estimate fun _ _ => ResidueBasisLifts.left e.symm (reindex_symm_of_eq rfl) fun _ => rfl

theorem flat {Q : A.M.Sub (ι ⊕ κ)} (h : A.respects_degree_bound Q B) : A.respects_degree_bound (flat Q) B := h.respects_degree_bound_of_sum_estimate fun _ _ => ResidueBasisLifts.flat Q

theorem height_bound_of_log_estimate {Q : A.M.Sub (ι ⊕ κ)} (h : A.respects_degree_bound Q B) : A.respects_degree_bound (height_bound_of_log_estimate Q) B := h.respects_degree_bound_of_sum_estimate fun _ _ => ResidueBasisLifts.height_bound_of_log_estimate Q

theorem is_big_o_finset_sum (h : A.respects_degree_bound S B) (h' : A.respects_degree_bound T B') : A.respects_degree_bound (is_big_o_finset_sum S T) (B + B') := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨ν', _, U', a', hU', h'⟩ := h'
  refine ⟨ν' ⊕ ν, inferInstance, Sum.elim U' U, Sum.elim a' a, Sum.forall.2 ⟨hU', hU⟩, fun V c => ?_⟩
  rw [weighted_transform_derivative_congr, weighted_subspace_sum_sum, ← Sum.elim_zero_zero]
  refine ((((ResidueBasisLifts.indep_pair_reassoc.trans (h _ _)).trans ResidueBasisLifts.swap).trans (h' _ _)).trans ResidueBasisLifts.weighted_sum_assoc).mono ?_
  linarith

theorem weighted_product_bound_2 (h : A.respects_degree_bound S B) (n : ℕ) : A.respects_degree_bound (weighted_product_bound_2 n S) (n * B) := by
  induction n with
  | zero => simpa using empty (DenseRationalPlaceSystem.weighted_product_bound_2 0 S)
  | succ n ih =>
    rw [← weighted_product_successor_recursion, Nat.cast_succ, add_mul, one_mul, add_comm _ B]
    exact (h.is_big_o_finset_sum ih).exists_perm_iff_constant_on_classes _

theorem prime_degree_bounds_map_cast_int_matrix (h : A.respects_degree_bound S B) {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) : ∃ B', A.respects_degree_bound (prime_degree_bounds_map_cast_int_matrix g S) B' := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : κ × ι => Real.log |(g p.1 p.2 : ℝ)|
  let U' : ν ⊕ κ → A.M.Sub Unit := Sum.elim U fun _ => ⊥
  let a' : ν ⊕ κ → ℝ := Sum.elim (fun j => a j + r) 0
  let d : ℝ := -integer_matrix_height g - r * Fin_101.eta_100 S + (A.weighted_subspace_sum U a - B) + r * Fin_101.eta_100 (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U)
  refine ⟨A.weighted_subspace_sum U' a' - d, ν ⊕ κ, inferInstance, U', a', Sum.forall.2 ⟨hU, fun _ => A.bottom_satisfies_arithmetic_bounds⟩,
    fun V c => ?_⟩
  have gate : A.ResidueBasisLifts (DenseRationalPlaceSystem.is_big_o_finset_sum (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix g S) V) (Sum.elim 0 c) (DenseRationalPlaceSystem.is_big_o_finset_sum S (DenseRationalPlaceSystem.is_big_o_finset_sum ⊥ V))
      (Sum.elim (fun _ => r) (Sum.elim 0 c)) (-integer_matrix_height g + 0) :=
    (ResidueBasisLifts.residue_basis_lifts_of_injective_matrix hg fun k i _ => by simpa using hr (k, i)).trans ResidueBasisLifts.indep_pair_reassoc
  have down : A.ResidueBasisLifts (DenseRationalPlaceSystem.is_big_o_finset_sum S (DenseRationalPlaceSystem.is_big_o_finset_sum (⊥ : A.M.Sub κ) V)) (Sum.elim (fun _ => r) (Sum.elim 0 c)) _
      (Sum.elim 0 (Sum.elim (fun _ => -r) fun j => c j - r)) _ :=
    ResidueBasisLifts.shift (-r) (by rintro (i | i | i) <;> simp [sub_eq_add_neg])
  have up : A.ResidueBasisLifts (DenseRationalPlaceSystem.is_big_o_finset_sum (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) (DenseRationalPlaceSystem.is_big_o_finset_sum (⊥ : A.M.Sub κ) V))
      (Sum.elim a (Sum.elim (fun _ => -r) fun j => c j - r)) _ (Sum.elim (fun j => a j + r) (Sum.elim 0 c)) _ :=
    ResidueBasisLifts.shift r (by rintro (i | i | i) <;> simp)
  rw [weighted_transform_derivative_congr, submodule_sum_bot]
  refine ((((gate.trans down).trans (h _ _)).trans up).trans ResidueBasisLifts.weighted_sum_assoc).mono (le_of_eq ?_)
  simp only [d, Fin_101.measure_sum_index_submodule]
  ring

theorem bound (h : A.respects_degree_bound S B) {V : μ → A.M.Sub Unit} (hV : ∀ j, V j ∈ A.arithmetic_bounds_of_common_scale) {c : μ → ℝ} {X y}
    (hc : A.LogBoundInduction (ι ⊕ μ) (DenseRationalPlaceSystem.is_big_o_finset_sum S (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum V)) (Sum.elim 0 c) 0 X y) :
    X ≠ ∞ ∧ X.toReal + y - A.weighted_subspace_sum V c ≤ B := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := h _ _ X y hc
  rw [← weighted_transform_derivative_congr] at hc'
  obtain ⟨hX', hle⟩ := hc'.evaluation_sum_bound (Sum.forall.2 ⟨hU, hV⟩)
  rw [weighted_subspace_sum_sum] at hle
  have := ENNReal.toReal_mono hX' hX
  exact ⟨ne_top_of_le_ne_top hX' hX, by linarith⟩

theorem left_projection_measure_finite {Q : A.M.Sub (ι ⊕ κ)} (h : A.respects_degree_bound Q B) : A.matrix_subspace_measure (left_projection_matrix ι κ) Q ≠ ∞ := by
  obtain ⟨X', h'⟩ := LogBoundInduction.constant_weight_log_bound (DenseRationalPlaceSystem.flat Q) 0
  obtain ⟨X, h₀⟩ := LogBoundInduction.constant_weight_log_bound (DenseRationalPlaceSystem.height_bound_of_log_estimate Q) 0
  obtain ⟨X'', hX, hc⟩ := h'.exists_log_bound_of_flat h₀
  rw [Sum.elim_zero_zero] at hc
  have hc' := hc.exists_integral_reindexing (T := DenseRationalPlaceSystem.is_big_o_finset_sum Q (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum (isEmptyElim : Empty → A.M.Sub Unit)))
    (b := Sum.elim 0 0) (Equiv.sumEmpty _ Empty).symm (reindex_symm_of_eq reindex_sum_empty) (by rintro (i | i) <;> rfl)
  exact ne_top_of_le_ne_top (h.bound isEmptyElim hc').1 ((le_add_self.trans le_self_add).trans hX)

end respects_degree_bound

theorem exists_degree_bound_of_generated {S : A.M.Sub ι} (h : A.GeneratedSublattice S) : ∃ B, A.respects_degree_bound S B := by
  refine generated_sublattice_induction_1 (P := fun ι _ S => ∃ B, A.respects_degree_bound S B) ?_ ?_ ?_ ?_ ?_ h
  · exact fun U hU => ⟨_, respects_degree_bound.con_101 hU⟩
  · rintro ι κ _ _ S S' - - ⟨B, h⟩ ⟨B', h'⟩
    exact ⟨_, h.is_big_o_finset_sum h'⟩
  · rintro ι κ _ _ e S - ⟨B, h⟩
    exact ⟨_, h.exists_perm_iff_constant_on_classes e⟩
  · rintro ι κ _ _ g S - hg ⟨B, h⟩
    exact h.prime_degree_bounds_map_cast_int_matrix hg
  · rintro ι κ _ _ S - ⟨B, h⟩
    exact ⟨⟨_, h.flat⟩, _, h.height_bound_of_log_estimate⟩

theorem graph_projection_measure [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrix_subspace_measure t S ≤ A.matrix_subspace_measure (left_projection_matrix κ ι) (prime_degree_bounds_map_cast_int_matrix (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S) := by
  refine ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right ?_ _
  have split : Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) *
      Matrix.fromRows t (1 : Matrix ι ι ℤ) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  have := local_matrix_error_mul_le ℓ (left_projection_matrix κ ι) (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S
  rwa [left_projection_mul_from_rows, matrix_defect_eq_zero_of_left_inverse ℓ split, add_zero] at this

end DenseRationalPlaceSystem
end Ari_102
