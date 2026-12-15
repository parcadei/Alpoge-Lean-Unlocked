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
      A.ResidueBasisLifts (is_big_o_finset_sum S S') (Sum.elim 0 a') (is_big_o_finset_sum (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) S') (Sum.elim a₀ a')
        (A.weighted_subspace_sum U a₀ - B)

namespace respects_degree_bound
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {B B' : ℝ}

theorem con_101 {U : A.M.Sub Unit} (hU : U ∈ A.arithmetic_bounds_of_common_scale) :
    A.respects_degree_bound U (A.weighted_subspace_sum (fun _ : Unit => U) 0) :=
  ⟨Unit, inferInstance, fun _ => U, 0, fun _ => hU, fun _ _ => by
    rw [sub_self, HasComplexityBound.submodule_sum_unit]
    exact ResidueBasisLifts.exists_integral_reindexing (Equiv.refl _) HasComplexityBound.reindex_refl_1 fun _ => rfl⟩

theorem empty [IsEmpty ι] (S : A.M.Sub ι) : A.respects_degree_bound S 0 :=
  ⟨ι, inferInstance, fun _ => ⊥, 0, fun _ => A.bottom_satisfies_arithmetic_bounds, fun _ _ => by
    rw [weighted_subspace_sum_empty, sub_zero, HasComplexityBound.sub_eq_of_is_empty (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum _) S]
    exact ResidueBasisLifts.exists_integral_reindexing (Equiv.refl _) HasComplexityBound.reindex_refl_1 fun _ => rfl⟩

theorem respects_degree_bound_of_sum_estimate (h : A.respects_degree_bound S B) (hT : ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
    A.ResidueBasisLifts (is_big_o_finset_sum T S') (Sum.elim 0 a') (is_big_o_finset_sum S S') (Sum.elim 0 a') 0) : A.respects_degree_bound T B := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  exact ⟨ν, inferInstance, U, a₀, hU, fun S' a' =>
    ((hT S' a').trans (hL S' a')).mono (zero_add _).ge⟩

theorem exists_perm_iff_constant_on_classes (h : A.respects_degree_bound S B) (e : ι ≃ κ) : A.respects_degree_bound (exists_perm_iff_constant_on_classes e S) B :=
  h.respects_degree_bound_of_sum_estimate fun _ _ => ResidueBasisLifts.left e.symm (HasComplexityBound.reindex_symm_of_eq rfl) fun _ => rfl

theorem flat {Q : A.M.Sub (ι ⊕ κ)} (h : A.respects_degree_bound Q B) : A.respects_degree_bound (flat Q) B :=
  h.respects_degree_bound_of_sum_estimate fun _ _ => ResidueBasisLifts.flat Q

theorem height_bound_of_log_estimate {Q : A.M.Sub (ι ⊕ κ)} (h : A.respects_degree_bound Q B) : A.respects_degree_bound (height_bound_of_log_estimate Q) B :=
  h.respects_degree_bound_of_sum_estimate fun _ _ => ResidueBasisLifts.height_bound_of_log_estimate Q

theorem is_big_o_finset_sum (h : A.respects_degree_bound S B) (h' : A.respects_degree_bound T B') : A.respects_degree_bound (is_big_o_finset_sum S T) (B + B') := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨ν', _, U', h_loc_13222, hU', hL'⟩ := h'
  refine ⟨ν' ⊕ ν, inferInstance, Sum.elim U' U, Sum.elim h_loc_13222 a₀, ?_, fun S' a' => ?_⟩
  · rintro (j | j)
    exacts [hU' j, hU j]
  · rw [HasComplexityBound.weighted_transform_derivative_congr, weighted_subspace_sum_sum, ← Sum.elim_zero_zero]
    refine ((((ResidueBasisLifts.indep_pair_reassoc.trans (hL _ _)).trans ResidueBasisLifts.swap).trans (hL' _ _)).trans
      ResidueBasisLifts.weighted_sum_assoc).mono ?_
    linarith

theorem weighted_product_bound_2 (h : A.respects_degree_bound S B) (n : ℕ) : A.respects_degree_bound (weighted_product_bound_2 n S) (n * B) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact empty _
  | succ n ih =>
    rw [← HasComplexityBound.weighted_product_successor_recursion, Nat.cast_succ, add_one_mul, add_comm (_ * B)]
    exact (h.is_big_o_finset_sum ih).exists_perm_iff_constant_on_classes _

theorem prime_degree_bounds_map_cast_int_matrix (h : A.respects_degree_bound S B) {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ B', A.respects_degree_bound (prime_degree_bounds_map_cast_int_matrix g S) B' := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : κ × ι => Real.log |(g p.1 p.2 : ℝ)|
  refine ⟨A.weighted_subspace_sum (Sum.elim U fun _ : κ => ⊥) (Sum.elim (fun j => a₀ j + r) 0) -
      (-integer_matrix_height g - r * Fin_101.eta_100 S + (A.weighted_subspace_sum U a₀ - B) + r * Fin_101.eta_100 (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U)),
    ν ⊕ κ, inferInstance, Sum.elim U fun _ => ⊥, Sum.elim (fun j => a₀ j + r) 0, ?_,
    fun S' a' => ?_⟩
  · rintro (j | j)
    exacts [hU j, A.bottom_satisfies_arithmetic_bounds]
  rw [sub_sub_cancel, HasComplexityBound.weighted_transform_derivative_congr, HasComplexityBound.submodule_sum_bot]
  refine ((((((ResidueBasisLifts.residue_basis_lifts_of_injective_matrix (a := fun _ => r) hg fun k i _ => by simpa using hr (k, i)).trans
    ResidueBasisLifts.indep_pair_reassoc).trans
    (ResidueBasisLifts.shift (-r) (a' := Sum.elim 0 (Sum.elim (fun _ => -r) fun m => a' m - r)) ?_)).trans
    (hL _ _)).trans (ResidueBasisLifts.shift r ?_)).trans ResidueBasisLifts.weighted_sum_assoc).mono (le_of_eq ?_)
  iterate 2 rintro (_ | _ | _) <;> simp [sub_eq_add_neg]
  simp only [Fin_101.measure_sum_index_submodule]
  ring

theorem bound (h : A.respects_degree_bound S B) {V : μ → A.M.Sub Unit} (hV : ∀ j, V j ∈ A.arithmetic_bounds_of_common_scale) {c : μ → ℝ} {X y}
    (hc : A.LogBoundInduction (ι ⊕ μ) (DenseRationalPlaceSystem.is_big_o_finset_sum S (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum V)) (Sum.elim 0 c) 0 X y) :
    X ≠ ∞ ∧ X.toReal + y - A.weighted_subspace_sum V c ≤ B := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := hL (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum V) c X y hc
  rw [← HasComplexityBound.weighted_transform_derivative_congr] at hc'
  obtain ⟨eva_108, hle⟩ := hc'.evaluation_sum_bound (by rintro (j | j); exacts [hU j, hV j])
  rw [weighted_subspace_sum_sum] at hle
  have := ENNReal.toReal_mono eva_108 hX
  exact ⟨ne_top_of_le_ne_top eva_108 hX, by linarith⟩

theorem left_projection_measure_finite {Q : A.M.Sub (ι ⊕ κ)} (h : A.respects_degree_bound Q B) : A.matrix_subspace_measure (left_projection_matrix ι κ) Q ≠ ∞ := by
  obtain ⟨X₁, h₁⟩ := LogBoundInduction.constant_weight_log_bound (DenseRationalPlaceSystem.flat Q) 0
  obtain ⟨X₂, h₂⟩ := LogBoundInduction.constant_weight_log_bound (DenseRationalPlaceSystem.height_bound_of_log_estimate Q) 0
  obtain ⟨X, hX, hQ⟩ := h₁.exists_log_bound_of_flat h₂
  rw [Sum.elim_zero_zero] at hQ
  have hc := hQ.exists_integral_reindexing (Equiv.sumEmpty (ι ⊕ κ) Empty).symm
    (HasComplexityBound.reindex_symm_of_eq (HasComplexityBound.reindex_sum_empty (S := Q) (T := weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun _ : Empty => ⊥)))
    (b := Sum.elim 0 0) (by rintro (i | i) <;> rfl)
  exact ne_top_of_le_ne_top (h.bound (fun j : Empty => j.elim) hc).1
    ((le_add_self.trans le_self_add).trans hX)

end respects_degree_bound

theorem exists_degree_bound_of_generated {S : A.M.Sub ι} (h : A.GeneratedSublattice S) : ∃ B, A.respects_degree_bound S B :=
  generated_sublattice_induction_1 (P := fun _ _ S => ∃ B, A.respects_degree_bound S B) (fun _ hU => ⟨_, respects_degree_bound.con_101 hU⟩)
    (fun _ _ _ _ ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.is_big_o_finset_sum h'⟩) (fun e _ _ ⟨B, h⟩ => ⟨B, h.exists_perm_iff_constant_on_classes e⟩)
    (fun _ _ _ hg ⟨_, h⟩ => h.prime_degree_bounds_map_cast_int_matrix hg) (fun _ _ ⟨B, h⟩ => ⟨⟨B, h.flat⟩, ⟨B, h.height_bound_of_log_estimate⟩⟩) h

theorem graph_projection_measure [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrix_subspace_measure t S ≤ A.matrix_subspace_measure (left_projection_matrix κ ι) (prime_degree_bounds_map_cast_int_matrix (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S) := by
  have hs : Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) *
      Matrix.fromRows t (1 : Matrix ι ι ℤ) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  gcongr
  have := A.local_matrix_error_mul_le ℓ (left_projection_matrix κ ι) (Matrix.fromRows t 1) S
  rwa [HasComplexityBound.left_projection_mul_from_rows, A.matrix_defect_eq_zero_of_left_inverse ℓ hs, add_zero] at this

end DenseRationalPlaceSystem
end Ari_102
