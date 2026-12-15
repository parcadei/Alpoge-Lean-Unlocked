module

public import P.RelToRealEqSub_M97063
public import P.ExistsUnitFactorizationAtSimpleRoot_M61388

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace MatrixExpression
variable {R : Type} [CommRing R] {A : Type}

theorem exists_specialized_evaluation {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (e : κ → MatrixExpression R A Unit)
    (B : MatrixExpression R A ρ) : ∃ E : MatrixExpression R A ρ, ∀ (M : int_102.{u} R) (U : A → M.Sub Unit),
      E.eval U = int_102.Sub.is_unit_of_specialized_block_matrix v (fun i => (e i).eval U) ⊔ B.eval U := by
  classical
  unfold int_102.Sub.is_unit_of_specialized_block_matrix
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact ⟨B, fun M U => by simp⟩
  | insert i s _ ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨((e i).sum_index_submodule E).map (fromCols (of fun j _ => v j i) 1) (row_condition_from_cols_identity _), fun M U => ?_⟩
    simp only [MatrixExpression.eval]
    rw [int_102.Sub.map_sum_index_from_cols, int_102.Sub.map_one_1, hE, Finset.sup_insert, sup_assoc]
    rfl
end MatrixExpression

namespace Closed_1
variable {T : Closed_1} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem subspace_family_condition.plane_interpolation_bound {s : Set (T.Sub ι)} (h : T.subspace_family_condition s S) (h' : T.subspace_family_condition s S') : S = S' :=
  le_antisymm (h'.2.2 S h.1 h.2.1) (h.2.2 S' h'.1 h'.2.1)

theorem rel_pow_ne_top (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) ≠ ∞ := by
  rw [← T.rel_sup_right_1]
  exact relation_ne_top_1 (transform_mem_of_mem_1 φ hS) (transform_mem_of_mem φ (T.mem_valuation_subring_of_is_integral_2 ι))

theorem tendsto_subobject_functional {α : Type} {l : Filter α} {A : α → T.Sub ι} (hS : S ∈ T.C ι) (le : ∀ t, S ≤ A t) {φ : ℝ}
    (h : T.toRelativeSubmoduleMeasure.SquareCornerBounds l A fun _ => T.exists_group_factorization φ S) : Tendsto (fun t => T.exists_monic_annihilator_of_commute (A t) φ) l (𝓝 (T.exists_monic_annihilator_of_commute S φ)) := by
  refine (ENNReal.tendsto_toReal (rel_pow_ne_top hS φ)).comp ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using Tendsto.add_const (T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι))) h) (fun t => T.rel_monotone_left (le t) _)
    fun t => (T.rel_triangle_1 _ (T.exists_group_factorization φ S) _).trans_eq ?_
  rw [exists_group_factorization, T.rel_sup_right_1]

theorem square_corner_bounds_specialization_1 {α : Type} {l : Filter α} (v : Matrix ι κ ℤ) {A : κ → α → T.Sub Unit} {B : κ → T.Sub Unit} {φ : ℝ}
    (h : ∀ i, T.toRelativeSubmoduleMeasure.SquareCornerBounds l (A i) fun _ => T.exists_group_factorization φ (B i)) :
    T.toRelativeSubmoduleMeasure.SquareCornerBounds l (fun t => int_102.Sub.is_unit_of_specialized_block_matrix v fun i => A i t) fun _ => T.exists_group_factorization φ (int_102.Sub.is_unit_of_specialized_block_matrix v B) := by
  refine RelativeSubmoduleMeasure.SquareCornerBounds.square_corner_bounds_sup fun i hi => .square_corner_bounds_of_tendsto_zero (h i) (.of_forall fun t => ?_)
  refine le_trans (T.rel_antitone_right_1 _ ?_) (T.rel_map_le (of fun j _ => v j i) _ _)
  rw [exists_group_factorization, int_102.Sub.subspace_correspondence_map_sup, ← map_end_pow_apply φ _ origin_mem_unit_cone_1]
  exact sup_le_sup (Finset.le_sup (f := fun i => int_102.Sub.homogeneous_gradient_estimate (fun j => v j i) (B i)) hi)
    ((transform_le_transform_iff φ (T.matrix_mem_1 _ _ origin_mem_unit_cone_1) origin_mem_unit_cone_1).2 (int_102.Sub.map_pow_le_pow_1 _ _))

theorem relative_weight_eq_difference (hS : S ∈ T.C ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.exists_monic_annihilator_of_commute (T.o.pow ι ⊓ S) φ = (T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι))).toReal - (T.rel S (T.o.pow ι)).toReal := by
  have le : T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι) ≤ T.o.pow ι := T.ackermann_iterate_bound φ hφ _ origin_mem_unit_cone_1
  have e := T.rel_add (inf_le_inf_left S le) (inf_le_left : S ⊓ T.o.pow ι ≤ S)
  have e' : T.rel (S ⊓ T.o.pow ι) (S ⊓ T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) = T.rel (T.o.pow ι ⊓ S) (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) := by
    rw [inf_comm S (T.o.pow ι)]
    exact T.rel_eq_of_inf_eq (by rw [← inf_assoc, inf_assoc _ S S, inf_idem])
  rw [T.rel_inf_right, T.rel_inf_right, e'] at e
  rw [e, ENNReal.toReal_add (relation_to_origin_finite hS) (rel_pow_ne_top ((T.C ι).inf_mem origin_mem_unit_cone_1 hS) φ), add_sub_cancel_left,
    exists_monic_annihilator_of_commute]
end Closed_1

end Ari_102
