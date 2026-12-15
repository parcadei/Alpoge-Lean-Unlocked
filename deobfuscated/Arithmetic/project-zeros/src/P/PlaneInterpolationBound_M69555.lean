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
  suffices h : ∀ s : Finset κ, ∃ E : MatrixExpression R A ρ, ∀ (M : int_102.{u} R) (U : A → M.Sub Unit),
      E.eval U = (s.sup fun i => int_102.Sub.homogeneous_gradient_estimate (fun j => v j i) ((e i).eval U)) ⊔ B.eval U from h Finset.univ
  exact fun s => Finset.induction_on s ⟨B, fun M U => by simp⟩ fun i s _ ⟨E, hE⟩ =>
    ⟨.map (Matrix.fromCols (Matrix.of fun j (_ : Unit) => v j i) 1) (row_condition_from_cols_identity _)
        (.sum_index_submodule (e i) E),
      fun M U => by
        rw [MatrixExpression.eval, MatrixExpression.eval, int_102.Sub.map_sum_index_from_cols, int_102.Sub.map_one_1, hE, Finset.sup_insert,
          ← sup_assoc]
        rfl⟩
end MatrixExpression

namespace Closed_1
variable {T : Closed_1} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem subspace_family_condition.plane_interpolation_bound {s : Set (T.Sub ι)} (h : T.subspace_family_condition s S) (h' : T.subspace_family_condition s S') : S = S' :=
  le_antisymm (h'.2.2 S h.1 h.2.1) (h.2.2 S' h'.1 h'.2.1)

theorem rel_pow_ne_top (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) ≠ ∞ := by
  rw [← T.rel_sup_right_1]
  exact relation_ne_top_1 (T.matrix_mem φ S hS) (transform_mem_of_mem φ (T.mem_valuation_subring_of_is_integral_2 ι))

theorem tendsto_subobject_functional {α : Type} {l : Filter α} {A : α → T.Sub ι} (hS : S ∈ T.C ι) (le : ∀ t, S ≤ A t) {φ : ℝ}
    (h : T.toRelativeSubmoduleMeasure.SquareCornerBounds l A fun _ => T.exists_group_factorization φ S) : Tendsto (fun t => T.exists_monic_annihilator_of_commute (A t) φ) l (𝓝 (T.exists_monic_annihilator_of_commute S φ)) := by
  refine (ENNReal.tendsto_toReal (rel_pow_ne_top hS φ)).comp (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using (tendsto_const_nhds (x := T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)))).add h)
    (fun t => T.rel_monotone_left (le t) _) fun t => (T.rel_triangle_1 _ (T.exists_group_factorization φ S) _).trans ?_)
  rw [exists_group_factorization, T.rel_sup_right_1, add_comm]

theorem square_corner_bounds_specialization_1 {α : Type} {l : Filter α} (v : Matrix ι κ ℤ) {A : κ → α → T.Sub Unit} {B : κ → T.Sub Unit} {φ : ℝ}
    (h : ∀ i, T.toRelativeSubmoduleMeasure.SquareCornerBounds l (A i) fun _ => T.exists_group_factorization φ (B i)) :
    T.toRelativeSubmoduleMeasure.SquareCornerBounds l (fun t => int_102.Sub.is_unit_of_specialized_block_matrix v fun i => A i t) fun _ => T.exists_group_factorization φ (int_102.Sub.is_unit_of_specialized_block_matrix v B) := by
  refine RelativeSubmoduleMeasure.SquareCornerBounds.square_corner_bounds_sup (s := Finset.univ)
    (F := fun i t => int_102.Sub.homogeneous_gradient_estimate (fun j => v j i) (A i t)) fun i _ => ?_
  refine (RelativeSubmoduleMeasure.SquareCornerBounds.square_corner_bounds_of_tendsto_zero (A := fun t => int_102.Sub.homogeneous_gradient_estimate (fun j => v j i) (A i t))
    (B := fun _ => int_102.Sub.homogeneous_gradient_estimate (fun j => v j i) (T.exists_group_factorization φ (B i))) (h i) (.of_forall fun t =>
      (T.relation_map_eq_join_kernel _ _ _).le.trans (T.rel_antitone_right_1 _ le_sup_left))).mono
    (.of_forall fun _ => le_rfl) (.of_forall fun _ => ?_)
  show int_102.Sub.homogeneous_gradient_estimate (fun j => v j i) (B i ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow Unit)) ≤ int_102.Sub.is_unit_of_specialized_block_matrix v B ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)
  rw [pow_unit_1, transform_pow φ (by simpa only [pow_unit_1] using (origin_mem_unit_cone_1 : T.o.pow Unit ∈ T.C Unit))]
  refine (int_102.Sub.subspace_correspondence_map_sup _ _ _).le.trans (sup_le_sup
    (Finset.le_sup (f := fun i => int_102.Sub.homogeneous_gradient_estimate (fun j => v j i) (B i)) (Finset.mem_univ i)) ?_)
  refine int_102.Sub.le_iff_pointwise.2 fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := int_102.Sub.mem_scalar_family_iff.1 hx
  exact int_102.Sub.aeval_mem_submodule_pow.2 fun k => (T.exists_uniform_valuation_bound_of_is_algebraic φ T.o).1.smul_mem (v k i) hw

theorem relative_weight_eq_difference (hS : S ∈ T.C ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.exists_monic_annihilator_of_commute (T.o.pow ι ⊓ S) φ = (T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι))).toReal - (T.rel S (T.o.pow ι)).toReal := by
  set O := T.o.pow ι
  have hP : T.exists_uniform_valuation_bound_of_is_algebraic φ O ≤ O := T.ackermann_iterate_bound φ hφ _ origin_mem_unit_cone_1
  have hc : S ⊓ O ⊓ (S ⊓ T.exists_uniform_valuation_bound_of_is_algebraic φ O) = S ⊓ O ⊓ T.exists_uniform_valuation_bound_of_is_algebraic φ O := by simp only [inf_assoc, inf_left_comm, inf_left_idem]
  have split : T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ O) = T.rel S O + T.rel (O ⊓ S) (T.exists_uniform_valuation_bound_of_is_algebraic φ O) := by
    rw [← T.rel_inf_right S (T.exists_uniform_valuation_bound_of_is_algebraic φ O), T.rel_add (inf_le_inf_left S hP) inf_le_left, T.rel_inf_right,
      inf_comm O S, T.rel_eq_of_inf_eq hc]
  rw [exists_monic_annihilator_of_commute, split, ENNReal.toReal_add (relation_to_origin_finite hS) (rel_pow_ne_top ((T.C ι).inf_mem origin_mem_unit_cone_1 hS) φ)]
  ring
end Closed_1

end Ari_102
