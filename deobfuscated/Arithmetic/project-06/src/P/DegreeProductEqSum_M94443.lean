import P.HasAnalyticBound_M12227

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform int_102.Sub

namespace degree_eq_neg_sum
variable (A : MaskedCoefficientBounds) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem degree_reindex (e : ι ≃ κ) {S : A.M.Sub ι} (hS : A.B.toNormalizedMeasureAction.GeneratedSublattice S) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) : A.dg.deg T = A.dg.deg S := by
  rw [← A.dg.reindex e S hS]
  have act : ∀ x : ι → A.M.W, arithmeticAction_1 A.M.W (reindexing_matrix A.F e) x = fun k => x (e.symm k) :=
    matrix_action_eq_reindex e.symm _ (fun k => by simp [reindexing_matrix]) fun k i hi => by
      simp only [reindexing_matrix, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  refine congrArg _ (ext_apply_of_mem fun x => (h x).trans ?_)
  constructor
  · exact fun hx => ⟨_, hx, by simp [act]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [act] using hy

theorem degree_eq_zero_of_empty [IsEmpty ι] (S : A.M.Sub ι) : A.dg.deg S = 0 := by
  have eq : ∀ S' : A.M.Sub ι, S' = ⊥ := fun S' => ext_apply_of_mem fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S'.1.zero_mem⟩
  have hS : A.B.toNormalizedMeasureAction.GeneratedSublattice S := eq S ▸ int_102.GeneratedSublattice.bot ι
  have h := A.dg.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (int_102.GeneratedSublattice.sum_index_submodule hS hS)
  rw [eq (int_102.Sub.map _ _), ← eq S, A.dg.sum_index_submodule S S hS hS] at h
  linarith

theorem degree_product_eq_sum (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.B.toNormalizedMeasureAction.GeneratedSublattice (S j)) →
    A.dg.deg (int_102.Sub.wei_100 S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι,
    (∀ j, A.B.toNormalizedMeasureAction.GeneratedSublattice (S j)) → A.dg.deg (int_102.Sub.wei_100 S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j))
    ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine degree_reindex A ((Equiv.refl ι).prodCongr e) (int_102.GeneratedSublattice.wei_100 fun j => hS (e j)) fun x => ?_
    rw [mem_weighted_product_iff, mem_weighted_product_iff]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (degree_eq_zero_of_empty A _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.B.toNormalizedMeasureAction.GeneratedSublattice (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← A.dg.sum_index_submodule _ _ (hS none) (int_102.GeneratedSublattice.wei_100 hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine degree_reindex A e (int_102.GeneratedSublattice.sum_index_submodule (hS none) (int_102.GeneratedSublattice.wei_100 hS')) fun x => ?_
    rw [mem_weighted_product_iff, mem_sum_index_submodule_iff, mem_weighted_product_iff, Option.forall]
    rfl

theorem sum_transform_degree {U : ι → A.M.Sub Unit} (h : ∀ j, A.B.toNormalizedMeasureAction.GeneratedSublattice (U j)) :
    A.dg.deg (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) = ∑ j, A.dg.deg (U j) := by
  rw [← degree_product_eq_sum A ι U h]
  refine degree_reindex A (Equiv.uniqueProd ι Unit) (int_102.GeneratedSublattice.wei_100 h) fun x => ?_
  rw [mem_weighted_product_iff, weighted_atlas_transform.mem_coordinate_product_iff]
  rfl

theorem derivation_of_differential_mem_span (y : A.M.F) {R : ℕ} (hy : is_bounded_integral_filtration y R) :
    A.D y = -∑ j ∈ Finset.range (2 * R), A.finrank_adjoin_le_card_of_galois_labels (y.step ((R : ℝ) - j)) := by
  rw [MaskedCoefficientBounds.D, hy.integral_step_eq_sum_1 A.finrank_adjoin_le_card_of_galois_labels A.degree_bound_of_coordinates_mem A.degree_top_1,
    PrimeMatrixMethods.sum_int_ioc_eq_sum_range_reverse R fun a => A.finrank_adjoin_le_card_of_galois_labels (y.step a)]

end degree_eq_neg_sum

open degree_eq_neg_sum in
theorem degree_eq_neg_sum_holds : degree_eq_neg_sum := by
  intro A k E
  rw [PrimeMatrixMethods.lam, sum_transform_degree A (U := fun i : PrimeMatrixMethods.ObservableFiltrationHypotheses E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [derivation_of_differential_mem_span A (E.z v) (E.int v), neg_neg, Finset.sum_range]
  rfl

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
