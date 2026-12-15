module
public import P.BasisCardPos_M08997
import P.ExistsBoundedLocalIdealExpansion_M19127
import P.ArithmeticCompatibilityOfThreeComparis_M54693

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field
open Ari_102
namespace GaloisInvariants_1

section Lattice
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem permutation_matrix_action {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β) (x : α → M.W) :
    arithmeticAction_1 M.W (reindexing_matrix K e) x = x ∘ e.symm := by
  funext k
  rw [binary_map_apply_eq_sum, Finset.sum_eq_single (e.symm k)]
  · simp [reindexing_matrix]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [reindexing_matrix, this]
  · simp

theorem coordinate_sum_map_reindex {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β) (U : β → M.Sub Unit) :
    (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum (U ∘ e)).map (reindexing_matrix K e) = weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U := by
  ext y
  rw [int_102.Sub.variable_pow_eq_sum_iff_map, weighted_atlas_transform.mem_coordinate_product_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    rw [weighted_atlas_transform.mem_coordinate_product_iff] at hx
    have := hx (e.symm j)
    simpa [permutation_matrix_action] using this
  · intro hy
    refine ⟨y ∘ e, ?_, ?_⟩
    · rw [weighted_atlas_transform.mem_coordinate_product_iff]
      intro a
      simpa using hy (e a)
    · rw [permutation_matrix_action]
      funext k
      simp

theorem coordinate_sum_sum_type {α β : Type} [Fintype α] [Fintype β] (U : α → M.Sub Unit) (V : β → M.Sub Unit) :
    weighted_atlas_transform.deriv_eq_sum_of_weighted_sum (Sum.elim U V) = (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U).sum_index_submodule (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum V) := by
  ext x
  rw [weighted_atlas_transform.mem_coordinate_product_iff, int_102.Sub.mem_sum_index_submodule_iff, weighted_atlas_transform.mem_coordinate_product_iff, weighted_atlas_transform.mem_coordinate_product_iff]
  constructor
  · intro h
    exact ⟨fun a => h (.inl a), fun b => h (.inr b)⟩
  · rintro ⟨h, h'⟩ (a | b)
    · exact h a
    · exact h' b

theorem coordinate_sum_unit (V : Unit → M.Sub Unit) : weighted_atlas_transform.deriv_eq_sum_of_weighted_sum V = V () := by
  ext x
  rw [weighted_atlas_transform.mem_coordinate_product_iff]
  constructor
  · intro h
    have hx : (fun _ : Unit => x ()) = x := by funext u; rfl
    simpa [hx] using h ()
  · intro h u
    have hx : (fun _ : Unit => x u) = x := by funext v; rfl
    rw [hx]
    exact h

theorem coordinate_sum_empty {α : Type} [Fintype α] [IsEmpty α] (U : α → M.Sub Unit) : weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U = ⊥ := by
  ext x
  have hx : x = 0 := funext fun a => isEmptyElim a
  subst hx
  simp only [int_102.Sub.bot_val, Submodule.mem_bot, iff_true]
  exact Submodule.zero_mem _

end Lattice

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem saturated_weighted_sublattice {α : Type} [Fintype α] (U : α → h.W.M.Sub Unit) (hU : ∀ j, h.W.GeneratedSublattice (U j)) :
    h.W.GeneratedSublattice (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) :=
  weighted_atlas_transform.PolynomialMatrixFamilies.generated_sublattice_product hU

theorem model_statistic_bot {α : Type} [Fintype α] : h.finite_model_statistic (⊥ : h.W.M.Sub α) = 0 := by
  unfold Ext.finite_model_statistic
  rw [map_bot, h.deg.degree_bound_of_coordinates_mem, zero_div]

def finite_galois_condition (α : Type) [Fintype α] : Prop :=
  ∀ U : α → h.W.M.Sub Unit, (∀ j, h.W.GeneratedSublattice (U j)) → h.finite_model_statistic (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) = ∑ j, h.finite_model_statistic (U j)

theorem finite_model_empty {α : Type} [Fintype α] [IsEmpty α] : finite_galois_condition h α := by
  intro U _
  rw [coordinate_sum_empty, model_statistic_bot, Finset.univ_eq_empty, Finset.sum_empty]

theorem finite_model_unit : finite_galois_condition h Unit := by
  intro U _
  rw [coordinate_sum_unit, Fintype.sum_unique]

theorem finite_model_sum {α β : Type} [Fintype α] [Fintype β] (ha : finite_galois_condition h α) (hb : finite_galois_condition h β) :
    finite_galois_condition h (α ⊕ β) := by
  intro U hU
  have hw1 := saturated_weighted_sublattice h (U ∘ Sum.inl) fun j => hU _
  have exists_norm_reduction := saturated_weighted_sublattice h (U ∘ Sum.inr) fun j => hU _
  calc h.finite_model_statistic (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) = h.finite_model_statistic ((weighted_atlas_transform.deriv_eq_sum_of_weighted_sum (U ∘ Sum.inl)).sum_index_submodule (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum (U ∘ Sum.inr))) := by
        rw [← coordinate_sum_sum_type, Sum.elim_comp_inl_inr]
    _ = ∑ a, h.finite_model_statistic (U (.inl a)) + ∑ b, h.finite_model_statistic (U (.inr b)) := by
        classical
        rw [Ext.finite_model_statistic_sum h _ _ hw1 exists_norm_reduction, ha (U ∘ Sum.inl) fun j => hU _, hb (U ∘ Sum.inr) fun j => hU _]
        rfl
    _ = ∑ j, h.finite_model_statistic (U j) := (Fintype.sum_sum_type fun j => h.finite_model_statistic (U j)).symm

theorem finite_type_property_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (ha : finite_galois_condition h α) :
    finite_galois_condition h β := by
  intro U hU
  classical
  have hw := saturated_weighted_sublattice h (U ∘ e) fun j => hU _
  calc h.finite_model_statistic (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) = h.finite_model_statistic ((weighted_atlas_transform.deriv_eq_sum_of_weighted_sum (U ∘ e)).map (reindexing_matrix L e)) := by rw [coordinate_sum_map_reindex]
    _ = h.finite_model_statistic (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum (U ∘ e)) := Ext.statistic_reindex h e _ hw
    _ = ∑ a, h.finite_model_statistic (U (e a)) := ha (U ∘ e) fun j => hU _
    _ = ∑ b, h.finite_model_statistic (U b) := Equiv.sum_comp e (fun b => h.finite_model_statistic (U b))

theorem finite_type_property_fin_succ : ∀ n : ℕ, finite_galois_condition h (Fin n)
  | 0 => finite_model_empty h
  | n + 1 => finite_type_property_equiv h ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm)
      (finite_model_sum h (finite_type_property_fin_succ n) (finite_model_unit h))

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem statistic_weighted_sum (U : κ → h.W.M.Sub Unit) (hU : ∀ j, h.W.GeneratedSublattice (U j)) :
    h.finite_model_statistic (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) = ∑ j, h.finite_model_statistic (U j) :=
  finite_type_property_equiv h (Fintype.equivFin κ).symm (finite_type_property_fin_succ h _) U hU

end GaloisInvariants_1
end com_125.Field
