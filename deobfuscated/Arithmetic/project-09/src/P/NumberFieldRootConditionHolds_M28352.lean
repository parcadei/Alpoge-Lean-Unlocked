module
public import P.NumberFieldPolynomialCondition_M80055

@[expose] public section

noncomputable section
namespace w_arith.quadratic_field_conjugate_height_bound.Frame.number_field_zeta_condition
open Polynomial

namespace number_field_root_condition_1

theorem exists_injective_linear_factorization {L : Type} [Field L] (g : L[X]) (hm : g.Monic) (hs : g.Splits)
    (hn : g.roots.Nodup) :
    ∃ e : Fin g.natDegree → L, Function.Injective e ∧ g = ∏ j, (X - C (e j)) := by
  classical
  have hcard : g.roots.toFinset.card = g.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hn, hs.natDegree_eq_card_roots]
  let σ : Fin g.natDegree ≃ g.roots.toFinset := (finCongr hcard.symm).trans g.roots.toFinset.equivFin.symm
  refine ⟨fun j => (σ j : L), Subtype.val_injective.comp σ.injective, ?_⟩
  have height_bound_prod : ∏ j, (X - C ((σ j : L))) = ∏ a ∈ g.roots.toFinset, (X - C a) := by
    rw [← Finset.prod_coe_sort g.roots.toFinset]
    exact Fintype.prod_equiv σ _ _ (fun _ => rfl)
  rw [height_bound_prod, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hn.dedup]
  exact hs.eq_prod_roots_of_monic hm

end number_field_root_condition_1

theorem number_field_root_condition_holds : number_field_root_condition_1 := by
  intro F _ _ f hm hs
  let L := SplittingField f
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : FiniteDimensional ℚ L := Module.Finite.trans F L
  have : NumberField L := ⟨⟩
  have is_unit_of_matrix_base_change : (f.map (algebraMap F L)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap F L).injective f
  obtain ⟨e, he, height_bound_prod⟩ := number_field_root_condition_1.exists_injective_linear_factorization (f.map (algebraMap F L)) (hm.map _)
    (SplittingField.splits f) (nodup_roots (hs.map))
  exact ⟨L, inferInstance, inferInstance, inferInstance, e ∘ Fin.cast is_unit_of_matrix_base_change.symm,
    he.comp (Fin.cast_injective _), by
      refine height_bound_prod.trans ?_
      exact (Fintype.prod_equiv (finCongr is_unit_of_matrix_base_change.symm) _ _ (fun _ => rfl)).symm⟩

end w_arith.quadratic_field_conjugate_height_bound.Frame.number_field_zeta_condition
