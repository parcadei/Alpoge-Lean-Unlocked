module

public import P.ExistsMultipleOfEigenvalueMem_M64110
public import P.Core_M38654

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace int_102
variable {R : Type} [CommRing R] {I : Type} {M : I → int_102.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def augmented_sequence_subspace (S : ∀ i, (M i).Sub ι) : Submodule R (ι → ∀ i, (M i).W) :=
  ⨅ i, (S i).1.comap (LinearMap.compLeft (LinearMap.proj i) ι)
omit [Fintype ι] in
theorem mem_augmented_sequence_subspace {S : ∀ i, (M i).Sub ι} {x} : x ∈ augmented_sequence_subspace S ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf _
def coordinatewise_product_submodule (S : ∀ i, (M i).Sub ι) : (int_102.wei_100 M).Sub ι := ⟨augmented_sequence_subspace S, S, fun _ => mem_augmented_sequence_subspace⟩
omit [Fintype ι] in
theorem product_submodule_mem_iff {S : ∀ i, (M i).Sub ι} {x} : x ∈ (coordinatewise_product_submodule S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := mem_augmented_sequence_subspace
end int_102

namespace Fin_101.UltraproductQuotient
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M : I → Fin_101.{u} R} {N : Fin_101.{u} R}
  (U : UltraproductQuotient 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

def orbit_coordinate_equiv (ι : Type) [Fintype ι] : BoundedLatticeHom (∀ i, (M i).Sub ι) (N.Sub ι) where
  toFun := U.exists_multiple_of_eigenvalue_mem
  map_sup' := U.submodule_transfer_sup
  map_inf' := U.class_inf
  map_top' := U.class_top
  map_bot' := U.closure_bot
theorem ultralimit_iinf {J : Type} [Fintype J] (S : J → ∀ i, (M i).Sub ι) :
    U.exists_multiple_of_eigenvalue_mem (fun i => ⨅ j, S j i) = ⨅ j, U.exists_multiple_of_eigenvalue_mem (S j) := by
  have e : (fun i => ⨅ j, S j i) = Finset.univ.inf S := by
    rw [Finset.inf_univ_eq_iInf]
    exact funext fun i => (iInf_apply).symm
  rw [e, ← Finset.inf_univ_eq_iInf]
  exact map_finset_inf (U.orbit_coordinate_equiv ι) _ S
theorem ultralimit_finite_sup {J : Type} [Fintype J] (S : J → ∀ i, (M i).Sub ι) :
    U.exists_multiple_of_eigenvalue_mem (fun i => ⨆ j, S j i) = ⨆ j, U.exists_multiple_of_eigenvalue_mem (S j) := by
  have e : (fun i => ⨆ j, S j i) = Finset.univ.sup S := by
    rw [Finset.sup_univ_eq_iSup]
    exact funext fun i => (iSup_apply).symm
  rw [e, ← Finset.sup_univ_eq_iSup]
  exact map_finset_sup (U.orbit_coordinate_equiv ι) _ S
def ultraproduct_subobject_quotient {C : ℝ} (hC : ∀ i, (M i).paired_integrals_eq_diagonal ≤ C) : CompleteValuedLattice.UltraproductQuotient 𝒰 (fun i => (M i).Sub Unit) (N.Sub Unit) where
  cls := (U.orbit_coordinate_equiv Unit).toLatticeHom
  surj := U.surjective_quotient_comp_left
  matrix_parameter_pos := U.submodule_transfer_invariant_eq
  bdd := ⟨C, .of_forall hC⟩
end Fin_101.UltraproductQuotient

end Ari_102
