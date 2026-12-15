module

public import P.ExistsMultipleOfEigenvalueMem_M64110
public import P.TransferInvariantValuationPredicate_M24813

@[expose] public section

open Filter Topology
noncomputable section
namespace Ari_102.FiniteTypeLimits
universe u
open Fin_101
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → Fin_101.{u} R} {N N' : Fin_101.{u} R}
  (U : UltraproductQuotient 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem ultraproduct_map_measure_preserving (U' : UltraproductQuotient 𝒰 M' N') {φ : ∀ i, (M i).toint_102.Hom (M' i).toint_102}
    (h : ∀ᶠ i in (𝒰 : Filter I), is_measure_preserving (φ i)) {S T : ∀ i, (M i).Sub ι} (l : U.exists_multiple_of_eigenvalue_mem S ≤ U.exists_multiple_of_eigenvalue_mem T) :
    U'.exists_multiple_of_eigenvalue_mem (fun i => (φ i).app ι (S i)) ≤ U'.exists_multiple_of_eigenvalue_mem fun i => (φ i).app ι (T i) :=
  (U'.submodule_ultraproduct_quotient ι).class_le_iff_rel_tendsto_zero.2 <| ((U.submodule_ultraproduct_quotient ι).class_le_iff_rel_tendsto_zero.1 l).congr' <|
    h.mono fun i hi => (hi.lattice_valuation_relation (S i) (T i)).symm

theorem map_family_evaluation_eq (U' : UltraproductQuotient 𝒰 M' N') {φ : ∀ i, (M i).toint_102.Hom (M' i).toint_102}
    (h : ∀ᶠ i in (𝒰 : Filter I), is_measure_preserving (φ i)) {S T : ∀ i, (M i).Sub ι} (e : U.exists_multiple_of_eigenvalue_mem S = U.exists_multiple_of_eigenvalue_mem T) :
    U'.exists_multiple_of_eigenvalue_mem (fun i => (φ i).app ι (S i)) = U'.exists_multiple_of_eigenvalue_mem fun i => (φ i).app ι (T i) :=
  le_antisymm (ultraproduct_map_measure_preserving U U' h e.le) (ultraproduct_map_measure_preserving U U' h e.ge)

end Ari_102.FiniteTypeLimits
