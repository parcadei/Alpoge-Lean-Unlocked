module

public import P.ExistsMultipleOfEigenvalueMem_M64110
public import P.TransferInvariantValuationPredicate_M24813

@[expose] public section

open Filter Topology
noncomputable section
namespace Ari_102.FiniteTypeLimits
universe u
open Fin_101
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → Fin_101.{u} R}
  {N N' : Fin_101.{u} R}
  (U : UltraproductQuotient 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem eigenvalue_multiple_map_eq (U' : UltraproductQuotient 𝒰 M' N') {φ : ∀ i, (M i).toint_102.Hom (M' i).toint_102}
    (h : ∀ᶠ i in (𝒰 : Filter I), is_measure_preserving (φ i)) (S : ∀ i, (M i).Sub ι) :
    eta_100 (U'.exists_multiple_of_eigenvalue_mem fun i => (φ i).app ι (S i)) = eta_100 (U.exists_multiple_of_eigenvalue_mem S) := by
  rw [U'.submodule_transfer_invariant_eq, U.submodule_transfer_invariant_eq]
  exact ultrafilter_limit_congr (h.mono fun i hi => hi ι (S i))

theorem ultraproduct_map_measure_preserving (U' : UltraproductQuotient 𝒰 M' N') {φ : ∀ i, (M i).toint_102.Hom (M' i).toint_102}
    (h : ∀ᶠ i in (𝒰 : Filter I), is_measure_preserving (φ i)) {S T : ∀ i, (M i).Sub ι} (l : U.exists_multiple_of_eigenvalue_mem S ≤ U.exists_multiple_of_eigenvalue_mem T) :
    U'.exists_multiple_of_eigenvalue_mem (fun i => (φ i).app ι (S i)) ≤ U'.exists_multiple_of_eigenvalue_mem fun i => (φ i).app ι (T i) := by
  rw [← inf_eq_left]
  refine eq_of_le_of_not_lt inf_le_left fun hlt => (subspace_measure_strict_mono hlt).ne ?_
  rw [← U'.class_inf, eigenvalue_multiple_map_eq U U' h, ← inf_eq_left.2 l, ← U.class_inf, ← eigenvalue_multiple_map_eq U U' h]
  congr 2
  exact funext fun i => (((φ i).app ι).map_inf' _ _).symm

theorem map_family_evaluation_eq (U' : UltraproductQuotient 𝒰 M' N') {φ : ∀ i, (M i).toint_102.Hom (M' i).toint_102}
    (h : ∀ᶠ i in (𝒰 : Filter I), is_measure_preserving (φ i)) {S T : ∀ i, (M i).Sub ι} (e : U.exists_multiple_of_eigenvalue_mem S = U.exists_multiple_of_eigenvalue_mem T) :
    U'.exists_multiple_of_eigenvalue_mem (fun i => (φ i).app ι (S i)) = U'.exists_multiple_of_eigenvalue_mem fun i => (φ i).app ι (T i) :=
  le_antisymm (ultraproduct_map_measure_preserving U U' h e.le) (ultraproduct_map_measure_preserving U U' h e.ge)

end Ari_102.FiniteTypeLimits
