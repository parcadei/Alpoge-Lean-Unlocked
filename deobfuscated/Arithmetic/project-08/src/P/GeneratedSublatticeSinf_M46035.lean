module

public import P.EtaleSolutionProductRatio_M96269

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Fin_101
variable {R : Type} [CommRing R] {M : Fin_101.{u} R} {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι]

theorem generated_sublattice_s_sup {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, int_102.GeneratedSublattice 𝒰 ι A) : int_102.GeneratedSublattice 𝒰 ι (sSup s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [sSup_empty]; exact .bot ι
  | insert _ _ ih =>
    rw [sSup_insert]
    exact (h _ (Set.mem_insert _ _)).sup (ih fun A hA => h A (Set.mem_insert_of_mem _ hA))

theorem generated_sublattice_sinf {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, int_102.GeneratedSublattice 𝒰 ι A) : int_102.GeneratedSublattice 𝒰 ι (sInf s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [sInf_empty]; exact .top ι
  | insert _ _ ih =>
    rw [sInf_insert]
    exact (h _ (Set.mem_insert _ _)).inf (ih fun A hA => h A (Set.mem_insert_of_mem _ hA))
end Fin_101

end Ari_102
