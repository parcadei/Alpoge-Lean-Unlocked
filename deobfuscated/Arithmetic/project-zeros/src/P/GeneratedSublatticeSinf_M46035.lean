module

public import P.EtaleSolutionProductRatio_M96269

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Fin_101
variable {R : Type} [CommRing R] {M : Fin_101.{u} R} {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι]

theorem generated_sublattice_s_sup {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, int_102.GeneratedSublattice 𝒰 ι A) :
    int_102.GeneratedSublattice 𝒰 ι (sSup s) := by
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  rw [← Finset.sup_id_eq_sSup]
  exact Finset.sup_induction (.bot ι) (fun _ a _ b => a.sup b) fun A hA => h A hA
theorem generated_sublattice_sinf {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, int_102.GeneratedSublattice 𝒰 ι A) :
    int_102.GeneratedSublattice 𝒰 ι (sInf s) := by
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  rw [← Finset.inf_id_eq_sInf]
  exact Finset.inf_induction (int_102.GeneratedSublattice.top ι) (fun _ a _ b => a.inf b) fun A hA => h A hA
end Fin_101

end Ari_102
