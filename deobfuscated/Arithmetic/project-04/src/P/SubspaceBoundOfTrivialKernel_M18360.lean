module

public import P.EtaleSolutionProductRatio_M96269
public import P.PowUnit_M60539

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u
open int_102 int_102.Sub

namespace Fin_101
variable {R : Type} [CommRing R] {M : Fin_101.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem subspace_reindex_of_indicator (e : κ ≃ ι) (X : M.Sub κ) : eta_100 (M := M) (X.exi_108 (complexity_select_option R e)) = eta_100 X := by
  rw [weight_eq_map_add_inf_ker (complexity_select_option R e)]
  have h₁ : (X.exi_108 (complexity_select_option R e)).map (complexity_select_option R e) = X := ext_apply_of_mem fun y => by
    simp only [mem_map_reindex_iff, mem_selection_preimage_iff]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩⟩
  have h₂ : X.exi_108 (complexity_select_option R e) ⊓ int_102.Sub.exi_108 (complexity_select_option R e) ⊥ = ⊥ := bot_unique fun x hx => mem_bot_of_empty_variables.2 <| by
    have : x ∘ e = 0 := mem_bot_of_empty_variables.1 (mem_selection_preimage_iff.1 hx.2)
    funext i
    simpa using congrFun this (e.symm i)
  rw [h₁, h₂, bottom_weight_eq_zero, add_zero]

omit [Fintype κ] in
theorem mem_iinf_iff_1 [Finite κ] {S : κ → M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T : M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j

theorem subspace_bound_of_trivial_kernel {t : Matrix κ ι R} (h : int_102.Sub.exi_108 (M := M.toint_102) t ⊥ = ⊥) (A : M.Sub ι) :
    eta_100 (M := M) (A.map t) = eta_100 A := by
  rw [weight_eq_map_add_inf_ker t A, h, inf_bot_eq, bottom_weight_eq_zero, add_zero]

end Fin_101
end Ari_102
