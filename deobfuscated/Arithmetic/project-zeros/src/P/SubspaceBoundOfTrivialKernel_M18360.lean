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
  have hbot : int_102.Sub.exi_108 (M := M.toint_102) (complexity_select_option R e) (⊥ : M.Sub κ) = ⊥ := by
    ext x
    simp only [mem_selection_preimage_iff, bot_val, Submodule.mem_bot]
    refine ⟨fun hx => funext fun i => ?_, fun hx => by subst hx; rfl⟩
    simpa using congrFun hx (e.symm i)
  have htop : int_102.Sub.map (M := M.toint_102) (complexity_select_option R e) (⊤ : M.Sub ι) = ⊤ := by
    ext y
    simp only [mem_map_reindex_iff, top_carrier, Submodule.mem_top, true_and, iff_true]
    exact ⟨y ∘ e.symm, by ext; simp⟩
  rw [weight_eq_map_add_inf_ker (complexity_select_option R e), map_inf_preimage_eq, htop, top_inf_eq, hbot, inf_bot_eq, bottom_weight_eq_zero, add_zero]

omit [Fintype κ] in
theorem mem_iinf_iff_1 [Finite κ] {S : κ → M.Sub ι} {y} :
    y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact mem_finset_inf_iff.trans (by simp)

theorem subspace_bound_of_trivial_kernel {t : Matrix κ ι R} (h : int_102.Sub.exi_108 (M := M.toint_102) t ⊥ = ⊥)
    (A : M.Sub ι) : eta_100 (M := M) (A.map t) = eta_100 A := by
  rw [weight_eq_map_add_inf_ker t A, h, inf_bot_eq, bottom_weight_eq_zero, add_zero]

end Fin_101
end Ari_102
