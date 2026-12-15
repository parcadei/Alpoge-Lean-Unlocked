module

public import P.ExistsPlaceOverSpecialization_M33301

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Polynomial Corollaries_1.Curves_1

namespace number_field_tower_condition_3

theorem smooth_of_parametrization {F K' : Type} [Field F] [Field K'] [Algebra F K'] {ι : Type} (h_arg_6813 : Med_100 F K')
    (e : ι ≃ h_arg_6813.sta_100) (f : ι → K') (hf : ∀ a, f a = h_arg_6813.s (e a)) (hreg : ∀ a, plane_parametrization_condition F h_arg_6813.t (f a)) :
    h_arg_6813.Smooth_1 := by
  intro a'
  have h := hreg (e.symm a')
  rwa [hf, Equiv.apply_symm_apply] at h

end number_field_tower_condition_3

open number_field_tower_condition_3 in
theorem polynomial_tower_condition_1 : number_field_tower_condition_3 := by
  intro h_loc_9872 h_arg_11657 h_arg_9992 h_arg_14177 h_loc_16887 h_loc_22189 k K _ _ _ _ G t y hK hG
  obtain ⟨𝓑, h_arg_2005, h_arg_9960⟩ := h_arg_9992 k K hK t hG.transcendental
  obtain ⟨Γ₁, Γ', h_arg_7697⟩ := h_loc_9872 k K G t y 𝓑 hG h_arg_2005
  obtain ⟨Γ₂, h_arg_14660⟩ := h_arg_11657 h_loc_16887 h_loc_22189 k K G t y 𝓑 hK hG h_arg_2005 h_arg_9960 Γ'
  classical
  refine ⟨Γ₁ ∪ Γ₂, fun F _ _ z hz K' _ _ t' y' hG' => ?_⟩
  have hz₁ : point_preserves_bounded_nonvanishing z Γ₁ := ⟨fun g hg => hz.1 g (Finset.mem_union_left _ hg), hz.2⟩
  have hz₂ : point_preserves_bounded_nonvanishing z Γ₂ := ⟨fun g hg => hz.1 g (Finset.mem_union_right _ hg), hz.2⟩
  obtain ⟨w, hw, over_object, hwt, hwy, hreg⟩ := h_arg_14660 F z hz₂ K' t' y' hG'
  obtain ⟨h_arg_6813, e, h_arg_5677, hs⟩ := h_arg_7697 F z hz₁ K' t' y' hG' w hw over_object hwt hwy
  have eval2_smul_of_is_homogeneous : h_arg_6813.Smooth_1 :=
    smooth_of_parametrization h_arg_6813 e (fun a => w.val (𝓑.s a)) hs (fun a => h_arg_5677 ▸ hreg a)
  rw [((h_arg_14177 F K' h_arg_6813).2.2.2.1 eval2_smul_of_is_homogeneous), ((h_arg_14177 k K 𝓑).2.2.2.1 h_arg_9960), Fintype.card_congr e]

end w_arith.tower_pairing_criterion
