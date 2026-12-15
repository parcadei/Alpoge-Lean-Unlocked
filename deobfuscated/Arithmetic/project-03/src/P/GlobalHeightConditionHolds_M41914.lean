module
public import P.DedekindExtensionCondition_M18511

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory

theorem global_height_condition_holds_1 : global_height_condition_16 := by
  intro h_loc_21843 hMul h_arg_1374 h_arg_9910 h_loc_622 h_loc_2448 g
  obtain ⟨M₀, h_loc_3537, h_arg_13885⟩ := h_loc_21843 g
  refine ⟨M₀, h_loc_3537, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy hζ h_loc_20176 F _ _ ρ hcone m m' hreg h_loc_19963 s
  obtain ⟨τ', σ, ε, hp⟩ := h_arg_13885 M hM hdvd τ hτ L i y hy hζ h_loc_20176 F ρ hcone s
  obtain ⟨hτ', hε, exists_det_difference_representation, -, -, hsep⟩ := id hp
  have h_loc_24386 : ρ (X (standard_derivation_conditions hM)) ≠ 0 := by
    intro h
    apply h_loc_622 g M hM L i τ hτ
    unfold period_evaluation_compatible at hcone
    rw [← hcone]
    exact RingHom.mem_ker.mpr h
  obtain ⟨c', hc'⟩ := h_arg_9910 g M hM L F ρ s τ' σ ε m' hτ' hε exists_det_difference_representation hsep hreg
  have complex_function_pairing : m.gram_form_eq_quadratic_of_sum = (1 : evaluation_field hM ρ) • m'.gram_form_eq_quadratic_of_sum := by
    rw [one_smul]
    exact h_loc_19963
  have hd := hMul g M hM L F ρ s τ' σ ε m m' 1 hτ' hε exists_det_difference_representation complex_function_pairing
  have h1 := h_arg_1374 g M L F ρ s τ' σ ε hτ' hε exists_det_difference_representation 1
  have hc : ∀ᵐ z, evaluation_field_comparison hM m s τ' σ ε z = c' := by
    filter_upwards [hd, h1, hc'] with z hz h_loc_5124 hcz
    have bounded_field_representation_one : ((1 : evaluation_field hM ρ) : F) = algebraMap L F 1 := by simp
    rw [hz, hcz, bounded_field_representation_one, h_loc_5124, map_one, one_mul]
  rw [h_loc_2448 g M hM L F ρ s τ' σ ε m c' hp h_loc_24386 hc, h_loc_2448 g M hM L F ρ s τ' σ ε m' c' hp h_loc_24386 hc']

end w_arith.AbelianHeights_1
