module
public import P.DedekindExtensionCondition_M18511

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory

private theorem norm_sq_mul_pos_and_finite {x : ENNReal} {t : ℂ} (ht : t ≠ 0) (hx : 0 < x)
    (hx' : x < ⊤) : 0 < (‖t‖₊ : ENNReal) ^ 2 * x ∧ (‖t‖₊ : ENNReal) ^ 2 * x < ⊤ := by
  have ht' : (‖t‖₊ : ENNReal) ≠ 0 := by simpa using ht
  refine ⟨ENNReal.mul_pos (pow_ne_zero 2 ht') hx.ne', ENNReal.mul_lt_top ?_ hx'⟩
  exact ENNReal.pow_lt_top ENNReal.coe_lt_top

theorem dedekind_number_field_criterion_5 : local_height_condition_1 := by
  intro h_loc_21843 h_loc_14094 h_arg_1374 h_arg_9910 h_loc_622 h_loc_2448 g
  obtain ⟨M₀, h_loc_3537, h_arg_5228⟩ := h_loc_21843 g
  refine ⟨M₀, h_loc_3537, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy hζ h_loc_20176 F _ _ ρ hρ m m' a ha complex_function_pairing hreg s
  obtain ⟨τ', σ, ε, hlo_168⟩ := h_arg_5228 M hM hdvd τ hτ L i y hy hζ h_loc_20176 F ρ hρ s
  obtain ⟨hS, hε, exists_det_difference_representation, -, -, hsep⟩ := id hlo_168
  have h0 : ρ (X (standard_derivation_conditions hM)) ≠ 0 := by
    intro h
    apply h_loc_622 g M hM L i τ hτ
    rw [← hρ]
    exact RingHom.mem_ker.2 h
  obtain ⟨c', hc'⟩ := h_arg_9910 g M hM L F ρ s τ' σ ε m' hS hε exists_det_difference_representation hsep hreg
  have hdm := h_loc_14094 g M hM L F ρ s τ' σ ε m m' (algebraMap L _ a) hS hε exists_det_difference_representation complex_function_pairing
  have hra := h_arg_1374 g M L F ρ s τ' σ ε hS hε exists_det_difference_representation a
  have hm : ∀ᵐ z, evaluation_field_comparison hM m s τ' σ ε z = s a * c' := by
    filter_upwards [hdm, hra, hc'] with z h1 h2 h3
    rw [h1, h3, ← h2]
    rfl
  have e1 := h_loc_2448 g M hM L F ρ s τ' σ ε m' c' hlo_168 h0 hc'
  have e2 := h_loc_2448 g M hM L F ρ s τ' σ ε m (s a * c') hlo_168 h0 hm
  obtain ⟨hpos, hlt⟩ := hreg s
  rw [e1] at hpos hlt
  have hsa : s a ≠ 0 := (map_ne_zero s).2 ha
  rw [e2, nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_assoc]
  exact norm_sq_mul_pos_and_finite hsa hpos hlt

end w_arith.AbelianHeights_1
