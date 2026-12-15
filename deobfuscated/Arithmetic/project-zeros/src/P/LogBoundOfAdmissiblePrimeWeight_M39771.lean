module

public import P.ExistsGaloisEstimateThresholds_M25853
public import P.PrimeSpecializationOfUniformizer_M34393

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem log_bound_of_admissible_prime_weight (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) (hR : galois_number_field_condition_5 L) (hC : is_admissible_shift (galois_prime_weight L)) : galois_block_weight_integral_estimate L := by
  intro w₀ β₀ h_ne_zero_1056 h_le_1699
  obtain ⟨K₀, Q, cH, h_loc_22908⟩ := exists_galois_estimate_thresholds hH hR hC
  refine ⟨K₀, Fintype.card (L ≃ₐ[ℚ] L) * Real.log Q, 12, fun a => ?_⟩
  by_cases ha : 0 ≤ a
  · obtain ⟨c₀, h_loc_3471⟩ := AuxiliaryParameterBounds.prime_specialization_of_uniformizer hH hR hC β₀ 12 a K₀ Q cH
    obtain ⟨eq_zero_of_forall_lie_eq_zero, primitiveElementConstant_1, c₁, h_arg_14078⟩ := h_loc_22908 β₀ 12 a h_ne_zero_1056 h_le_1699 le_rfl ha c₀
    refine ⟨c₁, fun B => ?_⟩
    obtain ⟨x₁, hx₁⟩ := h_arg_14078 c₁ le_rfl B
    obtain ⟨x₂, hx₂⟩ := h_loc_3471 c₀ le_rfl eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c₁ B
    refine ⟨max x₁ x₂, ?_⟩
    intro x hx η h_le_3447 h_loc_13417 K hK w _ sc h hS q _ tangent_size_one_of_height_axioms rat_norm_inv_two_le_one N I eval_sum_elim_eq_algebra_map_mul hN hI h_loc_11788 start num ψ hψ hnum h_ne_zero_999 hst hap D J
      h_loc_21504
    let GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ 12 a c₁ B :=
      { x := x, η := η, K := K, w := w, sc := sc, h := h, q := q, modulus_ne_zero := inferInstance, N := N, I := I,
        eval_sum_elim_eq_algebra_map_mul := eval_sum_elim_eq_algebra_map_mul, start := start, num := num, ψ := ψ, D := D, J := J, log_bound_6 := h_le_3447, scale_eq_4 := h_loc_13417, canonical_order_change_frame := hK,
        exists_normal_closure_valuations := hS, sq_le_log := tangent_size_one_of_height_axioms, log_modulus_le := rat_norm_inv_two_le_one, period_index_le_exp := hN, mem_section_of_mem_ideal := hI, fiber_card_le_1 := h_loc_11788, psi_le_num := hψ,
        num_le := hnum, ψ_zero := h_ne_zero_999, action_bound_le := hst, exists_uniform_weight_relation := hap, power_family_bound := h_loc_21504 }
    by_cases hI0 : I = 0
    · exact ArithmeticEstimateData.minor_weight_estimate GeneratedFunctionAlgebra hI0 K₀ _
    · obtain ⟨R⟩ := hx₁ GeneratedFunctionAlgebra (le_of_max_le_left hx) (Nat.one_le_iff_ne_zero.mpr hI0)
      exact hx₂ GeneratedFunctionAlgebra R (le_of_max_le_right hx)
  · refine ⟨0, fun B => ⟨1, ?_⟩⟩
    intro x hx η h_le_3447 h_loc_13417
    have h1 : (1 : ℝ) ≤ x ^ (-a) := Real.one_le_rpow hx (by linarith)
    linarith

end ExtendedRiemannHypothesis_1
