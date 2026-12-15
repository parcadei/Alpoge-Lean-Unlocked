import P.ParameterFamilyControl_M62577
import P.QuotOfSizeMono_M92642

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.number_field_integrality_condition_34
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.is_arithmetic_degree_bound.homogeneous_separator_condition
open Fintype (card)

theorem finite_field_solution_condition : extended_substitution_quotient_size_condition := by
  intro K γ σ τ _ _ _ _ _ s r 𝒮 c t ϑ z l w g₀ φ hφ ζ hζ i hW hB hA theta_pos_1 hreg
  have hz : ∀ k, Quo_100 1 w (Sum.elim z (0 : Fin s → K) k) := by
    rintro (k | k)
    · simpa [← congrFun hζ k] using generator_has_unit_quotient_size (w := w) (ζ k)
    · exact quot_of_size_zero 1
  have h_loc_18213 := hreg.2.2 l
  unfold MonicPolynomialSystem.exists_geometric_bound_of_generators at h_loc_18213
  have h_ne_zero_861 : w_arith.V.eval_polynomial_mv_polynomial c t ϑ (𝒮.A l) ≠ 0 := by
    intro h; rw [h, zero_div] at h_loc_18213; exact h_loc_18213 rfl
  have hB0 : w_arith.V.eval_polynomial_mv_polynomial c t ϑ 𝒮.B ≠ 0 := by
    intro h; rw [h, div_zero] at h_loc_18213; exact h_loc_18213 rfl
  have h_loc_3274 := quot_of_size_mono (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (quot_size_of_height_bound c t φ hφ theta_pos_1 hA)
  have h_loc_9518 := quot_of_size_mono (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (quot_size_of_height_bound c t φ hφ theta_pos_1 hB)
  have hsA := monic_system_quotient_size_bound 𝒮 c t ϑ _ φ hφ hz theta_pos_1 hA hW hreg.2.1
  have hsB := monic_system_quotient_size_bound 𝒮 c t ϑ _ φ hφ hz theta_pos_1 hB hW hreg.2.1
  have key := quot_size_mul (generator_has_unit_quotient_size (w := w) i)
    (quot_size_sub (quot_of_size_div_of_common_denom hsA h_loc_3274 h_ne_zero_861) (quot_of_size_div_of_common_denom hsB h_loc_9518 hB0))
  refine quot_of_size_mono ?_ key
  have h1 : (2 * g₀ + 1) ^ 3 ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (2 * g₀ + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  nlinarith

end w_arith.Variants_1.FieldPointFunctor.number_field_integrality_condition_34
