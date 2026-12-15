import P.ParameterFamilyControl_M62577

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.number_field_integrality_condition_34
open w_arith.V.CoprimeSumHypotheses
open w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.is_arithmetic_degree_bound (siegel_generator_growth_bound thousand_le_majorant)

namespace solution_count_bound

theorem one_le_integral_bound (M g : ℕ) : 1 ≤ IntegralPolynomialCoordinates.integrality_degree_bound_2 M g := by
  unfold IntegralPolynomialCoordinates.integrality_degree_bound_2
  exact Nat.one_le_pow _ _ (by omega)

theorem graded_generator_estimate (P E GradedFractionGenerators H e₀ S : ℝ) (hP : 1 ≤ P) (hE : 1 ≤ E) (hH : 1 ≤ H) (he₀ : 0 ≤ e₀)
    (hS : 0 ≤ S) (h_loc_22808 : S ≤ GradedFractionGenerators * (GradedFractionGenerators * H)) :
    0 ≤ P * (E * (1 + S) + e₀) ∧ P * (E * (1 + S) + e₀) ≤ P * E * (1 + GradedFractionGenerators ^ 2) * (H + e₀) := by
  have h_ne_zero_828 : 1 ≤ P * E := one_le_mul_of_one_le_of_one_le hP hE
  have hS' : 1 + S ≤ (1 + GradedFractionGenerators ^ 2) * H := by nlinarith
  have differential_eq : 1 ≤ 1 + GradedFractionGenerators ^ 2 := by nlinarith
  refine ⟨by positivity, ?_⟩
  have h1 : P * E * (1 + S) ≤ P * E * ((1 + GradedFractionGenerators ^ 2) * H) :=
    mul_le_mul_of_nonneg_left hS' (by linarith)
  have h2 : P * e₀ ≤ P * E * (1 + GradedFractionGenerators ^ 2) * e₀ := by
    have : P ≤ P * E * (1 + GradedFractionGenerators ^ 2) := by nlinarith
    exact mul_le_mul_of_nonneg_right this he₀
  nlinarith

end solution_count_bound

open solution_count_bound in
theorem solution_count_estimate : solution_count_bound := by
  intro a G G' h g m r s H e₀ S hs ha hH he₀ hS h_loc_22808
  have hK : G g * (1 + (nat_parameter_family_value G g m r s + 2) ^ 6 *
      IntegralPolynomialCoordinates.integrality_degree_bound_2 (G (G (G g))) (G (G (G g))) ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g :=
    siegel_generator_growth_bound h g m r s hs ha
  have bra_100 := one_le_integral_bound (G (G (G g))) (G (G (G g)))
  have h_le_422 : (1000 : ℝ) ≤ G g := by exact_mod_cast thousand_le_majorant h.1 g
  set N := nat_parameter_family_value G g m r s
  set logarithmic_error_bound_1 := IntegralPolynomialCoordinates.integrality_degree_bound_2 (G (G (G g))) (G (G (G g)))
  set K : ℕ := (N + 2) ^ 6 * logarithmic_error_bound_1 ^ 3 * (1 + G g ^ 2) with h_arg_5142
  have hKr : (G g : ℝ) * (1 + K) ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast hK
  have hT : real_parameter_family_value G g m r s S e₀ = ((N : ℝ) + 2) ^ 6 * ((logarithmic_error_bound_1 : ℝ) ^ 3 * (1 + S) + e₀) := rfl
  obtain ⟨adj_101, hTK⟩ := graded_generator_estimate (((N : ℝ) + 2) ^ 6) ((logarithmic_error_bound_1 : ℝ) ^ 3) (G g) H e₀ S
    (one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))
    (one_le_pow₀ (by exact_mod_cast bra_100)) hH he₀ hS h_loc_22808
  have polynomial_height_condition_holds_8 : ((N : ℝ) + 2) ^ 6 * (logarithmic_error_bound_1 : ℝ) ^ 3 * (1 + (G g : ℝ) ^ 2) = K := by rw [h_arg_5142]; push_cast; ring
  rw [polynomial_height_condition_holds_8, ← hT] at hTK
  rw [← hT] at adj_101
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have h_mem_1351 : 0 ≤ H + e₀ := by linarith
  have hB : (G g : ℝ) * (1 + K) * (H + e₀) ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) :=
    mul_le_mul_of_nonneg_right hKr h_mem_1351
  refine ⟨?_, ?_, ?_⟩
  · have : (K : ℝ) * (H + e₀) ≤ G g * (1 + K) * (H + e₀) :=
      mul_le_mul_of_nonneg_right (by nlinarith) h_mem_1351
    linarith
  · rw [abs_of_nonneg adj_101]
    calc (G g : ℝ) * (H + real_parameter_family_value G g m r s S e₀) ≤ G g * (H + K * (H + e₀)) := by gcongr
      _ ≤ G g * (1 + K) * (H + e₀) := by nlinarith
      _ ≤ _ := hB
  · have : (G g : ℝ) * H ≤ G g * (1 + K) * (H + e₀) := by nlinarith
    linarith

end w_arith.Variants_1.FieldPointFunctor.number_field_integrality_condition_34
