import P.RecursiveDegreeEstimate_M16624
import P.WeightedResidueSubobject_M74154
import P.AffineChartOfStalkCondition_M73618
import P.ExistsAdjoinCoeffsOfValuationCover_M09223
import P.AdmissibleScale_M54950

namespace w_arith.AllDegreesForm_1.LieFactorIsomorphism
open E ridout_form_condition ridout_form_condition.ValuationOperatorBounds
def polynomial_height_bound_2 (n : ℕ) : ℕ := 12000 * n * (E.PrimeResidueEstimates.residue_index n * 530) ^ 2
def scaled_cube_pow_height_bound (n m : ℕ) : ℕ := (200 * m ^ 3) ^ polynomial_height_bound_2 n
def polynomial_degree_bound_22 (n a k : ℕ) : ℕ := scaled_cube_pow_height_bound n (2 * k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * k ^ 4))
def local_polynomial_weight (n : ℕ) (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (F (5 * a ^ 2) (weighted_order_bound.log_card_bound a a n k) + 1) * weighted_order_bound.log_card_bound a a n k
def polynomial_degree_bound_sequence (n a : ℕ) : ℕ → ℕ := degree_bound_of_function
    (Tow_100.recursive_index_bound (local_polynomial_weight n (polynomial_degree_bound_22 n)) (3 * a))
def trace_congruence_successor_bound (q t : ℕ) : ℕ := pow_four_half_size_sub_one q (six_mul_shifted_parameter_product (polynomial_size_bound_add_three q) q t) + 1
def degree_parameter_bound (q t : ℕ) : ℕ := max (marked_ideal_order q t ^ 2 + 11) (trace_congruence_successor_bound q t)
def iteration_bound_of_degree_parameters (q t : ℕ) : ℕ := CommonFormallyEtaleHypersurfaceChart.computable_iteration_bound_1
    (polynomial_degree_bound_sequence (trace_congruence_successor_bound q t) (degree_parameter_bound q t)) q t
def trace_congruence_polynomial_degree_bound (t : ℕ) : ℕ := iteration_bound_of_degree_parameters 3 (t + 1)
def trace_congruence_degree_bound (t : ℕ) : ℕ := polynomial_height_bound_2 (trace_congruence_successor_bound 3 (t + 1))
def combined_growth_factorial_bound (t : ℕ) : ℕ := 9 * trace_congruence_polynomial_degree_bound t * (trace_congruence_degree_bound t).factorial
end w_arith.AllDegreesForm_1.LieFactorIsomorphism

noncomputable section
namespace w_arith.AllDegreesForm_1.LieFactorIsomorphism
open NumberField Module
def hom_congruence_of_trace_nondegenerate (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  C * ((1 + Real.log (finrank ℚ F)) ^ E + log_discriminant F)
def arithmetic_approximation_bound (ε : ℝ) (E C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  AbcStatement_1.ht x ≤ (1 + ε) * AbcStatement_1.logarithmicRadical_1 x + hom_congruence_of_trace_nondegenerate E C F
def polynomial_height_estimate (q : ℕ) (δ : ℝ) (E C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ),
      G.IsHomogeneous q →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) G) → 0 ≤ H →
    (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
    ∀ a b : 𝓞 F, b ≠ 0 → MvPolynomial.eval ![a, b] G ≠ 0 → C * H + hom_congruence_of_trace_nondegenerate E C F ≤
        AbcStatement_1.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * AbcStatement_1.ht ((a : F) / b) ≤ local_polynomial_height_1 q G a b
def uniform_number_field_estimate (P : ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ], ℕ →
    ℕ → ℕ → ℕ → ℝ → Prop)
    (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (s k : ℕ) (J : ℝ),
      Fintype.card ι ≤ a →
    Fintype.card κ ≤ a → s ≤ a → a ≤ k → hom_congruence_of_trace_nondegenerate E (B k) F ≤ J → P F ι κ n s k (B k) J
def iteration_bound_condition (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : FiniteVariableData) (J : ℝ), T.AdmissibleHeightParameters → finite_variable_condition T →
      (∀ l, T.τ l ≤ 1) → T.n = n →
    Fintype.card T.ι ≤ a → hom_congruence_of_trace_nondegenerate E (B T.k) F ≤ J → number_field_parameter_bound_1 F T (B T.k) J

theorem discriminant_and_growth_bounds (E : ℕ) (F : Type) [Field F] [NumberField F] : 0 ≤ log_discriminant F ∧
    (∀ C C' : ℕ, C ≤ C' → hom_congruence_of_trace_nondegenerate E C F ≤ hom_congruence_of_trace_nondegenerate E C' F) ∧ (∀ C : ℕ, (C : ℝ) ≤ hom_congruence_of_trace_nondegenerate E C F) ∧
    (∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + log_discriminant F) ≤ hom_congruence_of_trace_nondegenerate E C F) ∧
    ∀ C : ℕ, 0 ≤ hom_congruence_of_trace_nondegenerate E C F := by
  have hD : 0 ≤ log_discriminant F := div_nonneg (Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg _)
  have hL : 1 ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have low : ∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + log_discriminant F) ≤
      hom_congruence_of_trace_nondegenerate E C F := fun C c h => by
    rw [hom_congruence_of_trace_nondegenerate]
    gcongr
  refine ⟨hD, fun C C' h => ?_, fun C => le_trans ?_ (low C 0 E.zero_le), low, fun C => ?_⟩
  · unfold hom_congruence_of_trace_nondegenerate
    gcongr
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _)
        (by linarith [pow_zero (1 + Real.log (finrank ℚ F))])
  · unfold hom_congruence_of_trace_nondegenerate
    positivity

end w_arith.AllDegreesForm_1.LieFactorIsomorphism
