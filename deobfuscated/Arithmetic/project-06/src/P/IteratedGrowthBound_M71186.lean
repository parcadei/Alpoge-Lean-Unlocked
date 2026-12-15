import P.AdmissibleHeightIndexOfAdaptedBasis_M21329

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open NumberField Module TopologicalSpace w_arith.MonotoneChainCompleteness
open AbcStatement_1 (tower_1)

def iterated_growth_bound (G : ℕ → ℕ) (n β : ℕ) : ℕ := n + 2 ^ β * (1 + 2 ^ β * G (2 ^ β))

def combined_growth_factorial_bound (g j : ℕ) : ℕ := tower_1 3 (10 ^ 15 * (iterated_growth_bound (CoprimeSumHypotheses.power_growth_bound 0)^[9] g (valuation_index_bound g j) + 1) ^ 5) +
  (tower_1 3 (submodule_dimension_bound_of_span g 3) + tower_1 4 (submodule_dimension_bound_of_span g 4) + 1)

def effective_vojta_with_iterated_growth : Prop := effective_vojta_conjecture (fun g j _ => combined_growth_factorial_bound g j) fun g j d L =>
  combined_growth_factorial_bound g j * (d * (1 + Real.log d) ^ combined_growth_factorial_bound g j + L)

def finite_exceptional_set_condition : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (K A : V.CartierDivisor) (p : ℕ) (D : Fin p → V.CartierDivisor),
    K.ExponentialIntegrabilityBounds → A.projective_measure_condition → (∀ i, (D i).vojta_conjecture_for_places) → ∀ ε : ℝ, 0 < ε →
  ∃ (B : ℕ) (Z : Closeds V.X), Z ≠ ⊤ ∧ ∀ (h_loc_24946 legendre_parameter : V.local_model) (number_field_log_bound : Fin p → V.local_model),
    K.divisor_place_condition h_loc_24946 → A.divisor_place_condition legendre_parameter → (∀ i, (D i).divisor_place_condition (number_field_log_bound i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F), P.pt ∉ Z →
    ∀ (T : Finset (Place_1 F)) (j : T → Fin p),
      h_loc_24946.height_1 P + (∑ w : T, (number_field_log_bound (j w) F P w - w.1.log_residue_norm)) / finrank k F ≤ ε * legendre_parameter.height_1 P +
        C * ((1 + Real.log (finrank ℚ F)) ^ B + Real.log |(discr F : ℝ)| / finrank ℚ F)

def finite_number_field_condition_6 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (K D A : V.CartierDivisor),
    K.ExponentialIntegrabilityBounds → D.vojta_conjecture_for_places → A.projective_measure_condition → ∀ ε : ℝ, 0 < ε →
  ∃ (B : ℕ) (Z : Closeds V.X), Z ≠ ⊤ ∧ ∀ (S : Finset (Place_1 k)) (h_loc_24946 number_field_log_bound legendre_parameter : V.local_model),
    K.divisor_place_condition h_loc_24946 → D.divisor_place_condition number_field_log_bound → A.divisor_place_condition legendre_parameter →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F), P.pt ∉ Z →
    h_loc_24946.height_1 P + number_field_log_bound.height_1 P ≤ number_field_log_bound.ideal_sheaf_height P S + ε * legendre_parameter.height_1 P +
      C * Real.log (2 * finrank ℚ F) ^ B * (1 + Real.log |(discr F : ℝ)| / finrank ℚ F)

end w_arith.V.number_field_polynomial_2
