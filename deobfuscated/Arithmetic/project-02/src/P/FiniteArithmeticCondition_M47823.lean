module
public import P.Place_M72878

@[expose] public section

namespace w_arith.MonotoneChainCompleteness
open NumberField Module TopologicalSpace

def finite_arithmetic_condition_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (K A : V.CartierDivisor) (p : ℕ) (D : Fin p → V.CartierDivisor),
    K.ExponentialIntegrabilityBounds → A.projective_measure_condition → (∀ i, (D i).vojta_conjecture_for_places) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (h_loc_24946 legendre_parameter : V.local_model) (number_field_log_bound : Fin p → V.local_model),
    K.divisor_place_condition h_loc_24946 → A.divisor_place_condition legendre_parameter → (∀ i, (D i).divisor_place_condition (number_field_log_bound i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.FieldValuedPoint F, P.pt ∉ Z →
    ∀ (T : Finset (Place_1 F)) (j : T → Fin p),
      h_loc_24946.height_1 P + (∑ w : T, (number_field_log_bound (j w) F P w - w.1.log_residue_norm)) / finrank k F ≤ relative_discriminant_height k F + ε * legendre_parameter.height_1 P + C

def finite_number_field_condition_8 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (K A : V.CartierDivisor) (p : ℕ) (D : Fin p → V.CartierDivisor),
    K.ExponentialIntegrabilityBounds → A.projective_measure_condition → (∀ i, (D i).vojta_conjecture_for_places) → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (h_loc_24946 legendre_parameter : V.local_model) (number_field_log_bound : Fin p → V.local_model),
    K.divisor_place_condition h_loc_24946 → A.divisor_place_condition legendre_parameter → (∀ i, (D i).divisor_place_condition (number_field_log_bound i)) → ∀ r : ℕ,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.FieldValuedPoint F, P.pt ∉ Z →
    ∀ (T : Finset (Place_1 F)) (j : T → Fin p),
      h_loc_24946.height_1 P + (∑ w : T, (number_field_log_bound (j w) F P w - w.1.log_residue_norm)) / finrank k F ≤
        ε * legendre_parameter.height_1 P + C * (1 + Real.log |(discr F : ℝ)|)

def finite_arithmetic_family_condition : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (K D A : V.CartierDivisor),
    K.ExponentialIntegrabilityBounds → D.vojta_conjecture_for_places → A.projective_measure_condition → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (S : Finset (Place_1 k)) (h_loc_24946 number_field_log_bound legendre_parameter : V.local_model),
    K.divisor_place_condition h_loc_24946 → D.divisor_place_condition number_field_log_bound → A.divisor_place_condition legendre_parameter →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.FieldValuedPoint F, P.pt ∉ Z →
    h_loc_24946.height_1 P + number_field_log_bound.finite_place_height P S ≤ relative_discriminant_height k F + ε * legendre_parameter.height_1 P + C

def finite_arithmetic_bound : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (K D A : V.CartierDivisor),
    K.ExponentialIntegrabilityBounds → D.vojta_conjecture_for_places → A.projective_measure_condition → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (S : Finset (Place_1 k)) (h_loc_24946 number_field_log_bound legendre_parameter : V.local_model),
    K.divisor_place_condition h_loc_24946 → D.divisor_place_condition number_field_log_bound → A.divisor_place_condition legendre_parameter →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.FieldValuedPoint F, P.pt ∉ Z →
    h_loc_24946.height_1 P + number_field_log_bound.height_1 P ≤ number_field_log_bound.ideal_sheaf_height P S + relative_discriminant_height k F + ε * legendre_parameter.height_1 P + C

def number_field_finite_set_condition_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (K D A : V.CartierDivisor),
    K.ExponentialIntegrabilityBounds → D.vojta_conjecture_for_places → A.projective_measure_condition → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (S : Finset (Place_1 F))
    (h_loc_24946 number_field_log_bound legendre_parameter : V.local_model), K.divisor_place_condition h_loc_24946 → D.divisor_place_condition number_field_log_bound → A.divisor_place_condition legendre_parameter →
  ∃ C : ℝ, ∀ P : V.FieldValuedPoint F, P.pt ∉ Z →
    h_loc_24946.height_1 P + (∑ w ∈ S, number_field_log_bound F P w) / finrank k F ≤ ε * legendre_parameter.height_1 P + C

end w_arith.MonotoneChainCompleteness
