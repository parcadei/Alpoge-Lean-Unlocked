import P.SubmoduleLeOfPrimeScale_M94074

noncomputable section

open NumberField Height Module Polynomial

namespace w_arith.PolynomialLinearAlgebra_1

def weighted_power_valuation_bound : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n d : ℕ)
  (D : Basis (Fin n) K (Derivation k K K)) (y : Fin (d + 2) → K), Function.Injective y → y 0 = 0 → y 1 = 1 →
  FiniteDimensional (IntermediateField.adjoin k (Set.range y)) K → ∀ j : ℕ, ∃ f : K, f ≠ 0 ∧
    ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∃ u : Fin n → K,
      ((∀ a b, a ≠ b → O.valuation (y a - y b) = 1) → ∀ i, O.valuation (u i) = 1) ∧
        ∀ a, O.valuation (y a ^ j * f) ≤ O.valuation (derivation_height D u) ^ (j + n + 3)

variable (d m r : ℕ) (ε B : ℝ)

def vector_height_discriminant_bound : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ y : Fin d → F, Function.Injective y →
    vector_height y ≤ (1 + ε) * (finite_place_set_weight (exceptional_places y) + Real.log |(NumberField.discr F : ℝ)|) + B

def root_vector_height_bound : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E], finrank ℚ F ≤ r → ∀ (f : F[X]) (α : Fin d → E), Function.Injective α →
    f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
      vector_height α / finrank F E ≤ (1 + ε) * (finite_place_set_weight {w | ¬ iterated_derivative_bound f w} + Real.log |(NumberField.discr F : ℝ)|) + B

def primitive_tuple_difference_bound_1 : Prop := ∀ y : Fin d → ℤ, Function.Injective y →
  (Finset.univ.gcd fun p : Fin d × Fin d => y p.1 - y p.2) = 1 →
    ∀ a b, |(y a - y b : ℝ)| ≤ B * inv_product_pos_and_le_inv_mul_pow (∏ i, ∏ j ∈ Finset.Ioi i, (y i - y j)) ^ (1 + ε)

def root_distance_height_discriminant_bounds : Prop := ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ‖α - β‖ ≤ B * integer_polynomial_height_1 f * inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ ε ∧
    |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ B * inv_product_pos_and_le_inv_mul_pow f.leadingCoeff * min |(f.discr : ℝ)| (inv_product_pos_and_le_inv_mul_pow f.discr * √|(f.discr : ℝ)|) *
      inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ ε

def monic_root_distance_upper_bound : Prop := ∀ f : ℤ[X], f.Monic → f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ‖α - β‖ ≤ B * integer_polynomial_height_1 f ^ (1 + ε)

def rational_root_approximation_lower_bound : Prop := ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ∀ q : ℚ, aeval q f ≠ 0 → ‖α - q‖ ≤ ‖α - β‖ →
    B / (integer_polynomial_height_1 f * (q.den : ℝ) ^ 2 * (size f * q.den) ^ ε) ≤ ‖α - q‖

def coprime_pair_height_bound_of_homogenized_value : Prop := ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ x y V : ℤ, IsCoprime x y → V = MvPolynomial.eval ![x, y] (f.homogenize d) → V ≠ 0 →
    max |(x : ℝ)| |(y : ℝ)| ^ (d - 2) ≤
      B * inv_product_pos_and_le_inv_mul_pow V * min (inv_product_pos_and_le_inv_mul_pow f.discr) √|(f.discr : ℝ)| * size f ^ (d - 2) * inv_product_pos_and_le_inv_mul_pow (V * f.discr) ^ ε

def binary_form_solution_log_bound : Prop := ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ), G.IsHomogeneous d →
  Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
  ∀ (x y : ℤ) (H : ℝ), IsCoprime x y → MvPolynomial.eval ![x, y] G ≠ 0 → H = max |(x : ℝ)| |(y : ℝ)| →
    H ^ (d - 2) ≤ B * inv_product_pos_and_le_inv_mul_pow (MvPolynomial.eval ![x, y] G) * L ^ (2 * d - 3) * (H * L) ^ ε

def valuation_family_property : Prop := ∀ (F E : Type) [Field F]
  [NumberField F] [Field E] [NumberField E] [Algebra F E], finrank ℚ F ≤ r → ∀ (f : F[X]) (α : Fin d → E),
    Function.Injective α → f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
      (vector_height α - submodule_le_of_prime_scale α / m) / finrank F E ≤
        (1 + ε) * (finite_place_set_weight {w | ¬ finite_place_polynomial_condition m f w} + Real.log |(NumberField.discr F : ℝ)|) + B

def binary_form_power_solution_height_bound : Prop := ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ),
  G.IsHomogeneous d → Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
  ∀ (x z y : ℤ) (H : ℝ), IsCoprime x z → y ≠ 0 → y ^ m = MvPolynomial.eval ![x, z] G → H = max |(x : ℝ)| |(z : ℝ)| →
    H ^ (d - 2 - d / m : ℝ) ≤ B * L ^ (2 * d - 3 + 1 / m : ℝ) * (H * L) ^ ε

def local_valuation_condition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : Fin d → F), Function.Injective y →
  vector_height y / finrank ℚ F ≤ (1 + ε) * (finite_place_set_weight (exceptional_places y) / finrank ℚ F) +
    B * (Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ B)

def global_valuation_condition_5 : Prop := vector_height_discriminant_bound d r ε B ∧ root_vector_height_bound d r ε B ∧ primitive_tuple_difference_bound_1 d ε B ∧ root_distance_height_discriminant_bounds d ε B ∧
  monic_root_distance_upper_bound d ε B ∧ rational_root_approximation_lower_bound d ε B⁻¹ ∧ (∀ m, m ∣ d → d < m * (d - 2) → valuation_family_property d m r ε B) ∧
    (3 ≤ d → coprime_pair_height_bound_of_homogenized_value d ε B ∧ binary_form_solution_log_bound d ε B ∧ ∀ m, 0 < m → binary_form_power_solution_height_bound d m ε B)

def denominator_number_field_valuation_condition : Prop := ∀ g d : ℕ, d ≤ g → global_valuation_condition_5 d g (1 / (g + 1)) (ack 16 (g + 5))

def number_field_valuation_condition_16 : Prop := ∀ g d : ℕ, d ≤ g → local_valuation_condition_4 d (1 / (g + 1)) (ack 16 (g + 5))

theorem exists_common_homogeneous_denominator : (FieldPointFunctor ↔ ∀ d r, ∀ ε > 0, ∃ B, vector_height_discriminant_bound d r ε B) ∧
    (sharp_mordell_condition ↔ ∀ d r, ∀ ε > 0, ∃ B, root_vector_height_bound d r ε B) ∧ (primitive_tuple_difference_bound ↔ ∀ d, ∀ ε > 0, ∃ B, primitive_tuple_difference_bound_1 d ε B) ∧
    (sharp_mordell_bound_5 ↔ ∀ d, ∀ ε > 0, ∃ B, root_distance_height_discriminant_bounds d ε B) ∧ (sharp_mordell_conjecture_7 ↔ ∀ d, ∀ ε > 0, ∃ B, monic_root_distance_upper_bound d ε B) ∧
    (Roth_1 ↔ ∀ d, ∀ ε > 0, ∃ c > 0, rational_root_approximation_lower_bound d ε c) ∧ (sharp_mordell_statement ↔ ∀ d, 3 ≤ d → ∀ ε > 0, ∃ B, coprime_pair_height_bound_of_homogenized_value d ε B) ∧
    (binary_form_solution_log_bound_1 ↔ ∀ d, 3 ≤ d → ∀ ε > 0, ∃ B, binary_form_solution_log_bound d ε B) ∧
    (polynomial_condition_over_number_fields_2 ↔ ∀ d m r, m ∣ d → d < m * (d - 2) → ∀ ε > 0, ∃ B, valuation_family_property d m r ε B) ∧
    (binary_form_power_value_height_bound ↔ ∀ d m, 3 ≤ d → 0 < m → ∀ ε > 0, ∃ B, binary_form_power_solution_height_bound d m ε B) :=
  ⟨.rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl⟩

end w_arith.PolynomialLinearAlgebra_1
