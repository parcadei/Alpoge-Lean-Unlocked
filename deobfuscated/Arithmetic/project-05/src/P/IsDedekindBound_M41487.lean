module
public import P.FgAdjoinAndIsTranscendenceBasis_M24409

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField IsDedekindDomain Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1

def uniform_global_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (P : F[X]) (n : ℕ) (b : ℝ) (x : F), P.natDegree ≤ n →
    (∀ k, ht (P.coeff k) ≤ b) → ht (P.eval x) ≤ n * ht x + (n + 1) * (b + 1)

def arithmetic_place_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : ℚ) (g : ℕ),
    (rational_parameter_condition g q → ht (q : F) ≤ g) ∧ (ht (q : F) ≤ g → rational_parameter_condition (3 ^ g) q)

def dedekind_uniformity : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (P : F[X])
    (n : ℕ) (b : ℝ) (ρ : L), P ≠ 0 → P.natDegree ≤ n → (∀ k, ht (P.coeff k) ≤ b) →
      aeval ρ P = 0 → ht ρ ≤ 2 * (n + 1) * b + 1

def valuation_condition_on_number_fields_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Y : Finset F) (b : ℝ), (∀ y ∈ Y, ht y ≤ b) →
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), finite_prime_weight S ≤ 2 * Y.card * b ∧
      ∀ v ∉ S, ∀ y ∈ Y, y ≠ 0 → v.valuation F y = 1

def exists_mul_vec_solution_height_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (M : Matrix ι κ F) (c : ι → F) (b : ℝ), 0 ≤ b → (∀ i j, ht (M i j) ≤ b) →
      (∀ i, ht (c i) ≤ b) → (∃ x, M.mulVec x = c) → ∃ x, M.mulVec x = c ∧
        ∀ j, ht (x j) ≤ (8 * ((Fintype.card κ : ℝ) + 1)) ^ Fintype.card ι * (b + 1)

def uniform_local_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Multiset F) (b : ℝ), 0 ≤ b → (∀ r ∈ s, ht r ≤ b) →
    ∀ k, ht ((s.map fun r => X - C r).prod.coeff k) ≤ 2 ^ s.card * (b + 1)

def number_field_uniformity_hypothesis : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι]
    (p : ι → MvPolynomial (Fin 2) F) (n : ℕ) (b : ℝ), 0 ≤ b → (∀ j, (p j).totalDegree ≤ n) →
      (∀ j m, ht ((p j).coeff m) ≤ b) → Real.log (max (Height.mulHeightBound p) 1) ≤
        finrank ℚ F * (((n : ℝ) + 1) ^ 2 * (1 + Fintype.card ι * b))

def prime_weight_growth_condition (G : ℕ → ℕ) : Prop :=
  ∀ (g k : ℕ) (F : Type) [Field F] [NumberField F] (A B D : F[X]), k ≤ g → polynomial_growth_in_rational_combinations g A →
    polynomial_growth_in_rational_combinations g B → polynomial_growth_in_rational_combinations g D →
    (∃ u v : F[X], u.natDegree ≤ k ∧ v.natDegree ≤ k ∧ u * A + v * B = D) →
      ∃ u v : F[X], u.natDegree ≤ k ∧ v.natDegree ≤ k ∧ polynomial_growth_in_rational_combinations (G g) u ∧
        polynomial_growth_in_rational_combinations (G g) v ∧ u * A + v * B = D

def dedekind_sequence_condition : Prop := ∀ G G', Lift G G' → exists_mul_vec_solution_height_bound → prime_weight_growth_condition G'

def bounded_polynomial_bezout_coefficients (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (A B : F[X]), polynomial_growth_in_rational_combinations g A →
    polynomial_growth_in_rational_combinations g B → IsCoprime A B →
      ∃ u v : F[X], polynomial_growth_in_rational_combinations (G g) u ∧ polynomial_growth_in_rational_combinations (G g) v ∧ u * A + v * B = 1

def local_degree_growth_condition (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (A q : F[X]), A ≠ 0 → polynomial_growth_in_rational_combinations g A →
    polynomial_growth_in_rational_combinations g (A * q) → polynomial_growth_in_rational_combinations (G g) q

def dedekind_uniformity_condition_4 : Prop :=
  ∀ G G', Lift G G' → prime_weight_growth_condition G → bounded_polynomial_bezout_coefficients G' ∧ local_degree_growth_condition G'

def is_dedekind_bound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (P Q : F[X]), P ≠ 0 → polynomial_growth_in_rational_combinations g P →
    Q.Monic → Q ∣ P → polynomial_growth_in_rational_combinations (G g) Q

def dedekind_finiteness_condition_1 : Prop :=
  ∀ G G', Lift G G' → dedekind_uniformity → uniform_local_condition → is_dedekind_bound G'

def uniform_scaled_minpoly_condition (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (α : F), finrank ℚ F ≤ g → ht α ≤ g →
    ∃ (f : ℤ[X]) (c : ℚ), c ≠ 0 ∧ genus_polynomial_condition_1 (G g) f ∧
      f.map (Int.castRingHom ℚ) = C c * minpoly ℚ α

def uniform_field_bound_of_lift : Prop := ∀ G G', Lift G G' → uniform_scaled_minpoly_condition G'

def bounded_separable_integer_multiple (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (P : F[X]), finrank ℚ F ≤ g →
    polynomial_growth_in_rational_combinations g P → P.Separable → ∃ f : ℤ[X], genus_polynomial_condition_1 (G g) f ∧
      (f.map (Int.castRingHom ℚ)).Separable ∧ P ∣ f.map (Int.castRingHom F)

def dedekind_lift_condition : Prop :=
  ∀ G G', Lift G G' → dedekind_uniformity → uniform_scaled_minpoly_condition G → bounded_separable_integer_multiple G'

def uniform_bounded_height_cardinality_bound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    {x : F | ht x ≤ g}.encard ≤ G g

def has_continuous_derivative : Prop := ∀ G G', Lift G G' → uniform_scaled_minpoly_condition G → uniform_bounded_height_cardinality_bound G'

def prime_growth_condition (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (P : MvPolynomial (Fin 2) F)
    (Q : Fin 2 → MvPolynomial (Fin 2) F), genus_condition g P → (∀ i, genus_condition g (Q i)) →
      genus_condition (G g) (MvPolynomial.bind₁ Q P)

def number_field_orbit_condition : Prop := ∀ G G', Lift G G' → prime_growth_condition G'

def dedekind_sequence_bound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (Q : MvPolynomial (Fin 2) ℚ), Q ≠ 0 → Q.totalDegree ≤ g →
    (∀ m, rational_parameter_condition g (Q.coeff m)) → ∀ t : Fin 2 → ℚ, MvPolynomial.eval t Q = 0 →
      Exceptional_1 (G g) t

def dedekind_growth_condition_11 : Prop := ∀ G G', Lift G G' → dedekind_sequence_bound G'

def field_bound_from (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (P : F[X]), g₀ ≤ g → polynomial_growth_in_rational_combinations g P → P.Separable → ∀ x : F, P.eval x ≠ 0 →
    ((P.natDegree : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ polynomial_value_height_1 P x + G g

def field_bound_of_lift_and_solution_bound : Prop :=
  ∀ G G', Lift G G' → uniform_global_condition → dedekind_uniformity → bounded_separable_integer_multiple G → local_degree_growth_condition G →
    ∀ (F : Type) [Field F] [NumberField F] (g₀ : ℕ), finrank ℚ F ≤ g₀ → field_solution_bound F G g₀ →
      field_bound_from F G' g₀

def number_field_growth_condition_3 (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (R : Finset F), g₀ ≤ g → R.card ≤ g → (∀ ρ ∈ R, ht ρ ≤ g) → ∀ x ∉ R,
    ((R.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ finite_set_proximity R x + G g

def dedekind_family_condition : Prop :=
  ∀ G G', Lift G G' → uniform_local_condition → ∀ (F : Type) [Field F] [NumberField F] (g₀ : ℕ),
    field_bound_from F G g₀ → number_field_growth_condition_3 F G' g₀

def dedekind_ideal_condition_58 : Prop :=
  ∀ A : ℕ → ℕ → ℕ → ℕ → ℕ,
    (Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2) → Computable (specialize_arithmetic_bound A)

def dedekind_extension_condition_89 : Prop :=
  ∀ G : ℕ → ℕ, Computable G → (∀ k, Computable (unimodular_lift_bound_2 G k)) ∧ Computable (jump_1 G)

end Corollaries_1.NumberFieldPolynomials_4
