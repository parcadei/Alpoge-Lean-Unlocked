import P.AuxiliaryPolynomialRelations_M09725
import P.BinaryFormShearLaws_M99866

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
open NumberField Module MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open Ari_102.Pri_101.PrimeSupport_2 (ex)

def number_field_height_constant_1 (F : Type) [Field F] [NumberField F] : ℝ := Real.log (3 * degree_exponential_bound F)

def number_field_rank_parameter (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log (finrank ℚ F) + log_discriminant F

def integral_polynomial_value {F : Type} [Field F] [NumberField F] {r : ℕ} (j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (z : polynomial_parameter_space_1 r → 𝓞 F) : 𝓞 F :=
  eval ![z (.inl 0), z (.inl 1)] (binary_polynomial_component j G)

def shifted_polynomial_field_degree_condition : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ log_discriminant F ∧ 2 ≤ degree_exponential_bound F ∧
  number_field_height_constant_1 F ≤ 2 * number_field_rank_parameter F ∧ 1 ≤ number_field_rank_parameter F ∧
  ∀ q : ℕ, Real.log (2 * (finrank ℚ F + q + 1)) ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log (q + 1))

def shifted_number_field_polynomial_relation : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 → y ≠ 0 →
  0 ≤ log_residue_norm x ∧ log_residue_norm x ≤ lie_hom_of_commutator x ∧ log_residue_norm (x * y) = log_residue_norm x + log_residue_norm y ∧
  (∀ k : ℕ, log_residue_norm (x ^ k) = k * log_residue_norm x) ∧
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * log_residue_norm x

def log_degree_sum_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (H : ℝ), 2 ≤ r → 0 ≤ H →
  Real.log (2 * (finrank ℚ F + q + 1)) ≤ number_field_height_bound_3 q r F H

def exists_small_integral_coordinates : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ b₁ : 𝓞 F, b₁ ≠ 0 ∧ a₁ * b = b₁ * a ∧
    (∀ w : InfinitePlace F, degree_exponential_bound F * Real.exp (AbcStatement_1.ht ((a : F) / b)) ≤ max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * degree_exponential_bound F * Real.exp (AbcStatement_1.ht ((a : F) / b))) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, b₁}) : ℝ) ≤ finrank ℚ F * number_field_height_constant_1 F

def shifted_relation_arithmetic_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ β ζ s₀ : 𝓞 F, ζ * β = s₀ ∧ s₀ ≠ 0 ∧ lie_hom_of_commutator s₀ ≤ 2 * number_field_height_constant_1 F ∧
    r * lie_hom_of_commutator β ≤ lie_hom_of_commutator y - log_residue_norm y + r * number_field_height_constant_1 F ∧ lie_hom_of_commutator (y * ζ ^ r) ≤ log_residue_norm y + 2 * r * number_field_height_constant_1 F

def arithmetic_polynomial_bound_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n₀ y' : 𝓞 F), n₀ ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ n₀ * y = (∏ j, u j ^ ex r j) * y' ∧
    lie_hom_of_commutator n₀ ≤ (r ^ 4 + 1) * number_field_height_constant_1 F ∧ lie_hom_of_commutator y' ≤ lie_hom_of_commutator y + (r ^ 4 + 1) * number_field_height_constant_1 F ∧
    (∀ j, lie_hom_of_commutator (u j) ≤ log_residue_norm y + number_field_height_constant_1 F) ∧ lie_hom_of_commutator (∏ j, u j ^ (ex r j - 1)) ≤ log_residue_norm y + r ^ 4 * number_field_height_constant_1 F ∧
    (1 - 2 / (r : ℝ)) * log_residue_norm y - w_arith.F.log_ideal_norm (Ideal.span {y}) / finrank ℚ F ≤
      log_residue_norm (∏ j, u j ^ (ex r j - 1)) ∧
    ∀ (w : InfinitePlace F) j, 1 ≤ w (u j : F)

def small_bezout_coefficients : Prop := ∀ (F : Type) [Field F] [NumberField F] (β ζ s₀ φ : 𝓞 F), ζ * β = s₀ → φ ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (φ : F)) → ∃ ζ' ρ' : 𝓞 F, ζ' * β + ρ' * φ = s₀ ∧
    lie_hom_of_commutator ζ' ≤ lie_hom_of_commutator φ + number_field_height_constant_1 F ∧ lie_hom_of_commutator ρ' ≤ lie_hom_of_commutator β + lie_hom_of_commutator s₀ + number_field_height_constant_1 F

def bounded_bezout_relation : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (x : F)) →
  Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * number_field_height_constant_1 F →
  ∃ s' t' M : 𝓞 F, s' * x + t' * y = M ∧ M ≠ 0 ∧ lie_hom_of_commutator M ≤ 2 * number_field_height_constant_1 F ∧ lie_hom_of_commutator t' ≤ lie_hom_of_commutator x + number_field_height_constant_1 F ∧
    lie_hom_of_commutator s' ≤ lie_hom_of_commutator y + 3 * number_field_height_constant_1 F

def arithmetic_degree_condition_1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ)
  (a b : 𝓞 F), G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 →
  eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ AbcStatement_1.ht ((a : F) / b) →
  ∃ (j : ℕ) (x y : 𝓞 F), j ≤ finrank ℚ F + q ∧ (x - j * y) * b = y * a ∧ y ≠ 0 ∧
    eval ![0, 1] (binary_polynomial_component j G) ≠ 0 ∧ eval ![x, y] (binary_polynomial_component j G) ≠ 0 ∧
    (∀ w : InfinitePlace F, 1 ≤ w (x : F) ∧
      AbcStatement_1.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (x : F))) ∧
    lie_hom_of_commutator x ≤ AbcStatement_1.ht ((a : F) / b) + number_field_height_constant_1 F + Real.log (finrank ℚ F + q + 1) ∧
    lie_hom_of_commutator y ≤ AbcStatement_1.ht ((a : F) / b) + number_field_height_constant_1 F ∧
    Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * number_field_height_constant_1 F ∧
    lie_hom_of_commutator (eval ![x, y] (binary_polynomial_component j G)) ≤ H + Real.log (q + 1) + q * (AbcStatement_1.ht ((a : F) / b) + number_field_height_constant_1 F) ∧
    w_arith.F.log_ideal_norm (Ideal.span {eval ![x, y] (binary_polynomial_component j G)}) / finrank ℚ F ≤ local_polynomial_height_1 q G a b + number_field_height_constant_1 F ∧
    ∀ i, lie_hom_of_commutator ((binary_polynomial_component j G).coeff i) ≤ H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)

structure ShiftedPolynomialRelations {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H h N : ℝ)
    (j : ℕ) (z : polynomial_parameter_space_1 r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (witt_lift_of_bivariate_polynomial r K (binary_polynomial_component j G) s₀ n₀ M i) = 0
  shift : j ≤ finrank ℚ F + q
  lead : eval ![0, 1] (binary_polynomial_component j G) ≠ 0
  value_ne_zero_iff_is_unit_at : integral_polynomial_value j G z ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  coeff : ∀ i, lie_hom_of_commutator ((binary_polynomial_component j G).coeff i) ≤ H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)
  const : lie_hom_of_commutator s₀ ≤ 2 * number_field_height_constant_1 F ∧ lie_hom_of_commutator n₀ ≤ (r ^ 4 + 1) * number_field_height_constant_1 F ∧ lie_hom_of_commutator M ≤ 2 * number_field_height_constant_1 F
  value : lie_hom_of_commutator (integral_polynomial_value j G z) ≤ H + Real.log (q + 1) + q * (h + number_field_height_constant_1 F)
  point : lie_hom_of_commutator (z (.inl 0)) ≤ h + number_field_height_constant_1 F + Real.log (finrank ℚ F + q + 1) ∧ lie_hom_of_commutator (z (.inl 1)) ≤ h + number_field_height_constant_1 F ∧
    h - Real.log (2 * (finrank ℚ F + q + 1)) ≤ log_residue_norm (z (.inl 0))
  unit : r * lie_hom_of_commutator (z (.inl 2)) ≤ lie_hom_of_commutator (integral_polynomial_value j G z) - log_residue_norm (integral_polynomial_value j G z) + r * number_field_height_constant_1 F ∧
    lie_hom_of_commutator (z (.inl 3)) ≤ log_residue_norm (integral_polynomial_value j G z) + 2 * r * number_field_height_constant_1 F
  local_exponent_sum_sub_correction : K * log_residue_norm (z (.inl 0)) + ((1 - 2 / (r : ℝ)) * log_residue_norm (integral_polynomial_value j G z) - N - number_field_height_constant_1 F) ≤
    log_residue_norm (z (.inl 7))
  arithmetic_polynomial_spec : lie_hom_of_commutator (z (.inl 7)) ≤ K * lie_hom_of_commutator (z (.inl 0)) + log_residue_norm (integral_polynomial_value j G z) + r ^ 4 * number_field_height_constant_1 F
  sizes : lie_hom_of_commutator (z (.inl 4)) ≤ lie_hom_of_commutator (z (.inl 7)) + number_field_height_constant_1 F ∧ lie_hom_of_commutator (z (.inl 5)) ≤ lie_hom_of_commutator (z (.inl 2)) + 3 * number_field_height_constant_1 F ∧
    lie_hom_of_commutator (z (.inl 6)) ≤ lie_hom_of_commutator (integral_polynomial_value j G z) + (r ^ 4 + 1) * number_field_height_constant_1 F ∧
    lie_hom_of_commutator (z (.inl 8)) ≤ lie_hom_of_commutator (z (.inl 1)) + 3 * number_field_height_constant_1 F ∧ lie_hom_of_commutator (z (.inl 9)) ≤ lie_hom_of_commutator (z (.inl 0)) + number_field_height_constant_1 F ∧
    ∀ i, lie_hom_of_commutator (z (.inr i)) ≤ log_residue_norm (integral_polynomial_value j G z) + number_field_height_constant_1 F

def arithmetic_height_condition_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (H : ℝ) (a b : 𝓞 F), 2 ≤ r → G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
  b ≠ 0 → eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ AbcStatement_1.ht ((a : F) / b) →
  ∃ (j : ℕ) (z : polynomial_parameter_space_1 r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
    ShiftedPolynomialRelations q r K G H (AbcStatement_1.ht ((a : F) / b)) (local_polynomial_height_1 q G a b) j z s₀ n₀ M

def number_field_poly_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (H h N : ℝ) (j : ℕ) (z : polynomial_parameter_space_1 r → 𝓞 F) (s₀ n₀ M : 𝓞 F), 2 ≤ r → 0 ≤ H → number_field_height_bound_3 q r F H ≤ h →
  ShiftedPolynomialRelations q r K G H h N j z s₀ n₀ M →
  AuxiliaryPolynomialRelations_1 q r K (binary_polynomial_component j G) h N (log_residue_norm (integral_polynomial_value j G z)) (number_field_height_bound_3 q r F H) z s₀ n₀ M

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
