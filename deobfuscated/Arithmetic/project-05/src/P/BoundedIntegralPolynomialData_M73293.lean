module
public import P.PlanarSetCondition_M77892

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField IsDedekindDomain Module Polynomial AbcStatement_1

section Defs

variable {F : Type} [Field F] [NumberField F]

def field_element_size_1 (y : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F y),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def field_element_size (y : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F y ≤ WithZero.exp (-2)),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def automorphism_set_condition_1 (τ : F ≃ₐ[ℚ] F) (T : Set F) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∃ q : ℚ, (x - y) * τ (x - y) = (q : F) ^ 2

open scoped Classical in
def conjugate_coordinate_set (τ : F ≃ₐ[ℚ] F) {n : ℕ} (p : Fin n → F) : Finset F :=
  Finset.univ.image p ∪ Finset.univ.image (fun i => τ (p i))

open scoped Classical in
def rational_polynomial_of_tuple {n : ℕ} (p : Fin n → F) : ℚ[X] :=
  ∏ m ∈ Finset.univ.image (fun i => minpoly ℚ (p i)), m

def conjugate_polynomial_condition (τ : F ≃ₐ[ℚ] F) (T : Set F) (p : Fin 100 → F) (P : MvPolynomial (Fin 2) F) :
    Prop :=
  automorphism_set_condition_1 τ T ∧ Function.Injective p ∧ (∀ i, p i ∈ T) ∧
    ∀ i, MvPolynomial.eval ![p i, τ (p i)] P = 0

end Defs

def arithmetic_parameter_condition_3 (D m : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → ¬ (p : ℤ) ∣ D → (p : ℤ) ^ 2 ∣ m

def integer_polynomial_cutoff_condition (g : ℤ[X]) (J : ℕ) : Prop :=
  ∀ i < J, g.eval (i : ℤ) ≠ 0 ∧ arithmetic_parameter_condition_3 g.discr (g.eval (i : ℤ))

def rational_auxiliary_polynomial_1 (J : ℕ) : ℚ[X] := ∏ i ∈ Finset.range J, (X - C (i : ℚ))

def prime_ideal_bound_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → field_element_size y ≤ ht y / 2

def field_element_size_le_height : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), field_element_size_1 y ≤ ht y

def int_cast_height_weight_le_log_abs : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℤ), n ≠ 0 →
    tuple_height_weight (n : F) ≤ Real.log |(n : ℝ)|

def ht_sub_le_add_log_two : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x y : F), ht (x - y) ≤ ht x + ht y + Real.log 2

def nat_cast_height_le_log_succ : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), ht (n : F) ≤ Real.log (n + 1)

def dedekind_local_bound_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), 0 ≤ ht x

def conjugate_point_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (φ : F →+* ℂ) (x : F), Real.log (max 1 ‖φ x‖) ≤ finrank ℚ F * ht x

def dedekind_height_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (x : F), ht (τ x) = ht x

def dedekind_integrality_condition_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (P : MvPolynomial (Fin 2) F), ∃ C : ℝ, ∀ z w : F,
    ht (MvPolynomial.eval ![z, w] P) ≤ P.totalDegree * (ht z + ht w) + C

def dedekind_prime_condition_22 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (g : ℤ[X]) (x : F) (i : ℤ) (v : HeightOneSpectrum (𝓞 F)), g.Monic → aeval x g = 0 →
    g.eval i ≠ 0 → arithmetic_parameter_condition_3 g.discr (g.eval i) → v.valuation F (x - (i : F)) < 1 →
      v.valuation F (g.discr : F) = 1 → v.valuation F (x - (i : F)) ≤ WithZero.exp (-2)

def auxiliary_poly_separable_and_degree : Prop :=
  ∀ J : ℕ, (rational_auxiliary_polynomial_1 J).Separable ∧ (rational_auxiliary_polynomial_1 J).natDegree = J

def conjugate_height_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (g : ℤ[X]) (x : F) (J : ℕ), g.Monic → g.discr ≠ 0 → aeval x g = 0 →
    integer_polynomial_cutoff_condition g J →
    projective_height_1 (rational_auxiliary_polynomial_1 J) x ≤
      Real.log |(g.discr : ℝ)| + ∑ i ∈ Finset.range J, ht (x - (i : F)) / 2

def local_arithmetic_condition_3 : Prop :=
  prime_ideal_bound_condition → int_cast_height_weight_le_log_abs → dedekind_prime_condition_22 → conjugate_height_condition

def conjugate_set_condition : Prop :=
  ∀ d J : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d → ∀ (g : ℤ[X]) (x : F), g.Monic → g.discr ≠ 0 →
    aeval x g = 0 → integer_polynomial_cutoff_condition g J → ((J : ℝ) / 2 - 2) * ht x ≤
      Real.log |(g.discr : ℝ)| + Real.log |(NumberField.discr F : ℝ)| / d + C

def global_arithmetic_condition_1 : Prop :=
  differential_exactness_dedekind_prime_condition → auxiliary_poly_separable_and_degree → conjugate_height_condition → ht_sub_le_add_log_two → nat_cast_height_le_log_succ →
    conjugate_set_condition

def log_discr_bound_of_integral_generator : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F) (B : ℝ), 1 ≤ B → IsIntegral ℤ x →
    IntermediateField.adjoin ℚ ({x} : Set F) = ⊤ →
    (∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) →
      Real.log |(NumberField.discr F : ℝ)| ≤
        finrank ℚ F * ((finrank ℚ F : ℝ) - 1) * Real.log (2 * B)

def dedekind_norm_condition_3 : Prop :=
  ∀ (g : ℤ[X]) (B : ℝ), g.Monic → 1 ≤ B →
    (∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ B) →
    Real.log |(g.discr : ℝ)| ≤ g.natDegree * ((g.natDegree : ℝ) - 1) * Real.log (2 * B)

def polynomial_degree_bound_condition_1 : Prop :=
  ∀ r : ℕ, ∃ J : ℕ, ∃ B : ℝ, ∀ g : ℤ[X], g.Monic → g.natDegree ≤ r →
    g.discr ≠ 0 →
    integer_polynomial_cutoff_condition g J → ∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ B

def polynomial_degree_bound_of_valuation_chain : Prop :=
  conjugate_set_condition → conjugate_point_condition_1 → dedekind_local_bound_condition → log_discr_bound_of_integral_generator →
    dedekind_norm_condition_3 →
    polynomial_degree_bound_condition_1

def conjugate_curve_condition : Prop :=
  ∀ (r : ℕ) (B : ℝ),
    {g : ℤ[X] | g.Monic ∧ g.natDegree ≤ r ∧
      ∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ B}.Finite

def dedekind_uniform_condition : Prop := ∀ (g : ℤ[X]) (k : ℤ), (g.comp (X + C k)).discr = g.discr

def separable_rat_map_iff_discr_ne_zero : Prop :=
  ∀ f : ℤ[X], f.Monic → ((f.map (Int.castRingHom ℚ)).Separable ↔ f.discr ≠ 0)

def prime_ideal_condition_49 : Prop :=
  polynomial_degree_bound_condition_1 → conjugate_curve_condition → dedekind_uniform_condition → separable_rat_map_iff_discr_ne_zero → uniform_nonpowerful_value_condition

def residue_field_condition_3 : Prop := separable_rat_map_iff_discr_ne_zero → uniform_nonpowerful_value_condition → buchi_integer_squares_conjecture

def conjugate_degree_condition : Prop :=
  ∀ f : ℤ[X], f.Monic → 1 ≤ f.natDegree →
    ∃ g : ℤ[X], g.Monic ∧ 1 ≤ g.natDegree ∧
    g.discr ≠ 0 ∧ g ∣ f ∧ f ∣ g ^ f.natDegree

def conjugate_bound_condition : Prop :=
  ∀ (r : ℕ) (f g : ℤ[X]) (k y : ℤ), g.Monic → 2 ≤ g.natDegree → g.discr ≠ 0 →
    f.natDegree = r → g ∣ f → f ∣ g ^ r → f.eval k = y ^ r → f.eval k ≠ 0 →
      arithmetic_parameter_condition_3 g.discr (g.eval k)

def integral_extension_condition_9 : Prop :=
  polynomial_degree_bound_condition_1 → conjugate_curve_condition → dedekind_uniform_condition → conjugate_degree_condition → conjugate_bound_condition →
    monic_power_values_force_shifted_power

def complex_set_condition_1 (S : Set ℂ) : Prop :=
  ∀ z ∈ S, ∀ w ∈ S, ∃ q : ℚ, ‖z - w‖ = (q : ℝ)

def conjugate_specialization_condition : Prop :=
  ∀ S : Set ℂ, complex_set_condition_1 S → ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧
    ∀ z ∈ S, MvPolynomial.eval ![z.re, z.im] P = 0

def BoundedIntegralPolynomialData : Prop :=
  ∀ S : Set ℂ, complex_set_condition_1 S →
    (∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 1 ∧
      ∀ z ∈ S, MvPolynomial.eval ![z.re, z.im] P = 0) ∨
    ∃ (K : IntermediateField ℚ ℂ) (a b : ℂ), finrank ℚ K = 2 ∧ a ≠ 0 ∧
      (∀ x ∈ K, starRingEnd ℂ x ∈ K) ∧ (∃ x ∈ K, starRingEnd ℂ x ≠ x) ∧
      (∀ z ∈ S, a * z + b ∈ K) ∧
      ∀ z ∈ S, ∀ w ∈ S,
        ∃ q : ℚ, a * (z - w) * starRingEnd ℂ (a * (z - w)) = (q : ℂ) ^ 2

def conjugate_arithmetic_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl → ∀ T : Set F,
    automorphism_set_condition_1 τ T → ∃ P : MvPolynomial (Fin 2) F, P ≠ 0 ∧
      ∀ x ∈ T, MvPolynomial.eval ![x, τ x] P = 0

def arithmetic_lifting_condition : Prop := BoundedIntegralPolynomialData → conjugate_arithmetic_condition → conjugate_specialization_condition

def dedekind_field_bound_condition : Prop := conjugate_specialization_condition → rational_distance_set_algebraicity

def arithmetic_approximation_condition_2 : Prop := rational_distance_set_algebraicity → planar_set_not_dense

def dedekind_ramification_condition_3 : Prop :=
  ∀ (F : Type) [Field F] (s : Finset (F × F)), s.card ≤ 100 → ∃ P : MvPolynomial (Fin 2) F,
    P ≠ 0 ∧ P.totalDegree ≤ 13 ∧ ∀ p ∈ s, MvPolynomial.eval ![p.1, p.2] P = 0

def prime_ideal_distribution_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl →
    ∀ (n : ℕ) (p : Fin n → F),
    (rational_polynomial_of_tuple p).Separable ∧ (rational_polynomial_of_tuple p).natDegree = (conjugate_coordinate_set τ p).card ∧
      ∀ z : F, aeval z (rational_polynomial_of_tuple p) = ∏ ρ ∈ conjugate_coordinate_set τ p, (z - ρ)

def dedekind_residue_condition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (τ : F ≃ₐ[ℚ] F) (v : HeightOneSpectrum (𝓞 F)) (w : F) (q : ℚ),
    w * τ w = (q : F) ^ 2 → v.valuation F w = WithZero.exp (-1) → v.valuation F (τ w) ≠ 1

def dedekind_extension_condition_78 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (P : MvPolynomial (Fin 2) F) (v : HeightOneSpectrum (𝓞 F)) (a b a' b' : F),
    (∀ m, v.valuation F (P.coeff m) ≤ 1) → v.valuation F a ≤ 1 → v.valuation F b ≤ 1 →
      v.valuation F a' ≤ 1 → v.valuation F b' ≤ 1 → v.valuation F (a - a') < 1 →
        v.valuation F (b - b') < 1 → MvPolynomial.eval ![a', b'] P = 0 →
          v.valuation F (MvPolynomial.eval ![a, b] P) < 1

open scoped Classical in
def quadratic_field_conjugate_height_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 →
    ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl →
    ∀ (T : Set F) (p : Fin 100 → F) (P : MvPolynomial (Fin 2) F), conjugate_polynomial_condition τ T p P →
      ∃ C : ℝ, ∀ z ∈ T, (∀ i, z ≠ p i ∧ z ≠ τ (p i)) → MvPolynomial.eval ![z, τ z] P ≠ 0 →
        projective_height_1 (rational_polynomial_of_tuple p) z ≤ field_element_size_1 z + field_element_size_1 (τ z) +
          tuple_height_weight (MvPolynomial.eval ![z, τ z] P) + ∑ i, ht (z - p i) / 2 +
            ∑ ρ ∈ conjugate_coordinate_set τ p \ Finset.univ.image p, ht (z - ρ) + C

def arithmetic_comparison_condition : Prop :=
  prime_ideal_bound_condition → tuple_height_weight_le_height → dedekind_residue_condition_2 → dedekind_extension_condition_78 →
    prime_ideal_distribution_condition_1 → quadratic_field_conjugate_height_bound

def conjugate_uniformity_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 →
    ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl →
    ∀ (T : Set F) (p : Fin 100 → F) (P : MvPolynomial (Fin 2) F), conjugate_polynomial_condition τ T p P →
      P.totalDegree ≤ 13 → ∃ C : ℝ, ∀ z ∈ T, (∀ i, z ≠ p i ∧ z ≠ τ (p i)) →
        MvPolynomial.eval ![z, τ z] P ≠ 0 → ht z ≤ C

def arithmetic_uniformity_condition_1 : Prop :=
  coordinate_height_condition_1 → quadratic_field_conjugate_height_bound → prime_ideal_distribution_condition_1 → field_element_size_le_height → tuple_height_weight_le_height →
    dedekind_integrality_condition_9 → dedekind_height_condition_1 → ht_sub_le_add_log_two → dedekind_local_bound_condition → conjugate_uniformity_condition

def arithmetic_reduction_condition_3 : Prop := dedekind_ramification_condition_3 → conjugate_uniformity_condition → conjugate_arithmetic_condition

end Corollaries_1
