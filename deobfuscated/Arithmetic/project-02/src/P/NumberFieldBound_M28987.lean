import P.SmallIntegralBasis_M83699

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField MvPolynomial Module IsDedekindDomain

def ring_element_condition_1 {R : Type} [CommRing R] (m : ℕ) (z : R) : Prop :=
  ∀ (r : ℕ) (s : Fin r → R), Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P) →
    ∃ P : MvPolynomial (Fin r) ℤ, ∀ μ : Fin r →₀ ℕ, μ.degree < m →
      (aeval (fun i => (C (s i) + X i : MvPolynomial (Fin r) R)) P).coeff μ = (C z : MvPolynomial (Fin r) R).coeff μ

def number_field_bound_1 (m : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  40 * m ^ 3 * ((1 + Real.log (finrank ℚ F)) ^ 2 + log_discriminant F)

def distinguished_ideal_1 (F : Type) [Field F] [NumberField F] : Ideal (𝓞 F) :=
  differentIdeal ℤ (𝓞 F) * (differentIdeal ℤ (𝓞 F)).radical

def dedekind_ideal_condition_4 : Prop := ∀ (R : Type) [CommRing R] (m : ℕ), (∀ c : ℤ, ring_element_condition_1 m (c : R)) ∧
  (∀ x y : R, ring_element_condition_1 m x → ring_element_condition_1 m y → ring_element_condition_1 m (x + y) ∧ ring_element_condition_1 m (x - y) ∧ ring_element_condition_1 m (x * y)) ∧
  ∀ (m' : ℕ) (x : R), m' ≤ m → ring_element_condition_1 m x → ring_element_condition_1 m' x

def different_smul_kaehler_d_eq_zero : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ x : 𝓞 F), δ ∈ differentIdeal ℤ (𝓞 F) →
  δ • KaehlerDifferential.D ℤ (𝓞 F) x = 0

def dedekind_specialization_condition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (δ x : 𝓞 F), δ ∈ differentIdeal ℤ (𝓞 F) →
  ring_element_condition_1 m (δ ^ m ^ 3 * x)

def vanishing_differential_condition_1 : Prop := ∀ (R : Type) [CommRing R] (x : R), KaehlerDifferential.D ℤ R x = 0 → ring_element_condition_1 2 x

def has_prime_decomposition : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F),
  (∀ (v : HeightOneSpectrum (𝓞 F)) (e : ℕ), v.asIdeal ^ e ∣ distinguished_ideal_1 F → ¬ v.asIdeal ^ (e + 1) ∣ distinguished_ideal_1 F →
    ∃ (y : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ (e - 1) ∧ 0 < N ∧ x - y ^ N ∈ v.asIdeal ^ e) →
  KaehlerDifferential.D ℤ (𝓞 F) x = 0

end w_arith.AllDegreesForm_1
