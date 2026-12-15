import P.IsFractionFieldImage_M77875

section

noncomputable section
namespace ExplicitBounds_1.IntegralPolynomialModel
open MvPolynomial IntermediateField
structure ArithmeticSpecialization_1 (X b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) where
  Θ : integral_coordinate_family_1 s
  hΘ : arithmetic_point_condition X b Θ ∧ (minpoly (integral_parameter_space s) Θ).natDegree ≤ b
  χ : integral_coordinate_family_1 s →+* ℂ
  hχ : ∀ i, χ (restrict_derivation_to_int (MvPolynomial.X i)) = t i
  g₀ : ℤ
  hg : g₀ ≠ 0 ∧ g₀.natAbs ≤ X ^ b
  y : Fin d → integral_coordinate_family_1 s
  hy : ∀ i, (y i : integral_index_type s) ∈ (extension_index_2 s)⟮(Θ : integral_index_type s)⟯ ∧ arithmetic_point_condition X b (y i) ∧ χ (y i) = g₀ * c i
  ζ : integral_coordinate_family_1 s
  hζ : (ζ : integral_index_type s) ∈ (extension_index_2 s)⟮(Θ : integral_index_type s)⟯ ∧ ζ ^ d.factorial = 1 ∧
    IsPrimitiveRoot (χ ζ) d.factorial
  coords : ∀ j, ∃ P : MvPolynomial (Fin d) ℤ,
    aeval (fun i => (y i : integral_index_type s) / g₀) P = ((restrict_derivation_to_int (MvPolynomial.X j) : integral_coordinate_family_1 s) : integral_index_type s)

def is_field_bound (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S : RationalShadowApproximation X b s r (projective_coefficient_polynomial d x₀))
    (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)), Module.finrank ℚ F = d → s + r = d → 0 < d → 2 ≤ X → d ≤ b →
    Nonempty (ArithmeticSpecialization_1 X (G b) s d S.exists_embedding_tensor_retraction fun i => σ i x₀)

structure BoundedSimpleExtensionPresentation (X b : ℕ) {s : ℕ} {Φ : Type} (Θ : integral_coordinate_family_1 s)
    (f : Φ → (extension_index_2 s)⟮(Θ : integral_index_type s)⟯) where
  dl : integral_parameter_space s
  δ : integral_parameter_space s
  el : Φ → Polynomial (integral_parameter_space s)
  small : projective_point_field_condition X b dl ∧ projective_point_field_condition X b δ ∧ bounded_integral_polynomial X b (minpoly (integral_parameter_space s) Θ) ∧
    ∀ φ, bounded_integral_polynomial X b (el φ) ∧ bounded_integral_polynomial X b (minpoly (integral_parameter_space s) (Polynomial.aeval Θ (el φ)))
  ne : δ ≠ 0 ∧ dl ∣ δ
  rel : ∀ φ, ((restrict_derivation_to_int dl : integral_coordinate_family_1 s) : integral_index_type s) * (f φ : integral_index_type s) =
    (Polynomial.aeval Θ (el φ) : integral_coordinate_family_1 s)
  A : Type
  [ring : CommRing A]
  ι : A →+* (extension_index_2 s)⟮(Θ : integral_index_type s)⟯
  inj : Function.Injective ι
  T : Fin s → A
  x : Φ → A
  lift : (∀ i, ι (T i) = extension_index_element _ i) ∧ ∀ φ, ι (x φ) = f φ
  spec : ∀ (S : Type) [CommRing S] (T' : Fin s → S) (scale_eq_1 : S) (v : Φ → S), IsUnit (aeval T' dl) →
    (minpoly (integral_parameter_space s) Θ).eval₂ (aeval T').toRingHom scale_eq_1 = 0 →
    (∀ φ, aeval T' dl * v φ = (el φ).eval₂ (aeval T').toRingHom scale_eq_1) →
    IsUnit ((minpoly (integral_parameter_space s) Θ).derivative.eval₂ (aeval T').toRingHom scale_eq_1) ∧
    (∀ φ, (minpoly (integral_parameter_space s) (Polynomial.aeval Θ (el φ))).eval₂ (aeval T').toRingHom
      ((el φ).eval₂ (aeval T').toRingHom scale_eq_1) = 0) ∧
    ∃ ρ : A →+* S, (∀ i, ρ (T i) = T' i) ∧ ∀ φ, ρ (x φ) = v φ
  sep : ∀ χ : integral_coordinate_family_1 s →+* ℂ, χ (restrict_derivation_to_int δ) ≠ 0 → ∀ φ,
    ((minpoly (integral_parameter_space s) (Polynomial.aeval Θ (el φ))).map (χ.comp restrict_derivation_to_int)).Separable ∧
    ∀ c, ((minpoly (integral_parameter_space s) (Polynomial.aeval Θ (el φ))).map (χ.comp restrict_derivation_to_int)).IsRoot c →
      ∃ ϑ, ((minpoly (integral_parameter_space s) Θ).map (χ.comp restrict_derivation_to_int)).IsRoot ϑ ∧ c = (el φ).eval₂ (χ.comp restrict_derivation_to_int) ϑ

def optional_coordinate {s : ℕ} {K : extension_index s} {Adj_101 : Type} (v : Adj_101 → K) (β : Fin s → Option Adj_101)
    (i : Fin s) : K :=
  (β i).elim (extension_index_element K i) v

def lmul_charpoly_factorization_over_embeddings : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ))
      (x : F), Module.finrank ℚ F = d →
    ((Algebra.lmul ℚ F x).charpoly).map (algebraMap ℚ ℂ) = ∏ i, (Polynomial.X - Polynomial.C
    (σ i x))

def field_degree_condition_5 : Prop := lmul_charpoly_factorization_over_embeddings → sequence_predicate_principle prime_ideal_growth_condition

def number_ring_sequence_of_integral_extensions : Prop :=
  intermediate_field_integrality_2 → arithmetic_point_stability → intermediate_field_integrality_condition_3 → integral_extension_condition_2 → integral_subfield_condition_2 → intermediate_field_integrality_condition → integral_extension_condition_8 →
      integral_extension_condition_61 →
    sequence_predicate_principle is_number_ring_bound

end ExplicitBounds_1.IntegralPolynomialModel
