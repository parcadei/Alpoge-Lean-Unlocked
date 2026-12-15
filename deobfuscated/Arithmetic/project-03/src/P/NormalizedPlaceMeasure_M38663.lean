module
public import P.AbelianVariety_M21423
public import P.ExistsUniformSiegelBound_M63948
public import P.GaloisExtensionCondition_M27534

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain Module Matrix AlgebraicGeometry Height

def prime_set_height (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) : ℝ :=
  (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K

def matrix_factorization_condition_1 {F : Type} [Field F] {A : AbelianVariety_1 F} {σ : F →+* ℂ} {G : ℕ}
    (u : (Fin A.dim → ℂ) →+ A.poi_100 σ) (τ : Matrix (Fin G) (Fin G) ℂ)
    (N : Matrix (Fin G) (Fin A.dim) ℂ) (R : Matrix (Fin A.dim) (Fin G) ℂ) : Prop :=
  (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
    (∀ m : Fin G ⊕ Fin G → ℤ, u (R *ᵥ fromCols τ 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
    ∀ v, u v = 0 ↔ ∃ m : Fin G ⊕ Fin G → ℤ, N *ᵥ v = fromCols τ 1 *ᵥ fun j => (m j : ℂ)

def height_one_prime_extension_condition_1 {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (w : HeightOneSpectrum (𝓞 K))
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) : Prop :=
  ∀ γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, (∀ x : K, γ x = x) →
    AbelianVariety_1.IsInertiaAt_1 w γ → ∀ x ∈ L, γ x = x

def NormalizedPlaceMeasure (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) : Prop :=
  ∀ γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, (∀ x : K, γ x = x) → ∀ x ∈ L, γ x ∈ L

def theta_height_bound_by_prime_set_height : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ 8 ∣ M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ,
    ∃ (D : ℕ) (C : ℝ), ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : AbelianVariety_1 K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.poi_100 σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.local_reduction_condition_2 w) → AbelianVariety_1.AbelianExponentialMap t u →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : Der_100 (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        Siegel_1 τ ∧ embedded_coordinate_condition i (theta_value_at_level M τ) y ∧ finrank ℚ L ≤ D ∧
          matrix_factorization_condition_1 u τ N R ∧
          2 * logHeight y / finrank ℚ L ≤ (8 * g + ε) * prime_set_height K S + C

def normalized_place_dedekind_condition : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ d : ℕ, ∃ D : ℕ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : AbelianVariety_1 K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.poi_100 σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.local_reduction_condition_2 w) → AbelianVariety_1.AbelianExponentialMap t u →
      ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : Der_100 (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        K ≤ L ∧ Siegel_1 τ ∧ embedded_coordinate_condition i (theta_value_at_level M τ) y ∧ finrank ℚ L ≤ D ∧
          matrix_factorization_condition_1 u τ N R ∧
          ∀ w ∉ S, ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → height_one_prime_extension_condition_1 w L

def log_root_discriminant_bound : Prop :=
  ∀ D d : ℕ, ∃ C : ℝ, ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    [NumberField L], K ≤ L → finrank ℚ K ≤ d → finrank ℚ L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w ∉ S, ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → height_one_prime_extension_condition_1 w L) →
      Real.log |(discr L : ℝ)| / finrank ℚ L ≤ prime_set_height K S + C

def ideal_height_condition_9 : Prop :=
  ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L], K ≤ L →
    ∃ L' : IntermediateField ℚ (AlgebraicClosure ℚ), L ≤ L' ∧ FiniteDimensional ℚ L' ∧
      finrank ℚ L' ≤ (finrank ℚ L).factorial ∧ NormalizedPlaceMeasure K L' ∧
      ∀ w : HeightOneSpectrum (𝓞 K), height_one_prime_extension_condition_1 w L → height_one_prime_extension_condition_1 w L'

def integral_model_condition : Prop :=
  ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] (h : K ≤ L),
    NormalizedPlaceMeasure K L →
      letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
      IsGalois K L

def finite_place_bound_3 : Prop :=
  ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L] (h : K ≤ L),
    NormalizedPlaceMeasure K L → ∀ w : HeightOneSpectrum (𝓞 K), height_one_prime_extension_condition_1 w L →
      letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
      Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal

def archimedean_height_condition_1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), n ≠ 0 →
    ∃ T : Finset (HeightOneSpectrum (𝓞 K)), (∀ w : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ w.asIdeal → w ∈ T) ∧
      ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ K * Real.log n

def dedekind_extension_condition_7 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
    Real.log |(discr F : ℝ)| / finrank ℚ F ≤ Real.log |(discr L : ℝ)| / finrank ℚ L

end w_arith.AbelianHeights_1
