module
public import P.JacobianSystem_M69832
public import P.ProjectiveDifferentialForm_M39175
public import P.ValuationExtensionOfLocalConditions_M46951
public import P.FieldConditionOfIntegralHeightBounds_M25005
public import P.ArithmeticConditionOfMatrixBound_M97727
public import P.UniformModelCondition_M38986

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.RealPolynomialCoordinates

open NumberField IsDedekindDomain Height Module

def scale_growth_condition_1 (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < N g M ∧ uniform_level_condition g M hM (N g M)

def dedekind_estimate_1 (L : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < N g M ∧ 0 < b g M ∧ uniform_level_condition g M hM (N g M) ∧
      dedekind_height_threshold g M (b g M) ∧ uniform_degree_condition_1 g M hM ∧
      theta_degree_condition_2 g M hM (δ g M) ∧ positive_level_condition_1 g M hM

def auxiliary_size_bound_1 (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) (g M d : ℕ) : ℝ :=
  d * (Real.log ((N g M * (δ g M).factorial ^ (4 * g) : ℕ) : ℝ) -
    Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)))

def dedekind_uniform_estimate (L : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → ∀ d : ℕ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (K : Type) [Field K] [NumberField K] (i : K →+* ℂ) (y : Der_100 g M → K),
      finrank ℚ K = d → embedded_coordinate_condition i (theta_value_at_level M τ) y →
      (∃ ζ : K, IsPrimitiveRoot ζ (M ^ 2)) → period_relation_ideal_base_change K i τ M →
      ∀ (F : Type) [Field F] [Algebra K F] (ρ : MvPolynomial (Der_100 g M) K →ₐ[K] F),
        period_evaluation_compatible K i τ M F ρ → ∀ m : AffineFunctionFieldModel K (evaluation_field hM ρ) g, m.Regular_1 →
          m.lang_silverman_constant ≤ ((2 * logHeight y + C g M d : ℝ) : EReal)

def arithmetic_degree_constant (D d : ℕ) : ℝ :=
  D * d * (Real.log D + Real.log D.factorial)

def uniform_growth_bound (C : ℕ → ℕ → ℝ) : Prop :=
  ∀ D d : ℕ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L], finrank ℚ K = d → finrank K L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal →
        Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal) →
      Real.log |(discr L : ℝ)| ≤
        finrank K L * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) +
          C D d

def bounded_extension_unramified_away_from_factorial (D : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → 8 ∣ M → ∀ g d : ℕ, 0 < D M g d ∧
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety_1 K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (S : Finset (HeightOneSpectrum (𝓞 K))),
      finrank ℚ K = d → A.dim = g → Siegel_1 Ω → A.is_abelian_period_matrix σ Ω →
      (∀ w ∉ S, A.local_reduction_condition_2 w) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
        (j : L →ₐ[K] AlgebraicClosure ℚ) (i : L →+* ℂ) (y : Der_100 A.dim M → L),
        IsGalois K L ∧ finrank K L ≤ D M g d ∧ i.comp (algebraMap K L) = σ ∧
        embedded_coordinate_condition i (theta_value_at_level M Ω) y ∧ (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) ∧
        A.galois_fixes_torsion_over_embedding (4 * M ^ 2) j ∧ ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S →
          (((D M g d).factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal

def auxiliary_number_field_degree_bound (M g d : ℕ) : ℕ :=
  ((4 * M ^ 2) ^ (2 * g)).factorial * (d * (4 * M ^ 2)) + 4 * M ^ 2

def uniform_log_discriminant_norm_bound (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g n d : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety_1 K),
    finrank ℚ K = d → A.dim = g → A.admits_siegel_period_matrix →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.local_reduction_condition_2 w) →
    ∀ m : AffineFunctionFieldModel K A.coordinate_field_of_two_families g, m.Regular_1 →
      m.lang_silverman_constant ≤ (((g + 1 / (n + 1 : ℝ)) *
        (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) + C g n d : ℝ) :
          EReal)

def dedekind_degree_bound_of_functions (M₀ : ℕ → ℕ → ℕ) (h_arg_1317 : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ)
    (ConvexCoordinateChart : ℕ → ℕ → ℝ) (g n d : ℕ) : ℕ :=
  ⌈(g + 1 / (n + 1 : ℝ)) * |ConvexCoordinateChart (D (8 * M₀ g n) g d) d| +
    ∑ d' ∈ Finset.range (D (8 * M₀ g n) g d * d + 1), (h_arg_1317 g n (8 * M₀ g n) d' : ℝ)⌉₊

def dedekind_field_condition_68 : Prop :=
  ∀ (L R : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ), dedekind_estimate_1 L N δ b →
    (∀ g, 0 < R g) → (∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → uniform_model_condition g M hM) →
      dedekind_uniform_estimate (fun g => L g * R g) (auxiliary_size_bound_1 N δ b)

def number_field_local_bound_5 : Prop := uniform_growth_bound arithmetic_degree_constant

def dedekind_field_degree_bound : Prop := bounded_extension_unramified_away_from_factorial auxiliary_number_field_degree_bound

def dedekind_ideal_condition_8 : Prop :=
  ∀ (M₀ : ℕ → ℕ → ℕ) (h_arg_1317 : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (ConvexCoordinateChart : ℕ → ℕ → ℝ),
    uniform_polynomial_bound_condition M₀ h_arg_1317 → bounded_extension_unramified_away_from_factorial D → dedekind_field_domain_condition →
      lang_silverman_constant_base_change_le → uniform_growth_bound ConvexCoordinateChart → integral_coordinate_mem_base_field_range →
        theta_period_matrix_criterion → uniform_log_discriminant_norm_bound (dedekind_degree_bound_of_functions M₀ h_arg_1317 D ConvexCoordinateChart)

end w_arith.AbelianHeights_1.RealPolynomialCoordinates
