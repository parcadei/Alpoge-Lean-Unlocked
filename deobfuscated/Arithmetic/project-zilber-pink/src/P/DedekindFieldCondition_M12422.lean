module
public import P.AbelianVariety_M21423
public import P.GaloisExtensionCondition_M27534

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain Module MvPolynomial

def lang_silverman_bound_by_bad_primes : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∀ d : ℕ, ∃ C : ℝ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety_1 K),
      finrank ℚ K = d → A.dim = g → A.admits_siegel_period_matrix →
      ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.local_reduction_condition_2 w) →
      ∀ m : AffineFunctionFieldModel K A.coordinate_field_of_two_families g, m.Regular_1 →
        m.lang_silverman_constant ≤ (((g + ε) *
          (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) + C : ℝ) : EReal)

def dedekind_field_condition_94 : Prop :=
  ∀ M : ℕ, 0 < M → 8 ∣ M → ∀ g d : ℕ, ∃ D : ℕ, 0 < D ∧
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety_1 K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (S : Finset (HeightOneSpectrum (𝓞 K))),
      finrank ℚ K = d → A.dim = g → Siegel_1 Ω → A.is_abelian_period_matrix σ Ω →
      (∀ w ∉ S, A.local_reduction_condition_2 w) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
        (j : L →ₐ[K] AlgebraicClosure ℚ) (i : L →+* ℂ) (y : Der_100 A.dim M → L),
        IsGalois K L ∧ finrank K L ≤ D ∧ i.comp (algebraMap K L) = σ ∧
        embedded_coordinate_condition i (theta_value_at_level M Ω) y ∧ (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) ∧
        A.galois_fixes_torsion_over_embedding (4 * M ^ 2) j ∧ ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal →
          Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal

def dedekind_field_domain_condition : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety_1 K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ), Siegel_1 Ω → A.is_abelian_period_matrix σ Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : Der_100 A.dim M → L), i.comp (algebraMap K L) = σ →
      embedded_coordinate_condition i (theta_value_at_level M Ω) y → A.galois_fixes_torsion_over_embedding (4 * M ^ 2) j →
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (Der_100 A.dim M) L →ₐ[L] F)
      (φ : A.coordinate_field_of_two_families →+* evaluation_field hM ρ), period_evaluation_compatible L i Ω M F ρ ∧
      IsCompositum_1 (algebraMap K L) (algebraMap K A.coordinate_field_of_two_families)
        (algebraMap L (evaluation_field hM ρ)) φ

def dedekind_field_extension_condition : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum_1 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ m : AffineFunctionFieldModel K E g, ∃ m' : AffineFunctionFieldModel L E' g,
      (∀ j, (m'.coord j : E') = φ (m.coord j)) ∧ (m'.coeff : E') = φ m.coeff ∧
      ∀ s : L →+* ℂ, m'.archimedean_contribution s = m.archimedean_contribution (s.comp (algebraMap K L))

def sum_restricted_embeddings_eq_finrank_mul_sum : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (f : (K →+* ℂ) → ℝ),
    ∑ s : L →+* ℂ, f (s.comp (algebraMap K L)) = (finrank K L : ℝ) * ∑ s : K →+* ℂ, f s

def height_threshold_le_finrank_mul : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum_1 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ (m : AffineFunctionFieldModel K E g) (m' : AffineFunctionFieldModel L E' g), m.Regular_1 → m'.Regular_1 →
      (∀ j, (m'.coord j : E') = φ (m.coord j)) → (m'.coeff : E') = φ m.coeff →
      m'.height_threshold_1 ≤ ((finrank K L : ℝ) : EReal) * m.height_threshold_1

def local_height_base_change_ramification_inertia : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum_1 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ (m : AffineFunctionFieldModel K E g) (m' : AffineFunctionFieldModel L E' g), m.Regular_1 → m'.Regular_1 →
      (∀ j, (m'.coord j : E') = φ (m.coord j)) → (m'.coeff : E') = φ m.coeff →
      ∀ (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)),
        w'.asIdeal.under (𝓞 K) = w.asIdeal →
        m'.local_height_contribution w' = (((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) :
          EReal) * m.local_height_contribution w

def dedekind_number_field_condition_2 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (f : HeightOneSpectrum (𝓞 K) → EReal) (f' : HeightOneSpectrum (𝓞 L) → EReal),
    (∀ (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)), w'.asIdeal.under (𝓞 K) = w.asIdeal →
      f' w' = (((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) : EReal) * f w) →
    ((∑' w', (f' w').toENNReal : ENNReal) : EReal) - ((∑' w', (-f' w').toENNReal : ENNReal) : EReal) =
      ((finrank K L : ℝ) : EReal) *
        (((∑' w, (f w).toENNReal : ENNReal) : EReal) - ((∑' w, (-f w).toENNReal : ENNReal) : EReal))

def dedekind_arithmetic_hypothesis_8 : Prop :=
  local_height_base_change_ramification_inertia → dedekind_number_field_condition_2 → height_threshold_le_finrank_mul

def integral_coordinate_mem_base_field_range : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety_1 F) (x : A.coordinate_field_of_two_families), IsIntegral F x →
    x ∈ Set.range (algebraMap F A.coordinate_field_of_two_families)

def lang_silverman_constant_base_change_le : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum_1 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ m : AffineFunctionFieldModel K E g, m.Regular_1 → ∃ m' : AffineFunctionFieldModel L E' g, m'.Regular_1 ∧
      ((finrank K L : ℝ) : EReal) * m.lang_silverman_constant ≤ m'.lang_silverman_constant

def dedekind_coordinate_condition_4 : Prop :=
  dedekind_field_extension_condition → sum_restricted_embeddings_eq_finrank_mul_sum → height_threshold_le_finrank_mul → lang_silverman_constant_base_change_le

def integral_height_condition_1 : Prop :=
  ∀ D d : ℕ, ∃ C : ℝ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L], finrank ℚ K = d → finrank K L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal →
        Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal) →
      Real.log |(discr L : ℝ)| ≤
        finrank K L * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) + C

def arithmetic_model_condition_1 : Prop := galois_extension_condition_1 → integral_height_condition_1

end w_arith.AbelianHeights_1
