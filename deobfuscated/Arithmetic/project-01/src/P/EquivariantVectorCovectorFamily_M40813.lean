module
public import P.SmoothSeparatedModel_M13683
public import P.UniformMatrixBound_M99167
public import P.AuxiliarySizeBound_M39483
public import P.AffineChartToSections_M13684

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Height Module RealPolynomialCoordinates
open scoped Nat

def equivariant_family_dedekind_prime_condition : Prop := lang_silverman_model_condition fun L R _ _ _ A 𝒩 => 𝒩.lang_silverman_conjecture → ∀ O : Subalgebra (𝓞 L) A.coordinate_field_of_two_families,
  IsSmoothPlace_1 L O → (∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O) → ∃ z, 𝒩.localRing_1 z ⊆ O

def exists_local_ring_le_valuation_subring : Prop := lang_silverman_model_condition fun L R _ _ _ A 𝒩 => IsProper 𝒩.hom →
  ∀ O : ValuationSubring A.coordinate_field_of_two_families, (∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O) → ∃ z, 𝒩.localRing_1 z ⊆ O

def order_subalgebra_condition (L : Type) {K : Type} [Field L] [Field K] [Algebra L K] (O : Subalgebra (𝓞 L) K) : Prop :=
  IsLocalRing O ∧ IsFractionRing O K ∧ Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O

def dedekind_ideal_condition_2 : Prop := lang_silverman_model_condition fun L R _ _ _ A 𝒩 => ∀ z, ∃ O : Subalgebra (𝓞 L) A.coordinate_field_of_two_families,
  order_subalgebra_condition L O ∧ 𝒩.localRing_1 z = O ∧ ∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O

def dedekind_number_field_condition_57 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (B : Subalgebra (𝓞 L) K) (ω : ⋀[K]^g Ω[K⁄L]), finrank K Ω[K⁄L] = g → order_subalgebra_condition L B →
    (∀ O, IsSmoothPlace_1 L O → B ≤ O → RegularOn_1 L O ω) → RegularOn_1 L B ω

def EquivariantVectorCovectorFamily : Prop := ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L],
  ∃ (A : AbelianVariety_1 L) (𝒩 : SmoothSeparatedModel A R), 𝒩.lang_silverman_conjecture ∧ IsProper 𝒩.hom

def exists_compatible_ring_hom_over_embedding : Prop := ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] (a : L →+* L')
  (A : AbelianVariety_1 L), ∃ (A' : AbelianVariety_1 L') (ψ : A.coordinate_field_of_two_families →+* A'.coordinate_field_of_two_families),
    IsCompositum_1 a (algebraMap L _) (algebraMap L' _) ψ

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}

structure AnalyticGroupCoordinatesAtOne (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K) (T : Fin g → K) : Prop where
  smooth : IsSmoothPlace_1 L O
  above : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1
  mem : ∀ i, T i ∈ O
  indep : AlgebraicIndependent L T
  span : ∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧
    KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i)

def height_one_extension_property (K : Type) [Field K] [Algebra L K] (w : HeightOneSpectrum (𝓞 L)) (P : ∀ (L' K' : Type) [Field L']
    [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], HeightOneSpectrum (𝓞 L') → Prop) : Prop :=
  ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L L'] w',
    IsCompositum_1 (algebraMap L L') (algebraMap L K) (algebraMap L' K') (algebraMap K K') → IsAbovePlace_1 w w' →
      P L' K' w'

def number_ring_factorization : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ) w
  (O : Subalgebra (𝓞 L) K) (T : Fin g → K), AnalyticGroupCoordinatesAtOne w O T → height_one_extension_property K w fun _ K' _ _ _ _ _ w' =>
    ∃ O', AnalyticGroupCoordinatesAtOne w' O' (algebraMap K K' ∘ T) ∧ ∀ x ∈ O, algebraMap K K' x ∈ O'

def exists_smooth_local_coordinates : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (O : ValuationSubring K) (T : Fin g → K), AlgebraicIndependent L T →
  FiniteDimensional (IntermediateField.adjoin L (Set.range T)) K → valuation_extension_data_1 w T O →
  (∀ x : K, ∃ c : L, O.valuation x = O.valuation (algebraMap L K c)) →
  (∀ x ∈ O, ∃ q : Polynomial K, (∀ i, q.coeff i ∈ O ∧ q.coeff i ∈ IntermediateField.adjoin L (Set.range T)) ∧
    O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1) →
  ∃ O' : Subalgebra (𝓞 L) K, (O' : Set K) = O ∧ AnalyticGroupCoordinatesAtOne w O' T

def PowerSeriesFrobeniusLift (Q : ℕ → ℕ → Prop) (c : ℕ → ℕ → ℕ) : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (g δ l : ℕ) (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K), l.Prime → (l : 𝓞 L) ∈ w.asIdeal → Q δ l →
  (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) → AlgebraicIndependent L u →
  FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K →
  finrank (IntermediateField.adjoin L (Set.range u)) K ≤ δ →
    ¬height_one_extension_property K w fun L' K' _ _ _ _ _ w' => ¬∃ (u₀ : Fin g → L') (O : Subalgebra (𝓞 L') K'),
      (∀ i, w'.valuation L' (u₀ i) ≤ 1) ∧
        AnalyticGroupCoordinatesAtOne w' O fun i => (algebraMap K K' (u i) - algebraMap L' K' (u₀ i)) / c δ l

def function_field_model_condition : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g l E : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (R : Subring K) (u : Fin g → R) (D : Fin g → Derivation L K K) (ev : R →+* L),
  l.Prime → (l : 𝓞 L) ∈ w.asIdeal → AlgebraicIndependent L (fun i => (u i : K)) → IsFractionRing R K →
  FiniteDimensional (IntermediateField.adjoin L (Set.range fun i => (u i : K))) K →
  (∀ c : L, w.valuation L c ≤ 1 → ∃ h : algebraMap L K c ∈ R, ev ⟨_, h⟩ = c) → (∀ r, w.valuation L (ev r) ≤ 1) →
  (∀ i j, D j (u i) = if i = j then (l : K) ^ E else 0) → (∀ j, ∀ r ∈ R, D j r ∈ R) →
    ∃ O : Subalgebra (𝓞 L) K, AnalyticGroupCoordinatesAtOne w O fun i => (u i - algebraMap L K (ev (u i))) / l ^ (E + 2)

def strict_power_series_frobenius_lift : Prop := PowerSeriesFrobeniusLift (· < ·) fun _ _ => 1
def dedekind_prime_extension_condition : Prop := PowerSeriesFrobeniusLift (fun _ _ => True) fun δ l => l ^ (2 * padicValNat l δ ! + 4)

def affine_model_coordinate_condition {ι : Type} (m : AffineFunctionFieldModel L K g) (y : ι → L) (a : L) : Prop :=
  Eventually_1 L K fun L' K' _ _ _ _ _ => ∀ c ∈ smoothMultipliers_1 L' (𝓞 L') (m.base_change_volume_form L' K'), ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) → ∀ w' : HeightOneSpectrum (𝓞 L'),
      ∃ b, w'.valuation L' (c * j a) ≤ w'.valuation L' (j (y b)) ^ 2

def dedekind_domain_ideal_bound : Prop := ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : Der_100 g M → L)
  (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F)
  (m m₀ : AffineFunctionFieldModel L (evaluation_field hM ρ) g) (a : L) (N₁ δ : ℕ),
  ρ (.X (standard_derivation_conditions hM)) ≠ 0 → y ≠ 0 → 0 < N₁ → affine_model_bound_condition hM ρ y m₀ N₁ →
  rank_evaluation_degree_condition hM ρ δ → m.gram_form_eq_quadratic_of_sum = algebraMap L (evaluation_field hM ρ) a • m₀.gram_form_eq_quadratic_of_sum →
  (∀ x : evaluation_field hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    affine_model_coordinate_condition m y (a * (N₁ * δ ! ^ (6 * g) : ℕ))

def affine_function_field_model_condition_1 (m : AffineFunctionFieldModel L K g) : Prop :=
  Eventually_1 L K fun L' K' _ _ _ _ _ => ∃ c ∈ smoothMultipliers_1 L' (𝓞 L') (m.base_change_volume_form L' K'), c ≠ 0

def affine_model_height_bound (m : AffineFunctionFieldModel L K g) (H : ℝ) : Prop :=
  Eventually_1 L K fun L' K' _ _ _ _ _ => model_height_condition m (smoothMultipliers_1 L' (𝓞 L') (m.base_change_volume_form L' K')) H

def dedekind_ideal_estimate : Prop := ∀ (g : ℕ) (L K ι : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Fintype ι]
  (m : AffineFunctionFieldModel L K g) (y : ι → L) (a : L) (N : ℕ) (b : ℝ), y ≠ 0 → a ≠ 0 → 0 < N → 0 < b → m.Regular_1 →
  affine_function_field_model_condition_1 m → affine_model_coordinate_condition m y (a * N) → (∀ s : L →+* ℂ, Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b ≤
    Real.log (m.archimedean_contribution s).toReal / 2) → affine_model_height_bound m (2 * logHeight y / finrank ℚ L + Real.log N - Real.log b)

def equivariant_family_dedekind_ideal_bound : Prop := ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [Field E] [Algebra K E] [Field E'] [Algebra L E'] (ψ : E →+* E') (m : AffineFunctionFieldModel K E g) (m' : AffineFunctionFieldModel L E' g),
  IsCompositum_1 (algebraMap K L) (algebraMap K E) (algebraMap L E') ψ → (∀ j, (m'.coord j : E') = ψ (m.coord j)) →
  (m'.coeff : E') = ψ m.coeff → (∀ s : L →+* ℂ, m'.archimedean_contribution s = m.archimedean_contribution (s.comp (algebraMap K L))) →
    (affine_function_field_model_condition_1 m' ↔ affine_function_field_model_condition_1 m) ∧ ∀ H, affine_model_height_bound m' H → affine_model_height_bound m H

def number_field_prime_specialization : Prop := abelian_model_condition (fun _ _ _ => 0) fun _ _ _ _ m _ => affine_function_field_model_condition_1 m

def uniform_threshold_bounds (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℝ) : Prop := ∀ g : ℕ, 0 < M₀ g ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ g ∣ M →
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (y : Der_100 g M → L), embedded_coordinate_condition i (theta_value_at_level M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
    period_relation_ideal_base_change L i τ M → ∀ (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F), period_evaluation_compatible L i τ M F ρ →
      ∀ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g, m.Regular_1 → affine_function_field_model_condition_1 m →
        affine_model_height_bound m (2 * logHeight y / finrank ℚ L + C g M)

def equivariant_family_dedekind_field_condition : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (m : AffineFunctionFieldModel L K g) (H : ℝ), (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) → m.Regular_1 →
    affine_model_height_bound m H → m.lang_silverman_constant ≤ ((finrank ℚ L * H : ℝ) : EReal)

def combined_degree_bound_4 (M₁ : ℕ → ℕ → ℕ) (M₂ : ℕ → ℕ) (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (C₂ : ℕ → ℕ → ℕ) (g n d : ℕ) : ℕ :=
  let M := 8 * M₁ g n * M₂ g
  let D := auxiliary_number_field_degree_bound M g d
  (g + 1) * (D * d * (D + D !)) + ∑ d' ∈ Finset.range (D * d + 1), C₁ g n M d' + C₂ g M

def arithmetic_residue_condition_1 : Prop := equivariant_family_dedekind_prime_condition → exists_local_ring_le_valuation_subring → dedekind_ideal_condition_2 → dedekind_number_field_condition_57 → ComplexPeriodPresentation
def dedekind_domain_arithmetic_condition : Prop := number_field_integrality_condition_3 → exists_smooth_local_coordinates → strict_power_series_frobenius_lift
def affine_function_field_condition : Prop := exists_smooth_local_coordinates → function_field_model_condition
def dedekind_ideal_bound : Prop := scaled_log_deriv_mem_valuation_subring → function_field_model_condition → dedekind_prime_extension_condition
def dedekind_ideal_bound_of_arithmetic_hypotheses : Prop := number_field_integrality_condition_3 → number_field_integral_extension_condition → base_change_volume_forms_proportional → exists_smooth_local_coordinates → number_ring_factorization →
  strict_power_series_frobenius_lift → dedekind_prime_extension_condition → dedekind_domain_ideal_bound
def has_finite_class_group : Prop := exists_evaluation_coordinate_integral_ratios → volume_form_eq_sum_top_forms → dedekind_field_condition_94 → dedekind_field_domain_condition →
  dedekind_field_extension_condition → equivariant_family_dedekind_ideal_bound → number_field_prime_specialization
def equivariant_family_dedekind_prime_condition_1 : Prop := dedekind_domain_ideal_bound → dedekind_ideal_estimate → equivariant_family_dedekind_ideal_bound →
  ∀ (L R : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ), dedekind_estimate_1 L N δ b → (∀ g, 0 < R g) →
    (∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → uniform_model_condition g M hM) → uniform_threshold_bounds (fun g => L g * R g)
      fun g M => Real.log (N g M * (δ g M)! ^ (6 * g) : ℕ) - Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M))
def dedekind_domain_condition_1 : Prop := equivariant_family_dedekind_ideal_bound → number_field_prime_specialization → dedekind_field_degree_bound → dedekind_field_domain_condition →
  dedekind_field_extension_condition → number_field_local_bound_5 → theta_period_matrix_criterion →
  ∀ M₁ M₂ C₁ (C₂ : ℕ → ℕ → ℕ), GradedOperatorExpansion.uniform_matrix_bound M₁ C₁ → (uniform_threshold_bounds M₂ fun g M => C₂ g M) →
    eventual_model_height_bound_spec (combined_degree_bound_4 M₁ M₂ C₁ C₂)
def arithmetic_order_condition : Prop := ComplexPeriodPresentation → ∀ C, eventual_model_height_bound_spec C → uniform_triple_bound C
def number_ring_condition_3 : Prop := number_ring_factorization → relative_place_values_lower_bound → le_local_height_of_le_relative_values → equivariant_family_dedekind_field_condition

end w_arith.AbelianHeights_1.Neron_1
