import P.DifferentialExactness_M04239
import P.BoundedHeightInterpolation_M57357

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

open Module IntermediateField
open scoped Classical

set_option linter.unusedVariables false

section
variable {Ω : Type} (F : Type) [Field Ω] [Field F] [Algebra Ω F]

def Flat (d : Derivation ℤ Ω Ω) : Prop := ∃ a : Derivation ℤ F F, CompatibleReductionLift d a ∧ ∀ P : Place_1 Ω F, P.finrank_le_sum_local_contributions 0 (a P.exists_bounded_homogeneous_reduction)

def ResidueBasisLifts (σ : Ω → Ω) : Prop := ∃ j : F ≃+* F, ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)

def ParameterIdentities [Algebra ℂ Ω] (d : Derivation ℤ Ω Ω) : Prop := ∀ c : ℂ, d (algebraMap ℂ Ω c) = 0

def rank_preserving_evaluation_bound (a b : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (b + 1) ×ˢ Finset.range a).filter fun p => a * p.1 + b * p.2 ≤ a * b

def energy_gap_le_perturbed_norm_sq (a b : ℕ) (c : ℕ × ℕ → Ω) : MvPolynomial (Fin 2) Ω :=
  .X 1 ^ a + ∑ p ∈ rank_preserving_evaluation_bound a b, .C (c p) * .X 0 ^ p.1 * .X 1 ^ p.2

def plane_polynomial_at_point (f : MvPolynomial (Fin 2) Ω) (p : Fin 2 → Ω) : Prop :=
  MvPolynomial.eval p f = 0 ∧ ∀ i, MvPolynomial.eval p (MvPolynomial.pderiv i f) = 0

structure QuadraticAlgebraPresentation (a b : ℕ) (c : ℕ × ℕ → Ω) (x y : F) (P : Place_1 Ω F) : Prop where
  eq : MvPolynomial.aeval ![x, y] (energy_gap_le_perturbed_norm_sq a b c) = 0
  gen : adjoin Ω {x, y} = ⊤
  pole : P.valuation_pow_degree_le_of_total_degree_le x = -a ∧ P.valuation_pow_degree_le_of_total_degree_le y = -b
  reg : ∀ Q : Place_1 Ω F, Q ≠ P → Q.finrank_le_sum_local_contributions 0 x ∧ Q.finrank_le_sum_local_contributions 0 y

end

def ideal_bound_condition_2 : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [CharZero K],
  (∀ (ι : Type) (y : ι → Ω), IsTranscendenceBasis K y → ∀ (d : Derivation ℤ K Ω) (v : ι → Ω),
    ∃! d' : Derivation ℤ Ω Ω, (∀ c, d' (algebraMap K Ω c) = d c) ∧ ∀ i, d' (y i) = v i) ∧
  ∀ x : Ω, IsAlgebraic K x ↔ ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap K Ω c) = 0) → d x = 0

def place_estimate_condition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (k' : Type) [Field k']
  [IsAlgClosed k'] (i : k →+* k'), ∃ (F' : Type) (_ : Field F') (_ : Algebra k' F') (j : F →+* F'), GeneratingFieldBaseChange i j

def exists_compatible_derivation_base_change : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), GeneratingFieldBaseChange i j →
  IsCurveFunctionField k' F' ∧ prime_matrix_condition_of_siegel_geometry k' F' = prime_matrix_condition_of_siegel_geometry k F ∧ (∀ x, Transcendental k x → Transcendental k' (j x)) ∧
  (∀ (ι : Type) (v : ι → F), LinearIndependent k v → LinearIndependent k' (j ∘ v)) ∧
  (∀ P' : Place_1 k' F', (∃ P : Place_1 k F, ∀ f, P'.valuation_pow_degree_le_of_total_degree_le (j f) = P.valuation_pow_degree_le_of_total_degree_le f) ∨ ∀ f, P'.finrank_le_sum_local_contributions 0 (j f)) ∧
  (∀ P : Place_1 k F, ∃! P' : Place_1 k' F', ∀ f, P'.valuation_pow_degree_le_of_total_degree_le (j f) = P.valuation_pow_degree_le_of_total_degree_le f) ∧
  (∀ (E : CartierDivisor k F) (E' : CartierDivisor k' F'), (∀ P P', (∀ f, P'.valuation_pow_degree_le_of_total_degree_le (j f) = P.valuation_pow_degree_le_of_total_degree_le f) → E' P' = E P) →
    (∀ P', (∀ f, P'.finrank_le_sum_local_contributions 0 (j f)) → E' P' = 0) → galois_double_theta_translate k' E' = .span k' (j '' galois_double_theta_translate k E)) ∧
  ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F) (d' : Derivation ℤ k' k'), CompatibleReductionLift d a →
    (∀ c, d' (i c) = i (d c)) → ∃ a' : Derivation ℤ F' F', CompatibleReductionLift d' a' ∧ ∀ f, a' (j f) = j (a f)

def exists_frame_of_generating_base_change : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), GeneratingFieldBaseChange i j →
  ∀ X : Frame k F, ∃ X' : Frame k' F', X'.x = j X.x ∧ (∀ f, X'.D (j f) = j (X.D f)) ∧
    ∀ n, X'.R n 0 = .span k' (j '' X.R n 0)

def derivation_compatibility_under_base_change : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), GeneratingFieldBaseChange i j →
  ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F) (d' : Derivation ℤ k' k') (a' : Derivation ℤ F' F'), CompatibleReductionLift d a →
    CompatibleReductionLift d' a' → (∀ f, a' (j f) = j (a f)) →
      ((∀ P : Place_1 k F, P.finrank_le_sum_local_contributions 0 (a P.exists_bounded_homogeneous_reduction)) ↔ ∀ P : Place_1 k' F', P.finrank_le_sum_local_contributions 0 (a' P.exists_bounded_homogeneous_reduction)) ∧
      ∀ (X : Frame k F) (X' : Frame k' F'), X'.x = j X.x → ∀ q ∈ X.R 2 0, translated_coordinate_estimate X' a' (j q) = i (translated_coordinate_estimate X a q)

def intermediate_field_polynomial_bound_14 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), GeneratingFieldBaseChange i j →
  ∀ f : F', (∀ (d' : Derivation ℤ k' k') (a' : Derivation ℤ F' F'), CompatibleReductionLift d' a' →
    (∀ f₀, a' (j f₀) = 0) → a' f = 0) → f ∈ Set.range j

def intermediate_equation_condition : Prop := exists_compatible_derivation_base_change ∧ exists_frame_of_generating_base_change ∧ derivation_compatibility_under_base_change ∧ intermediate_field_polynomial_bound_14

def polynomial_field_extension_condition_3 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), GeneratingFieldBaseChange i j →
  ∀ (σ : k ≃+* k) (τ : k' ≃+* k'), (∀ c, τ (i c) = i (σ c)) → ResidueBasisLifts F σ → ResidueBasisLifts F' τ

def absolute_value_valuation_compatibility_1 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), GeneratingFieldBaseChange i j →
  2 ≤ prime_matrix_condition_of_siegel_geometry k F → ∀ (σ : k ≃+* k) (j' : F →+* F'), GeneratingFieldBaseChange (i.comp σ.toRingHom) j' → ResidueBasisLifts F σ

def point_preserves_bounded_nonvanishing : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (f : F), ∃ s : Finset k,
  ∀ σ : k ≃+* k, (∀ c ∈ s, σ c = c) →
    ∃ j : F ≃+* F, (∀ c, j (algebraMap k F c) = algebraMap k F (σ c)) ∧ j f = f

def base_change_fixed_of_residue_basis_lifts : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (Ω' F' : Type) [Field Ω']
  [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i : Ω →ₐ[ℂ] Ω') (j : F →+* F'),
  GeneratingFieldBaseChange i.toRingHom j → ∀ μ ∈ derivation_vanishes_on_generated_field Ω F, ∀ σ : Ω' ≃ₐ[ℂ] Ω', i μ ∈ derivation_vanishes_on_generated_field Ω' F' ∧ (ResidueBasisLifts F' σ → σ (i μ) = i μ)

def finite_family_count_condition : Prop := ∀ (A : Type) [CommRing A] [Algebra ℚ A] (a : Derivation ℤ A A), ∃ E : A →+* PowerSeries A,
  ∀ f n, PowerSeries.coeff n (E f) = ((n.factorial : ℚ)⁻¹) • a^[n] f

def TranslatedFrame : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IsCurveFunctionField Ω F], 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F →
  ∀ d, ParameterIdentities d → Flat F d → ∀ μ ∈ derivation_vanishes_on_generated_field Ω F, d μ = 0

def intermediate_field_polynomial_condition_99 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra ℂ L] [Algebra L Ω] [Algebra ℂ Ω]
  [IsScalarTower ℂ L Ω] (t : Ω), TrivialPolynomialReduction L t → ∀ (K : IntermediateField ℂ Ω) (r : ℕ),
  Algebra.trdeg ℂ K = (r + 1 : ℕ) → (∃ x ∈ K, Transcendental L x) →
    ∃ (d₀ : Derivation ℤ Ω Ω) (d : Fin r → Derivation ℤ Ω Ω), (d₀ t = 1 ∧ ∀ c, d₀ (algebraMap L Ω c) = 0) ∧
      (∀ i, ParameterIdentities (d i) ∧ d i t = 0 ∧ ∀ c, ∃ c', d i (algebraMap L Ω c) = algebraMap L Ω c') ∧
      ∀ (c₀ : Ω) (c : Fin r → Ω), (∀ x ∈ K, c₀ * d₀ x + ∑ i, c i * d i x = 0) → c₀ = 0 ∧ c = 0

def FrameFields : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F) (ι : Type) [Fintype ι]
  (d : ι → Derivation ℤ k k) (a : ι → Derivation ℤ F F), 2 ≤ prime_matrix_condition_of_siegel_geometry k F → Fintype.card ι + 3 = 3 * prime_matrix_condition_of_siegel_geometry k F →
  (∀ i, CompatibleReductionLift (d i) (a i)) →
    ((∀ c : ι → k, Flat F (∑ i, c i • d i) → c = 0) ↔ ∀ q ∈ X.R 2 0, (∀ i, translated_coordinate_estimate X (a i) q = 0) → q = 0)

def intermediate_field_polynomial_condition_1 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F),
  3 ≤ prime_matrix_condition_of_siegel_geometry k F → admissible_valuation_frame X → ∀ j : F ≃ₐ[k] F, j = 1

def homogeneous_test_restricted_valuation_condition : Prop := ∀ (g : ℕ) (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], DifferentialCoordinateSystem Ω F g → 2 ≤ g →
  ∀ σ : Ω ≃+* Ω, (∀ μ ∈ derivation_vanishes_on_generated_field Ω F, σ μ = μ) → ResidueBasisLifts F σ

def witt_certificate_of_residue_basis_lifts : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (t : Ω),
  TrivialPolynomialReduction L t → ∀ N : IterateUpperBound L t, (∀ j : F ≃ₐ[Ω] F, j = 1) → (∀ γ : Ω ≃ₐ[N.1] Ω, ResidueBasisLifts F γ) →
    ∃ C : witt_homogeneous_certificate L F t, C.N = N

def intermediate_field_fg_and_fixed_point_laws : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [CharZero K] (M E : IntermediateField K Ω),
  (M ≤ E → E.FG → M.FG) ∧ (IsAlgClosed Ω → ∀ x : Ω, (∀ σ : Ω ≃ₐ[E] Ω, σ x = x) → x ∈ E)

def coprime_plane_polynomial_conditions : Prop := ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a.Coprime b →
  2 * (rank_preserving_evaluation_bound a b).card = (a - 1) * (b - 1) + 2 * (a + b) ∧ ∃ (c : ℕ × ℕ → ℂ) (Z : Finset (Fin 2 → ℂ)),
    c (b, 0) ≠ 0 ∧ (a - 1) * (b - 1) ≤ 2 * Z.card ∧ ∀ p ∈ Z, plane_polynomial_at_point (energy_gap_le_perturbed_norm_sq a b c) p

def generic_zero_with_trdeg_bound : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℂ) (p : ι → ℂ),
  (∀ l, MvPolynomial.eval p (f l) = 0) → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (_ : IsAlgClosed Ω) (x : ι → Ω)
    (s : ℕ), (∀ l, MvPolynomial.aeval x (f l) = 0) ∧
    (∀ h : MvPolynomial ι ℂ, MvPolynomial.aeval x h = 0 → MvPolynomial.eval p h = 0) ∧
    Algebra.IsAlgebraic (adjoin ℂ (Set.range x)) Ω ∧ Algebra.trdeg ℂ Ω = s ∧ Fintype.card ι ≤ s + Fintype.card κ

def smooth_curve_quadratic_presentation : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (a b : ℕ) (c : ℕ × ℕ → k),
  2 ≤ a → 2 ≤ b → a.Coprime b → c (b, 0) ≠ 0 →
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (_ : IsCurveFunctionField k F) (x y : F) (P : Place_1 k F), QuadraticAlgebraPresentation F a b c x y P

def intermediate_field_equation_condition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (a b : ℕ) (c : ℕ × ℕ → k)
  (x y : F) (P : Place_1 k F), 2 ≤ a → 2 ≤ b → a.Coprime b → QuadraticAlgebraPresentation F a b c x y P →
    ∀ Z : Finset (Fin 2 → k), (∀ p ∈ Z, plane_polynomial_at_point (energy_gap_le_perturbed_norm_sq a b c) p) → 2 * (prime_matrix_condition_of_siegel_geometry k F + Z.card) ≤ (a - 1) * (b - 1)

def intermediate_field_count_bound : Prop := ∀ g a b : ℕ, 2 ≤ a → 2 ≤ b → a.Coprime b → 2 * g ≤ (a - 1) * (b - 1) →
  ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F) (_ : IsCurveFunctionField Ω F) (c : ℕ × ℕ → Ω)
    (x y : F) (P : Place_1 Ω F) (s : ℕ), QuadraticAlgebraPresentation F a b c x y P ∧ prime_matrix_condition_of_siegel_geometry Ω F ≤ g ∧ Algebra.trdeg ℂ Ω = s ∧
      g + a + b ≤ s ∧ Algebra.IsAlgebraic (adjoin ℂ (c '' rank_preserving_evaluation_bound a b)) Ω

def polynomial_generator_condition_1 : Prop := ∀ g ≥ 2, ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F)
  (_ : IsCurveFunctionField Ω F) (X : Frame Ω F) (s : ℕ), prime_matrix_condition_of_siegel_geometry Ω F = g ∧ Algebra.trdeg ℂ Ω = s ∧
    ∀ q ∈ X.R 2 0, (∀ (d : Derivation ℤ Ω Ω) a, ParameterIdentities d → CompatibleReductionLift d a → translated_coordinate_estimate X a q = 0) → q = 0

def exists_curve_field_with_flat_derivations_zero : Prop := ∀ g ≥ 2, ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F)
  (_ : IsCurveFunctionField Ω F), prime_matrix_condition_of_siegel_geometry Ω F = g ∧ Algebra.trdeg ℂ Ω = (3 * g - 3 : ℕ) ∧
    ∀ d : Derivation ℤ Ω Ω, ParameterIdentities d → Flat F d → d = 0

def intermediate_field_polynomial_hypothesis : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IsCurveFunctionField Ω F], 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F →
  Algebra.trdeg ℂ Ω = (3 * prime_matrix_condition_of_siegel_geometry Ω F - 3 : ℕ) → (∀ d : Derivation ℤ Ω Ω, ParameterIdentities d → Flat F d → d = 0) →
  ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i e : Ω →ₐ[ℂ] Ω')
    (j j' : F →+* F'), GeneratingFieldBaseChange i.toRingHom j → GeneratingFieldBaseChange e.toRingHom j' → Set.range i = Set.range e

def coefficients_in_subfield : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IsCurveFunctionField Ω F], 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F →
  ∀ σ : ℕ → Ω ≃ₐ[ℂ] Ω, (∀ n, ResidueBasisLifts F (σ n)) →
    ∃ (Ω' F' : Type) (_ : Field Ω') (_ : Field F') (_ : Algebra ℂ Ω') (_ : Algebra Ω' F') (_ : IsAlgClosed Ω')
      (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F'), GeneratingFieldBaseChange i.toRingHom j ∧ GeneratingFieldBaseChange e.toRingHom j' ∧
        ∀ μ μ', e μ = i μ' → {n | σ n μ = μ'}.Infinite

def ideal_bound_predicate : Prop := ideal_bound_condition_2
def place_estimate_1 : Prop := Bou_101 → place_estimate_condition
def intermediate_field_polynomial_presentation : Prop := Bou_101 → exists_compatible_derivation_base_change
def intermediate_field_polynomial_evaluation : Prop := Bou_101 → exists_compatible_derivation_base_change → exists_frame_of_generating_base_change
def intermediate_field_polynomial_relation_15 : Prop := Bou_101 → exists_compatible_derivation_base_change → exists_frame_of_generating_base_change → derivation_compatibility_under_base_change
def polynomial_bound_of_height_interpolation : Prop := Bou_101 → ideal_bound_condition_2 → exists_compatible_derivation_base_change → intermediate_field_polynomial_bound_14
def intermediate_field_polynomial_generation : Prop := Bou_101 → intermediate_equation_condition → polynomial_field_extension_condition_3
def intermediate_field_polynomial_elimination : Prop := Bou_101 → ideal_bound_condition_2 → intermediate_equation_condition → absolute_value_valuation_compatibility_1
def number_field_abs_extension_condition : Prop := Bou_101 → point_preserves_bounded_nonvanishing
def polynomial_extension_condition_48 : Prop := intermediate_equation_condition → base_change_fixed_of_residue_basis_lifts
def intermediate_polynomial_condition_17 : Prop := finite_family_count_condition
def prime_decomposition_condition_1 : Prop := Bou_101 → finite_family_count_condition → TranslatedFrame
def polynomial_condition_of_ideal_bound : Prop := ideal_bound_condition_2 → intermediate_field_polynomial_condition_99
def intermediate_field_polynomial_specialization : Prop := Bou_101 → binary_polynomial_value_condition → FrameFields
def intermediate_field_polynomial_bound_12 : Prop := Bou_101 → binary_polynomial_value_condition → intermediate_field_polynomial_condition_1
def polynomial_extension_condition_38 : Prop := absolute_value_valuation_compatibility_1 → point_preserves_bounded_nonvanishing → homogeneous_test_restricted_valuation_condition
def polynomial_field_hypothesis : Prop := Bou_101 → point_preserves_bounded_nonvanishing → witt_certificate_of_residue_basis_lifts
def intermediate_field_polynomial_condition_21 : Prop := Bou_101 → binary_polynomial_value_condition → Core → place_estimate_condition → intermediate_equation_condition → polynomial_field_extension_condition_3 → base_change_fixed_of_residue_basis_lifts → TranslatedFrame → intermediate_field_polynomial_condition_99 →
  FrameFields → intermediate_field_polynomial_condition_1 → homogeneous_test_restricted_valuation_condition → witt_certificate_of_residue_basis_lifts → derivation_scalar_integrality
def polynomial_descent_condition_14 : Prop := intermediate_field_fg_and_fixed_point_laws
def polynomial_field_comparison : Prop := Bou_101 → binary_polynomial_value_condition → ideal_bound_condition_2 → point_preserves_bounded_nonvanishing → base_change_fixed_of_residue_basis_lifts → TranslatedFrame → intermediate_field_fg_and_fixed_point_laws → field_integer_condition
def intermediate_polynomial_condition_alias : Prop := coprime_plane_polynomial_conditions
def intermediate_field_generation_2 : Prop := generic_zero_with_trdeg_bound
def number_field_abs_growth_condition : Prop := Bou_101 → smooth_curve_quadratic_presentation
def algebraic_specialization_condition_3 : Prop := Bou_101 → intermediate_field_equation_condition
def polynomial_relation_bound_1 : Prop := coprime_plane_polynomial_conditions → generic_zero_with_trdeg_bound → smooth_curve_quadratic_presentation → intermediate_field_equation_condition → intermediate_field_fg_and_fixed_point_laws → intermediate_field_count_bound
def algebraic_specialization_condition_2 : Prop := Bou_101 → binary_polynomial_value_condition → ideal_bound_condition_2 → intermediate_field_count_bound → polynomial_generator_condition_1
def polynomial_embedding_condition_1 : Prop := Bou_101 → binary_polynomial_value_condition → ideal_bound_condition_2 → FrameFields → polynomial_generator_condition_1 → exists_curve_field_with_flat_derivations_zero
def intermediate_field_polynomial_reduction_3 : Prop := Bou_101 → binary_polynomial_value_condition → ideal_bound_condition_2 → intermediate_equation_condition → FrameFields → intermediate_field_polynomial_hypothesis
def polynomial_field_extension_condition_1 : Prop := Bou_101 → coefficients_in_subfield
def field_polynomial_criterion_1 : Prop := absolute_value_valuation_compatibility_1 → exists_curve_field_with_flat_derivations_zero → intermediate_field_polynomial_hypothesis → coefficients_in_subfield → field_integer_hypothesis

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
