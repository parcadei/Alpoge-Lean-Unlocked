import P.NormKroneckerEqMul_M14088

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def WeightedRingFiltration : Prop := field_extension_element_predicate_principle fun L Ω _ _ _ t => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (S : Finset Y),
  is_bounded_subspace (fun b : AbsoluteValueExtensionPoint L t => affine_relation_bifiltration_transfer b.1 (S : Set Y)) (.span Ω (S : Set Y)) ∧
  ∀ (b : AbsoluteValueExtensionPoint L t), ∀ φ ∈ Submodule.span Ω (S : Set Y), ∀ r, affine_relation_bifiltration_transfer b.1 (S : Set Y) φ ≤ r ↔
    ∃ c : Y → Ω, (∀ s ∈ S, b.1 (c s) ≤ r) ∧ φ = ∑ s ∈ S, c s • s

def siegel_family_valued_extension_condition : Prop := field_extension_element_predicate_principle fun L Ω _ _ _ t => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (ν : AbsoluteValueExtensionPoint L t → Y → ℝ≥0)
  (U : Submodule Ω Y) (f : Y →ₗ[Ω] Y) (S : Finset Y), is_bounded_subspace ν U → ∃ (ν' : AbsoluteValueExtensionPoint L t → Y → ℝ≥0) (U' : Submodule Ω Y),
    is_bounded_subspace ν' U' ∧ (∀ φ ∈ U, f φ ∈ U' ∧ ∀ b, ν' b (f φ) ≤ ν b φ) ∧ PolynomialTraceRealization ν' U' (S : Set Y) ∧
    ∀ b, ∀ ψ ∈ U', ν' b ψ ≤ 1 → ∃ φ ∈ U, ν b φ ≤ 1 ∧ ∃ c : Y → Ω, (∀ s ∈ S, b.1 (c s) ≤ 1) ∧ ψ = f φ + ∑ s ∈ S, c s • s

def FinitePlaceAffineData : Prop := field_extension_element_predicate_principle fun L Ω _ _ _ t => ∀ (J : Type) [Fintype J] (l : J → AbsoluteValueExtensionPoint L t → ℝ≥0), (∀ j, Pol_100 (l j)) →
  is_bounded_subspace (exists_rational_shift_diagonal l) (⊤ : Submodule Ω (J → Ω)) ∧ weighted_subspace_height (exists_rational_shift_diagonal l) (⊤ : Submodule Ω (J → Ω)) = -∑ j, mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (l j b)

def unit_ball_sum_decomposition : Prop := field_extension_element_predicate_principle fun L Ω _ _ _ t => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (ν : AbsoluteValueExtensionPoint L t → Y → ℝ≥0)
  (U : Submodule Ω Y) (u : Y →ₗ[Ω] Y), is_bounded_subspace ν U → ∃ (finset_spec ν₂ : AbsoluteValueExtensionPoint L t → Y → ℝ≥0) (U₀ U₂ : Submodule Ω Y),
    is_bounded_subspace finset_spec U₀ ∧ is_bounded_subspace ν₂ U₂ ∧ finrank Ω U₀ + finrank Ω U₂ = 2 * finrank Ω U ∧
    weighted_subspace_height finset_spec U₀ + weighted_subspace_height ν₂ U₂ = 2 * weighted_subspace_height ν U ∧
    (∀ b, ∀ φ ∈ U₀, finset_spec b φ ≤ 1 → φ ∈ U ∧ ν b φ ≤ 1 ∧ u φ ∈ U ∧ ν b (u φ) ≤ 1) ∧
    ∀ b, ∀ φ ∈ U₂, ν₂ b φ ≤ 1 → ∃ ψ ∈ U, ∃ χ ∈ U, ν b ψ ≤ 1 ∧ ν b χ ≤ 1 ∧ φ = ψ + u χ

def norm_preserving_triangular_lifts : Prop := field_extension_element_predicate_principle fun L Ω _ _ _ t => ∀ (Y Y' ι : Type) [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y']
  [Module Ω Y'] [Fintype ι] [LinearOrder ι] (ν : AbsoluteValueExtensionPoint L t → Y → ℝ≥0) (U : Submodule Ω Y) (p : ι → Y →ₗ[Ω] Y'),
  is_bounded_subspace ν U → (∀ φ ∈ U, (∀ i, p i φ = 0) → φ = 0) → ∃ (ν' : ι → AbsoluteValueExtensionPoint L t → Y' → ℝ≥0) (U' : ι → Submodule Ω Y'),
    finrank Ω U = ∑ i, finrank Ω (U' i) ∧ weighted_subspace_height ν U = ∑ i, weighted_subspace_height (ν' i) (U' i) ∧ ∀ i, is_bounded_subspace (ν' i) (U' i) ∧
    (∀ φ ∈ U, (∀ j, i < j → p j φ = 0) → p i φ ∈ U' i ∧ ∀ b, ν' i b (p i φ) ≤ ν b φ) ∧
    ∀ b, ∀ a ∈ U' i, ∃ φ ∈ U, (∀ j, i < j → p j φ = 0) ∧ p i φ = a ∧ ν b φ = ν' i b a

def nonzero_element_with_shifted_bounds : Prop := field_extension_element_predicate_principle fun L Ω _ _ _ t => ∀ φ : AbsoluteValueExtensionPoint L t → ℝ, Isn_100 φ → 0 < mul_volume_ball_le_lintegral_of_circle_average φ →
  ∃ a : Ω, a ≠ 0 ∧ ∀ b, 0 ≤ eta_100 (b.1 a) + φ b

def restriction_of_valuations_condition : Prop := field_extension_element_predicate_principle fun L Ω _ _ _ t => ∀ V : ValuationSubring Ω, (∀ c : L, algebraMap L Ω c ∈ V) →
  ∃ b : AbsoluteValueExtensionPoint L t, ∀ a, b.1 a ≤ 1 → a ∈ V

def root_relation_place_condition : Prop := field_extension_element_predicate_principle fun L Ω _ _ _ t => ∀ (ι : Type) [Fintype ι],
  (∀ Q : Finset (ι → L), 0 ∉ Q → ∃ l : ι → L, ∀ z ∈ Q, l ⬝ᵥ z ≠ 0) ∧
  (∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (a : ι → Y), a ≠ 0 → ∃ z : ι → L, z ≠ 0 ∧ ∀ l : ι → L, l ⬝ᵥ z ≠ 0 →
    ∑ i, algebraMap L Ω (l i) • a i ≠ 0) ∧ ∀ (a : ι → Ω) (l₀ : ι → L), ∑ i, algebraMap L Ω (l₀ i) * a i ≠ 0 →
    uniform_extension_property (fun b : AbsoluteValueExtensionPoint L t => b.1 (∑ i, algebraMap L Ω (l₀ i) * a i) = Finset.univ.sup fun i => b.1 (a i)) ∧
    ∃ Q : Finset (ι → L), 0 ∉ Q ∧ ∀ l₁ : ι → L, (∀ z ∈ Q, l₁ ⬝ᵥ z ≠ 0) → ∀ p : AbsoluteValueExtensionPoint L t → Prop, uniform_extension_property p →
      {c : L | ∃ b, ¬p b ∧
        b.1 (∑ i, algebraMap L Ω (l₀ i + c * l₁ i) * a i) ≠ Finset.univ.sup fun i => b.1 (a i)}.Finite

def common_nonzero_vector_of_positive_height : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ t _ => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y]
  (Λ : ValuationSubring K → Set Y) (ν : AbsoluteValueExtensionPoint L t → Y → ℝ≥0) (U : Submodule Ω Y), sub_100 Λ ν U → 0 < weighted_subspace_height ν U →
    ∃ φ : Y, φ ≠ 0 ∧ ∀ V, Over L Ω V → φ ∈ Λ V

def radical_certificate_analytic_growth : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ _ x => ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K]
  [IsScalarTower Ω F K] (y : F), algebraMap F K y = x → ∀ T : Finset F, polynomial_family_relation T → ∃ (l : List F) (R : Finset F),
    four_term_relation Ω l ∧ polynomial_family_relation R ∧ SamePowerClasses L Ω (interpolant_of_list K l) (is_algebraic_of_mem_adjoin_1 K T + is_algebraic_of_mem_adjoin_1 K R)

def MatrixSplittingConditions : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ _ _ => ∀ D : is_metric_interpolant K, matrix_abs_value L Ω K D

def Sub : Prop := field_tower_predicate_condition fun _ _ K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (A : Submodule K W), ∃ (G' : Finset W) (S : Finset K), polynomial_family_relation S ∧ ∀ V γ w,
    w ∈ pow_mul_mem_of_span_mul_le V γ (G' : Set W) ↔ w ∈ A ∧ w ∈ pow_mul_mem_of_span_mul_le V (γ * hom_100 (is_algebraic_of_mem_adjoin_1 K S) V) (G : Set W)

def valuative_field_condition : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (A : Submodule K W) (w : W),
  (Submodule.span K (G : Set W) = ⊤ → w ∉ A → ∃ M, SiegelGeneratorStep L Ω G A w M) ∧ 
    ∀ M w' M', SiegelGeneratorStep L Ω G A w M → SiegelGeneratorStep L Ω G A w' M' → A ⊔ K ∙ w = A ⊔ K ∙ w' → ParameterIdentities L Ω M M'

def basis_interpolation_principle (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (p : ∀ (W σ : Type)
    [AddCommGroup W] [Module K W] [Fintype σ], valuation_index_type σ → Finset W → Basis σ K W → (σ → is_metric_interpolant K) → Prop) : Prop :=
  ∀ (W σ : Type) [AddCommGroup W] [Module K W] [Fintype σ] (o : valuation_index_type σ) (G : Finset W) (e : Basis σ K W)
    (M : σ → is_metric_interpolant K), ProjectiveKobayashiChain L Ω o G e M → p W σ o G e M

def Fra_100 : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ _ _ => basis_interpolation_principle L Ω K fun W σ _ _ _ o G e M => ∀ V,
  Over L Ω V → ∃ w : σ → W, (∀ i, w i ∈ pow_mul_mem_of_span_mul_le V 1 (G : Set W) ∧ (∀ j, index_precedes o i j → e.repr (w i) j = 0) ∧
    V.valuation (e.repr (w i) i) = hom_100 (M i) V) ∧ ∀ g ∈ pow_mul_mem_of_span_mul_le V 1 (G : Set W), ∃ c : σ → K, (∀ i, c i ∈ V) ∧
      g = ∑ i, c i • w i

def monomial_coefficient_condition : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ _ _ => basis_interpolation_principle L Ω K fun _ _ _ _ _ o G e M => ∀ V,
  Over L Ω V → ∀ m D φ, mem_valuation_relation_of_basis_power G e m D V φ → ∀ α, (∀ β, α ≺[o] β → φ.coeff β = 0) →
    V.valuation (φ.coeff α) ≤ hom_100 (mono M α + D) V

def WeightlessPointMass : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ _ _ => basis_interpolation_principle L Ω K fun _ _ _ _ _ _ G e M => ∀ o' M',
  ProjectiveKobayashiChain L Ω o' G e M' → SamePowerClasses L Ω (∑ i, M i) (∑ i, M' i)

def valuation_extension_law : Prop := ∀ (σ : Type) [Fintype σ] (m : ℕ) (I : Finset (σ →₀ ℕ)), (∀ α, α ∈ I ↔ ∑ i, α i = m) →
  ∀ (b : σ → σ → ℝ) (ρ : ℝ), ρ = Fintype.card σ → ρ * (ρ + 1) * ∑ α ∈ I, ∑ i, ∑ j, α i * α j * b i j =
    I.card * (m * (m + ρ) * ∑ i, b i i + m * (m - 1) * ∑ i, ∑ j, b i j)

def effective_form_of_valuation_polynomial : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W), ∃ R : is_metric_interpolant K, ∀ (σ : Type) [Fintype σ] (e : Basis σ K W) m D φ, φ ≠ 0 →
    (∀ V, Over L Ω V → mem_valuation_relation_of_basis_power G e m D V φ) → EffectiveForm_1 L Ω (D + (m : ℚ) • R)

def subfield_valuation_condition_1 : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  (o : valuation_index_type (Fin 2)) (G : Finset W) (e : Basis (Fin 2) K W) M, ProjectiveKobayashiChain L Ω o G e M → ∀ m D φ, φ ≠ 0 →
    (∀ V, Over L Ω V → mem_valuation_relation_of_basis_power G e m D V φ) → ∃ (w : Fin m → W) (N : Fin m → is_metric_interpolant K),
      (∀ i, SiegelGeneratorStep L Ω G ⊥ (w i) (N i)) ∧ EffectiveForm_1 L Ω (∑ i, N i + D)

def ideal_growth_bound : Prop := ∀ ρ : ℕ, (∃ o : valuation_index_type (Fin ρ), ∀ i j, index_precedes o i j ↔ i < j) ∧
  ∃ o : valuation_index_type (Fin ρ), ∀ i j, index_precedes o i j ↔ j < i

def SeparatingFormFamily : Prop := field_tower_predicate_condition fun _ Ω K _ _ _ _ _ _ x => ∀ S : Finset K, ∃ F : IntermediateField Ω K,
  IsCurveFunctionField Ω F ∧ x ∈ F ∧ ∀ s ∈ S, s ∈ F

def weight_cutout_valuation_extension_condition : Prop := Base → FinitePlaceAffineData → WeightedRingFiltration
def valued_extension_of_normal_level_subgroup : Prop := Base → WeightedRingFiltration → siegel_family_valued_extension_condition
def polynomial_valuation_condition_17 : Prop := Base → FinitePlaceAffineData
def valued_intermediate_field_extension : Prop := Base → unit_ball_sum_decomposition
def prime_power_condition_1 : Prop := Base → norm_preserving_triangular_lifts
def valued_intermediate_field_restriction : Prop := Base → nonzero_element_with_shifted_bounds
def valued_intermediate_field_compatibility : Prop := Base → restriction_of_valuations_condition
def valuation_interpolation_condition : Prop := Base → root_relation_place_condition
def valued_intermediate_field_comparison : Prop := Base → nonzero_element_with_shifted_bounds → restriction_of_valuations_condition → common_nonzero_vector_of_positive_height
def analytic_growth_requirement : Prop := radical_certificate_analytic_growth
def adjoint_spectral_of_integral_extension : Prop := MatrixSplittingConditions
def residue_matrix_relation : Prop := Sub
def valued_intermediate_field_generation : Prop := Sub → valuative_field_condition
def number_field_valuation_comparison_2 : Prop := Fra_100
def intermediate_derivation_condition : Prop := Fra_100 → monomial_coefficient_condition
def weightless_point_mass_of_valuation_norm_mean : Prop := Fra_100 → WeightlessPointMass
def valued_intermediate_field_separation : Prop := valuation_extension_law
def valued_intermediate_field_lifting : Prop := effective_form_of_valuation_polynomial
def submodule_generation_bound : Prop := valuative_field_condition → Fra_100 → subfield_valuation_condition_1
def residue_ring_linear_independence_condition : Prop := ideal_growth_bound
def separated_basis_arithmetic_scheme_condition : Prop := Base → SeparatingFormFamily

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
