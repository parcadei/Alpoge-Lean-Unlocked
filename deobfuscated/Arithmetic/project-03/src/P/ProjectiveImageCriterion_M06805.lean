import P.RegularAwayFromPoleAlgebra_M37681
import P.ModelLiftingPrinciples_M49747
import P.ExistsFieldExtensionOfIntegral_M16617

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field
open Genus_1 Genus_1.OppositeUnipotentFactorization
open DifferentialExactness (laurent_subalgebra_condition)
open DenseRationalPlaceSystem (number_field_absolute_value_condition_12)

def regular_at_laurent_place {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (f : K) : Prop :=
  ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∃ y ∈ P, (j y).order < 0) → f ∈ P

def valuation_derivation_criterion_1 (P : ∀ {k K : Type} [Field k] [Field K] [Algebra k K], ℕ → (K →ₐ[k] k⸨X⸩) → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g : ℕ) (j : K →ₐ[k] k⸨X⸩), rational_bivariate_degree_condition k K g →
    (∃ t, (j t).order = 1) → P g j

def field_extension_type : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (φ : K), Transcendental k φ →
  FiniteDimensional k⟮φ⟯ K → Module.Finite (Algebra.adjoin k {φ}) (integralClosure (Algebra.adjoin k {φ}) K) ∧
    IsDedekindDomain (integralClosure (Algebra.adjoin k {φ}) K) ∧
    (∀ f : K, ∃ c ∈ Algebra.adjoin k {φ}, c ≠ 0 ∧ IsIntegral (Algebra.adjoin k {φ}) (c * f)) ∧
    (∀ m f, f ∈ bounded_degree_values k φ m ↔ IsIntegral (Algebra.adjoin k {φ}) f ∧ IsIntegral (Algebra.adjoin k {φ⁻¹}) (f / φ ^ m)) ∧
    ∀ f : K, IsIntegral (Algebra.adjoin k {φ}) f → ∀ᶠ m in atTop, f ∈ bounded_degree_values k φ m

def AbsoluteValueExtensionLaws : Prop := valuation_derivation_criterion_1 fun {k K} _ _ _ _ j => (∀ y, y ∈ regular_away_from_pole_algebra j ↔ ∃ f, regular_at_laurent_place j f ∧ j f = y) ∧
  ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∀ y ∈ P, 0 ≤ (j y).order) → ∀ y, 0 ≤ (j y).order → y ∈ P

def dedekind_extension_condition_5 : Prop := valuation_derivation_criterion_1 fun _ j => ∃ y, regular_at_laurent_place j y ∧ (j y).order < 0

def regular_away_from_pole_integral_closure : Prop := valuation_derivation_criterion_1 fun g j => laurent_subalgebra_condition g (regular_away_from_pole_algebra j) ∧ IsIntegrallyClosed (regular_away_from_pole_algebra j) ∧
  ∀ f, ∃ c ≠ 0, regular_at_laurent_place j c ∧ regular_at_laurent_place j (c * f)

def GeometricReductionHypotheses : Prop := ∀ (k : Type) [Field k] [PerfectField k] (g : ℕ) (C : FixedPairDecomposition k g), C.theta_value_entry_nonvanishing →
  IsIntegrallyClosed C.ring → C.pair_decomposition_condition fun _ : Unit => 1

structure ResidueFieldSpecialization (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) : Type 1 where
  w : FinitePlace F
  O : Subring F
  V : ValuationSubring K
  κ : Type
  L : Type
  [small : Field κ]
  [fil_101 : Field L]
  [algebra : Algebra κ L]
  ρ : V →+* L
  φ : V
  mem : ∀ a, (a ∈ O ↔ w a ≤ 1) ∧ (algebraMap F K a ∈ V ↔ w a ≤ 1)
  exists_theta_mem_mul_with_smul_identity : Function.Surjective ρ
  constants : ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap κ L).range
  prime_matrix_condition_of_siegel_geometry : rational_bivariate_degree_condition F K g ∧ rational_bivariate_degree_condition κ L g
  regular : ρ φ ∉ (algebraMap κ L).range ∧ finrank κ⟮ρ φ⟯ L = finrank F⟮φ.1⟯ K

attribute [instance] ResidueFieldSpecialization.small ResidueFieldSpecialization.fil_101 ResidueFieldSpecialization.algebra

def specialization_principle_1 (P : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}, ResidueFieldSpecialization F K g → Prop) :
    Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (D : ResidueFieldSpecialization F K g), P D

def Regular_1 : Prop := specialization_principle_1 fun {F K} _ _ _ _ _ D => Finite D.κ ∧ (∀ f, D.ρ f = 0 ↔ D.V.valuation f.1 < 1) ∧
  (∀ f : K, ∃ a, D.V.valuation f = D.V.valuation (algebraMap F K a)) ∧ ∀ ψ ∈ ({D.φ.1, D.φ.1⁻¹} : Set K),
    Module.Finite (Algebra.adjoin D.O {ψ}) (integralClosure (Algebra.adjoin D.O {ψ}) K) ∧
      ∀ f : K, IsIntegral (Algebra.adjoin D.O {ψ}) f ↔ f ∈ D.V ∧ IsIntegral (Algebra.adjoin F {ψ}) f

def exists_image_submodule_same_finrank : Prop := specialization_principle_1 fun {F K} _ _ _ _ _ D => ∀ W : Submodule F K, FiniteDimensional F W →
  ∃ W' : Submodule D.κ D.L, (W' : Set D.L) = D.ρ '' {f | f.1 ∈ W} ∧ finrank D.κ W' = finrank F W

def matrix_row_condition : Prop := specialization_principle_1 fun D => ∀ y : D.L, IsIntegral (Algebra.adjoin D.κ {D.ρ D.φ}) y ↔
  ∃ f : D.V, IsIntegral (Algebra.adjoin D.O {D.φ.1}) f.1 ∧ D.ρ f = y

def ResidueFieldSpecialization.residue_specialization_compatible {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : ResidueFieldSpecialization F K g)
    (j : K →ₐ[F] F⸨X⸩) : Prop := (∃ t, (j t).order = 1) ∧ 0 ≤ (j D.φ.1).order ∧ (j D.φ.1).coeff 0 ∈ D.O

def has_bounded_algebraic_relation : Prop := specialization_principle_1 fun {_ K} _ _ _ _ _ D => ∀ j, D.residue_specialization_compatible j → ∃ s u : K,
  IsIntegral (Algebra.adjoin D.O {D.φ.1}) s ∧ IsIntegral (Algebra.adjoin D.O {D.φ.1}) u ∧ (j s).order = 1 ∧
    D.V.valuation s = 1 ∧ D.w ((j u).coeff 0) = 1 ∧ ∀ f : K, IsIntegral (Algebra.adjoin D.O {D.φ.1}) f →
      0 ≤ (j f).order ∧ (j f).coeff 0 ∈ D.O ∧ ((j f).coeff 0 = 0 → IsIntegral (Algebra.adjoin D.O {D.φ.1}) (u * f / s))

def weighted_norm_specialization_condition : Prop := specialization_principle_1 fun {F _} _ _ _ _ _ D => ∀ j, D.residue_specialization_compatible j → ∃ (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩)
  (τ : D.O →+* D.κ) (j' : D.L →ₐ[D.κ] D.κ⸨X⸩), has_unit_multiplier μ Φ ∧ Function.Surjective τ ∧ (∃ t, (j' t).order = 1) ∧
    ∀ f : D.V, regular_at_laurent_place j f.1 → regular_at_laurent_place j' (D.ρ f) ∧ ∃ y : D.O⸨X⸩, y.map D.O.subtype = Φ (j f.1) ∧ y.map τ = j' (D.ρ f)

def ProjectiveImageCriterion : Prop := specialization_principle_1 fun {F _} _ _ _ _ {g} D => ∀ j, 0 < g → D.residue_specialization_compatible j → ∃ (C : FixedPairDecomposition D.O g) (μ : Fˣ)
  (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), C.theta_value_entry_nonvanishing ∧ (C.pair_decomposition_condition fun _ : Unit => 1) ∧ has_unit_multiplier μ Φ ∧
    (regular_away_from_pole_algebra j).map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (C.map D.O.subtype).ring

def zilber_pink_height_condition_1 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (j : K →ₐ[F] F⸨X⸩), 0 < g →
  rational_bivariate_degree_condition F K g → (∃ t, (j t).order = 1) → laurent_subalgebra_condition g (regular_away_from_pole_algebra j) ∧
    (∃ C : FixedPairDecomposition F g, C.theta_value_entry_nonvanishing ∧ (C.pair_decomposition_condition fun _ : Unit => 1) ∧ C.ring = regular_away_from_pole_algebra j) ∧
    ∀ w : FinitePlace F, residue_specialization_preserving_finrank K g w.1 → ∃ (O : Subring F) (C : FixedPairDecomposition O g) (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩),
      (∀ a, a ∈ O ↔ w a ≤ 1) ∧ C.theta_value_entry_nonvanishing ∧ (C.pair_decomposition_condition fun _ : Unit => 1) ∧ has_unit_multiplier μ Φ ∧
        (regular_away_from_pole_algebra j).map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (C.map O.subtype).ring

def SchemeSetting_1 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (j : K →ₐ[F] F⸨X⸩), 0 < g →
  rational_bivariate_degree_condition F K g → (∃ t, (j t).order = 1) → laurent_genus_condition g (regular_away_from_pole_algebra j) ∧
    ∀ w : FinitePlace F, w (small g) = 1 → residue_specialization_preserving_finrank K g w.1 → GoodReduction_1 g (regular_away_from_pole_algebra j) w.1

def series_height_of_laurent_height : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ),
  laurent_subalgebra_height_bound m A h → series_algebra_height_condition m A h

def dedekind_number_field_condition_37 : Prop := ∀ (g r : ℕ) (ε B : ℝ), 0 < g → 0 ≤ ε → ε ≤ 1 → genus_rank_bound_1 g r ε B →
  height_approximation_condition_2 g r ε (B + 2 * r * small g)

def dedekind_number_field_of_scheme_setting : Prop := SchemeSetting_1 → dedekind_number_field_condition_37

def number_field_of_closure : Prop := field_extension_type → AbsoluteValueExtensionLaws

def number_field_closure_condition : Prop := field_extension_type → AbsoluteValueExtensionLaws → dedekind_extension_condition_5

def dedekind_closure_criterion : Prop := CoreHypotheses → field_extension_type → AbsoluteValueExtensionLaws → dedekind_extension_condition_5 → regular_away_from_pole_integral_closure

def geometric_reduction_of_core_hypotheses : Prop := CoreHypotheses → GeometricReductionHypotheses

def dedekind_domain_of_regular_extension : Prop := field_extension_type → Regular_1 → exists_image_submodule_same_finrank

def matrix_row_condition_of_dedekind : Prop := field_extension_type → Regular_1 → exists_image_submodule_same_finrank → matrix_row_condition

def ideal_factorization_condition_2 : Prop := field_extension_type → Regular_1 → matrix_row_condition → has_bounded_algebraic_relation

def regularity_comparison_condition : Prop := CoreHypotheses → field_extension_type → AbsoluteValueExtensionLaws → Regular_1 → matrix_row_condition → has_bounded_algebraic_relation → weighted_norm_specialization_condition

def dedekind_place_condition_1 : Prop := CoreHypotheses → AbsoluteValueExtensionLaws → regular_away_from_pole_integral_closure → GeometricReductionHypotheses → Regular_1 → exists_image_submodule_same_finrank → weighted_norm_specialization_condition → ProjectiveImageCriterion

def dedekind_global_reduction : Prop := CoreHypotheses → regular_away_from_pole_integral_closure → GeometricReductionHypotheses → ProjectiveImageCriterion → zilber_pink_height_condition_1

def scheme_dedekind_condition_of_abs_value : Prop := number_field_absolute_value_condition_12 → series_height_of_laurent_height → dedekind_number_field_of_scheme_setting

structure ModelLiftingPrinciples : Prop where
  closure : field_extension_type
  regular : Regular_1
  number_field_condition_5 : series_height_of_laurent_height
  absolute_value_extension_laws : number_field_of_closure
  dedekind_condition_6 : number_field_closure_condition
  card_mul_error_le : dedekind_closure_criterion
  pointwise_stabilizer_1 : geometric_reduction_of_core_hypotheses
  dimension : dedekind_domain_of_regular_extension
  exists_theta_mem_mul_with_smul_identity : matrix_row_condition_of_dedekind
  parameter : ideal_factorization_condition_2
  expansion : regularity_comparison_condition
  model : dedekind_place_condition_1
  uniform_bound_of_projective_generators_1 : dedekind_global_reduction
  dedekind_number_field_condition_15 : scheme_dedekind_condition_of_abs_value

theorem ModelLiftingPrinciples.top (s : ModelLiftingPrinciples) (c : CoreHypotheses) (p : number_field_absolute_value_condition_12) :
    zilber_pink_height_condition_1 ∧ dedekind_number_field_of_scheme_setting := by
  have absolute_value_extension_laws := s.absolute_value_extension_laws s.closure
  have dedekind_condition_6 := s.dedekind_condition_6 s.closure absolute_value_extension_laws
  have card_mul_error_le := s.card_mul_error_le c s.closure absolute_value_extension_laws dedekind_condition_6
  have pointwise_stabilizer_1 := s.pointwise_stabilizer_1 c
  have dimension := s.dimension s.closure s.regular
  have exists_theta_mem_mul_with_smul_identity := s.exists_theta_mem_mul_with_smul_identity s.closure s.regular dimension
  have parameter := s.parameter s.closure s.regular exists_theta_mem_mul_with_smul_identity
  have expansion := s.expansion c s.closure absolute_value_extension_laws s.regular exists_theta_mem_mul_with_smul_identity parameter
  have model := s.model c absolute_value_extension_laws card_mul_error_le pointwise_stabilizer_1 s.regular dimension expansion
  have uniform_bound_of_projective_generators_1 := s.uniform_bound_of_projective_generators_1 c card_mul_error_le pointwise_stabilizer_1 model
  have dedekind_number_field_condition_15 := s.dedekind_number_field_condition_15 p s.number_field_condition_5
  exact ⟨uniform_bound_of_projective_generators_1, dedekind_number_field_condition_15⟩

end w_arith.PolynomialLinearAlgebra_1.Field
