import P.ProjectiveImageCriterion_M06805

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field.IntegralFieldExtensions_1
open Genus_1 Genus_1.OppositeUnipotentFactorization
open DifferentialExactness (laurent_subalgebra_condition)

def laurent_series_embedding_condition {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (A : Subalgebra k k⸨X⸩) : Prop :=
  A ≤ j.range ∧ ∀ f, ∃ c ∈ A, c ≠ 0 ∧ c * j f ∈ A

def ApproximateInvariantBounds : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (φ : K), Transcendental k φ →
  FiniteDimensional k⟮φ⟯ K → ∃ c : ℤ, ∀ m : ℕ, |(finrank k (bounded_degree_values k φ m) : ℤ) - m * finrank k⟮φ⟯ K| ≤ c

def intermediate_field_arithmetic_condition_2 : Prop := ∀ (k : Type) [Field k] (g d : ℕ) (A : Subalgebra k k⸨X⸩) (I : Ideal A) (W : Submodule k A),
  laurent_subalgebra_condition g A → I ≠ ⊥ → (∀ f, f ∈ W ↔ f ∈ I ∧ -(d : ℤ) ≤ f.1.order) → finrank k (A ⧸ I) + 3 * g ≤ d →
    finrank k W + g + finrank k (A ⧸ I) = d + 1

def is_compatible_complex_structure : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g : ℕ) (j : K →ₐ[k] k⸨X⸩)
  (A : Subalgebra k k⸨X⸩), laurent_subalgebra_condition g A → IsIntegrallyClosed A → laurent_series_embedding_condition j A →
    rational_bivariate_degree_condition k K g ∧ (∃ t, (j t).order = 1) ∧ regular_away_from_pole_algebra j = A

def exists_function_field_with_good_reduction_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g → laurent_genus_condition g A →
  ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (j : K →ₐ[F] F⸨X⸩), rational_bivariate_degree_condition F K g ∧ (∃ t, (j t).order = 1) ∧
    regular_away_from_pole_algebra j = A ∧ ∀ w : FinitePlace F, GoodReduction_1 g A w.1 → residue_specialization_preserving_finrank K g w.1

def submodule_group_condition_2 : Prop := field_extension_type → ApproximateInvariantBounds

def number_field_descent_condition_18 : Prop := CoreHypotheses → intermediate_field_arithmetic_condition_2

def reduction_at_place_of_model_hypotheses : Prop := CoreHypotheses → field_extension_type → AbsoluteValueExtensionLaws → ApproximateInvariantBounds → intermediate_field_arithmetic_condition_2 → is_compatible_complex_structure

structure ModelLiftingPrinciples : Prop where
  slope : submodule_group_condition_2
  submodule_eq_1 : number_field_descent_condition_18
  local_section_differential : reduction_at_place_of_model_hypotheses

theorem ModelLiftingPrinciples.top (s : ModelLiftingPrinciples) (c : CoreHypotheses) (l : field_extension_type) (p : AbsoluteValueExtensionLaws) :
    is_compatible_complex_structure := by
  have slope := s.slope l
  have submodule_eq_1 := s.submodule_eq_1 c
  have local_section_differential := s.local_section_differential c l p slope submodule_eq_1
  exact local_section_differential

end w_arith.PolynomialLinearAlgebra_1.Field.IntegralFieldExtensions_1
