import P.ModelLiftingPrinciples_M49747
import P.CharacterExpansionCondition_M14599

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.LocalGermData
open Genus_1 (laurent_series_condition BoundedFiltration)
open Genus_1.OppositeUnipotentFactorization (CoreHypotheses)
open DifferentialExactness (laurent_subalgebra_condition ring_lift_compatible number_field_local_absolute_value_bound laurent_series_evaluation laurent_sum_parameter_uniqueness exists_valued_linear_form_bounds MarkedSubalgebraFamily)

def archimedean_estimate_3 : Prop := ∀ (E : Type) [Field E] (S : Subring E) (k : ℕ) (u : E⸨X⸩), laurent_series_condition k u → BoundedFiltration S u →
  BoundedFiltration S u⁻¹

def chart_good_locus : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g n m : ℕ) (A : Subalgebra F F⸨X⸩)
  (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), laurent_embedding_bound_1 g χ v ι μ →
  character_expansion_condition m χ η → local_series_growth g v ι μ ∧ ∃ (y : E⸨X⸩) (a : Fin n → E) (N : ℕ), laurent_series_condition (2 * g) y ∧
    BoundedFiltration {b | v b ≤ 1} y ∧ (∀ i, v (a i) ≤ 1) ∧ ∀ Ψ : F⸨X⸩ →+* E⸨X⸩, (∀ b : A, Ψ b.1 = ι b) →
      (∏ i, (y - algebraMap E _ (a i))) ^ N * Ψ η ∈ Submodule.span (Algebra.adjoin E (Set.range ι))
        (Set.range fun b : Fin m → A => ∏ i, Ψ (LaurentSeries.derivative F (b i).1))

def global_absolute_value_condition_7 : Prop := ∀ (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E] (g n m : ℕ)
  (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue F ℝ) (w : FinitePlace E) (ι : A →ₐ[F] E⸨X⸩) (μ : E)
  (η : F⸨X⸩), 0 < g → 0 < m → laurent_subalgebra_condition g A → (∀ a, w (algebraMap F E a) ≤ 1 ↔ v a ≤ 1) → laurent_embedding_bound_1 g χ w.1 ι μ →
    character_expansion_condition m χ η → series_approximation_condition m A η v → w (μ ^ m * algebraMap F E (η.coeff 0)) ≤ 1

def scaled_laurent_constant_coeff_bound : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g n m : ℕ) (A : Subalgebra F F⸨X⸩)
  (χ : Fin n → A →ₐ[F] F) (σ : E →+* ℂ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), 0 < g → 0 < m → laurent_subalgebra_condition g A →
  laurent_embedding_bound_1 g χ (InfinitePlace.mk σ).1 ι μ → character_expansion_condition m χ η → laurent_embedding_condition_1 m A η (σ.comp (algebraMap F E)) →
    ‖σ (μ ^ m * algebraMap F E (η.coeff 0))‖ ≤ 50 ^ m

def character_extension_height_bound : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (g n : ℕ)
  (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F), laurent_subalgebra_condition g A → laurent_subalgebra_condition g (exists_countable_compatible_extension A E) ∧
    ∃ χ' : Fin n → exists_countable_compatible_extension A E →ₐ[E] E, compatible_character_extensions χ χ' ∧
      ∀ h : ℝ, character_height_bound g χ h → character_height_bound g χ' (finrank F E * h)

def number_field_absolute_value_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (g n m : ℕ) (A : Subalgebra F F⸨X⸩)
  (χ : Fin n → A →ₐ[F] F) (h : ℝ), 0 < g → 0 < m → laurent_subalgebra_condition g A → character_height_bound g χ h →
    character_family_height_bound m χ (m * (h + 4 * finrank ℚ F))

def global_absolute_value_bound : Prop := ∀ (g n r : ℕ) (ε B : ℝ), 0 < g → sharp_mordell_bound_with_epsilon g n r ε B → pointed_mordell_bound g n r ε (B + 4 * r)

def genus_rank_bound_of_pointed_mordell : Prop := ∀ (g r : ℕ) (ε B : ℝ), pointed_mordell_bound g 0 r ε B → genus_rank_bound_1 g r ε B

def number_field_absolute_value_bound_13 : Prop := ring_lift_compatible → number_field_local_absolute_value_bound → archimedean_estimate_3 → chart_good_locus → global_absolute_value_condition_7

def absolute_value_condition_71 : Prop := ring_lift_compatible → laurent_series_evaluation → laurent_sum_parameter_uniqueness → exists_valued_linear_form_bounds → chart_good_locus → scaled_laurent_constant_coeff_bound

def number_field_bound_condition_11 : Prop := CoreHypotheses → MarkedSubalgebraFamily → character_extension_height_bound

def absolute_height_condition_33 : Prop := MarkedSubalgebraFamily → global_absolute_value_condition_7 → scaled_laurent_constant_coeff_bound → number_field_absolute_value_bound

def arithmetic_absolute_value_condition : Prop := character_extension_height_bound → number_field_absolute_value_bound → global_absolute_value_bound

structure ModelLiftingPrinciples : Prop where
  field_condition_13 : archimedean_estimate_3
  clear : chart_good_locus
  absolute_value_condition_49 : number_field_absolute_value_bound_13
  archimedean_bound_11 : absolute_value_condition_71
  absolute_value_compatibility_3 : number_field_bound_condition_11
  absolute_value_compatibility_4 : absolute_height_condition_33
  absolute_value_condition_7 : arithmetic_absolute_value_condition
  absolute_value_bound_35 : genus_rank_bound_of_pointed_mordell

theorem ModelLiftingPrinciples.top (h : ModelLiftingPrinciples) (cells : CoreHypotheses) (pull : ring_lift_compatible) (prime_eq : number_field_local_absolute_value_bound) (convergent : laurent_series_evaluation)
    (real_nat_eq : laurent_sum_parameter_uniqueness) (valuation_matrix_of_block_normal_form : exists_valued_linear_form_bounds) (exists_finsupp_finite_place_exponents : MarkedSubalgebraFamily) : global_absolute_value_bound ∧ genus_rank_bound_of_pointed_mordell := by
  have field_condition_13 : archimedean_estimate_3 := h.field_condition_13
  have clear : chart_good_locus := h.clear
  have absolute_value_condition_49 : global_absolute_value_condition_7 := h.absolute_value_condition_49 pull prime_eq field_condition_13 clear
  have archimedean_bound_11 : scaled_laurent_constant_coeff_bound := h.archimedean_bound_11 pull convergent real_nat_eq valuation_matrix_of_block_normal_form clear
  have absolute_value_compatibility_3 : character_extension_height_bound := h.absolute_value_compatibility_3 cells exists_finsupp_finite_place_exponents
  have absolute_value_compatibility_4 : number_field_absolute_value_bound := h.absolute_value_compatibility_4 exists_finsupp_finite_place_exponents absolute_value_condition_49 archimedean_bound_11
  have absolute_value_condition_7 : global_absolute_value_bound := h.absolute_value_condition_7 absolute_value_compatibility_3 absolute_value_compatibility_4
  have absolute_value_bound_35 : genus_rank_bound_of_pointed_mordell := h.absolute_value_bound_35
  exact ⟨absolute_value_condition_7, absolute_value_bound_35⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.LocalGermData
