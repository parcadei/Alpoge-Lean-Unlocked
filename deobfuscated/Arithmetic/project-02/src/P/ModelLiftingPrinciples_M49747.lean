import P.ExistsCountableCompatibleExtension_M14867
import P.CoreHypotheses_M83913

noncomputable section

open NumberField Module MeasureTheory Metric
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.DifferentialExactness
open Genus_1 Genus_1.OppositeUnipotentFactorization

def laurent_subalgebra_condition {F : Type} [Field F] (g : ℕ) (A : Subalgebra F F⸨X⸩) : Prop :=
  (∀ f ∈ A, f.order ≤ 0) ∧ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g

def ConjugateTorusForms {E : Type} [Field E] (A : Subalgebra E E⸨X⸩) (S : Set E) (k : ℕ) (y z : E⸨X⸩) : Prop := y ∈ A ∧ z ∈ A ∧
  laurent_series_condition k y ∧ laurent_series_condition (k + 1) z ∧ BoundedFiltration S y ∧ BoundedFiltration S z ∧ ∀ a ∈ A, IsIntegral (Algebra.adjoin E {y}) a ∧
    ∃ c ∈ Algebra.adjoin E {y}, c ≠ 0 ∧ c * a ∈ Algebra.adjoin E {y, z}

def ring_lift_compatible : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g : ℕ) (A : Subalgebra F F⸨X⸩)
  (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E), 0 < g → laurent_subalgebra_condition g A → local_series_growth g v ι μ →
  ∃ (Ψ : F⸨X⸩ →+* E⸨X⸩) (J y z : E⸨X⸩), (∀ a : A, Ψ a.1 = ι a) ∧
    (∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) ∧
    (∀ (m : ℕ) (f : F⸨X⸩), (∀ n < 0, f.coeff n = 0) → (∀ n < 0, (Ψ f * J ^ m).coeff n = 0) ∧
      (Ψ f * J ^ m).coeff 0 = μ ^ m * algebraMap F E (f.coeff 0)) ∧
    ConjugateTorusForms (Algebra.adjoin E (Set.range ι)) {a | v a ≤ 1} (2 * g) y z

def number_field_local_absolute_value_bound : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : FinitePlace E),
  ∃ (B : Subalgebra E E⸨X⸩) (O : ValuationSubring E⸨X⸩), (∀ f, f ∈ B ↔ ∃ c, BoundedFiltration {a | w a ≤ c} f) ∧
    (∀ f ∈ B, f ∈ O ↔ BoundedFiltration {a | w a ≤ 1} f) ∧ (∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B) ∧
    (∀ f ∈ B, LaurentSeries.derivative E f ∈ B) ∧
    ∀ u ∈ Subfield.closure (B : Set E⸨X⸩), LaurentSeries.derivative E u / u ∈ O

def archimedean_bound_condition_8 : Prop := ∀ (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E] (g m : ℕ)
  (A : Subalgebra F F⸨X⸩) (v : AbsoluteValue F ℝ) (w : FinitePlace E) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), 0 < g →
  0 < m → laurent_subalgebra_condition g A → (∀ a, w (algebraMap F E a) ≤ 1 ↔ v a ≤ 1) → local_series_growth g w.1 ι μ → laurent_approximation m A η →
    series_approximation_condition m A η v → w (μ ^ m * algebraMap F E (η.coeff 0)) ≤ 1

def laurent_series_evaluation : Prop := ∃ (B : Subalgebra ℂ ℂ⸨X⸩) (ev : ℂ → B →ₐ[ℂ] ℂ), (∀ f, BoundedFiltration {a | ‖a‖ ≤ 1} f → f ∈ B) ∧
  (∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B) ∧ ∀ f : B,
    (∀ s ∈ ball (0 : ℂ) 1 \ {0}, HasSum (fun n : ℤ => f.1.coeff n * s ^ n) (ev s f)) ∧
    (∃ f' : B, f'.1 = LaurentSeries.derivative ℂ f.1 ∧ ∀ s ∈ ball (0 : ℂ) 1 \ {0}, HasDerivAt (ev · f) (ev s f') s) ∧
    (f ≠ 0 → {s ∈ ball (0 : ℂ) 1 \ {0} | ev s f = 0}.Countable) ∧ ((∀ n < 0, f.1.coeff n = 0) →
      DifferentiableOn ℂ (Function.update (ev · f) 0 (f.1.coeff 0)) (ball 0 1))

def laurent_sum_parameter_uniqueness : Prop := ∀ (k : ℕ) (y z : ℂ⸨X⸩) (s s' a b : ℂ), laurent_series_condition k y → laurent_series_condition (k + 1) z →
  BoundedFiltration {a | ‖a‖ ≤ 1} y → BoundedFiltration {a | ‖a‖ ≤ 1} z → (∀ t ∈ ({s, s'} : Set ℂ), t ∈ ball (0 : ℂ) (1 / 50) \ {0} ∧
    HasSum (fun n : ℤ => y.coeff n * t ^ n) a ∧ HasSum (fun n : ℤ => z.coeff n * t ^ n) b) → s = s'

def exists_valued_linear_form_bounds : Prop := (∀ (f : ℂ → ℂ) (r p : ℝ), 0 < r → 0 < p → DifferentiableOn ℂ f (ball 0 r) →
    ‖f 0‖ₑ ^ p * ENNReal.ofReal (r ^ 2) ≤ ∫⁻ s in ball (0 : ℂ) r, ‖f s‖ₑ ^ p) ∧
  ∀ (φ : ℂ → ℂ) (G : ℂ → ENNReal) (U : Set ℂ), IsOpen U → DifferentiableOn ℂ φ U → AEMeasurable G (volume.restrict U) →
    ∫⁻ s in U, G s * ‖deriv φ s‖ₑ ^ 2 ≤ ∫⁻ T : ℂ, ∑' s : {s // s ∈ U ∧ φ s = T}, G s

def finite_place_bound_condition_2 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g m : ℕ) (A : Subalgebra F F⸨X⸩)
  (σ : E →+* ℂ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), 0 < g → 0 < m → laurent_subalgebra_condition g A →
  local_series_growth g (InfinitePlace.mk σ).1 ι μ → laurent_approximation m A η → laurent_embedding_condition_1 m A η (σ.comp (algebraMap F E)) →
    ‖σ (μ ^ m * algebraMap F E (η.coeff 0))‖ ≤ 50 ^ m

def MarkedSubalgebraFamily : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
  (∀ a : InfinitePlace F → ℝ, ∑ w : InfinitePlace E, w.mult * a (w.comap (algebraMap F E)) =
    finrank F E * ∑ v : InfinitePlace F, v.mult * a v) ∧ ∃ r : FinitePlace E → FinitePlace F,
    (∀ w a, w (algebraMap F E a) ≤ 1 ↔ r w a ≤ 1) ∧ ∀ a : FinitePlace F → F, {v : FinitePlace F | v (a v) ≠ 1}.Finite →
      {w : FinitePlace E | w (algebraMap F E (a (r w))) ≠ 1}.Finite ∧
      ∑ᶠ w : FinitePlace E, Real.log (w (algebraMap F E (a (r w)))) = finrank F E * ∑ᶠ v : FinitePlace F, Real.log (v (a v))

def BaseChange : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (g : ℕ)
  (A : Subalgebra F F⸨X⸩) (h : ℝ), laurent_subalgebra_condition g A → laurent_subalgebra_condition g (exists_countable_compatible_extension A E) ∧
    (HeightLe_1 g A h → HeightLe_1 g (exists_countable_compatible_extension A E) (finrank F E * h))

def laurent_subalgebra_height_growth : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ), 0 < g →
  0 < m → laurent_subalgebra_condition g A → HeightLe_1 g A h → laurent_subalgebra_height_bound m A (m * (h + 4 * finrank ℚ F))

def differential_bound_shift : Prop := ∀ (g r : ℕ) (ε B : ℝ), 0 < g → sharp_mordell_bound_3 g r ε B → genus_rank_bound_1 g r ε (B + 4 * r)

def archimedean_height_bound_1 : Prop := CoreHypotheses → ring_lift_compatible

def absolute_height_condition_16 : Prop := ring_lift_compatible → number_field_local_absolute_value_bound → archimedean_bound_condition_8

def global_height_condition_3 : Prop := ring_lift_compatible → laurent_series_evaluation → laurent_sum_parameter_uniqueness → exists_valued_linear_form_bounds → finite_place_bound_condition_2

def arithmetic_absolute_value_condition_1 : Prop := CoreHypotheses → MarkedSubalgebraFamily → BaseChange

def absolute_value_growth_condition_13 : Prop := archimedean_bound_condition_8 → finite_place_bound_condition_2 → MarkedSubalgebraFamily → laurent_subalgebra_height_growth

def number_field_absolute_value_condition_89 : Prop := BaseChange → laurent_subalgebra_height_growth → differential_bound_shift

structure ModelLiftingPrinciples : Prop where
  prime_eq : number_field_local_absolute_value_bound
  convergent : laurent_series_evaluation
  real_nat_eq : laurent_sum_parameter_uniqueness
  valuation_matrix_of_block_normal_form : exists_valued_linear_form_bounds
  exists_finsupp_finite_place_exponents : MarkedSubalgebraFamily
  pull : archimedean_height_bound_1
  number_field_valuation_eq_2 : absolute_height_condition_16
  algebra_eq_1 : global_height_condition_3
  baseChange : arithmetic_absolute_value_condition_1
  absolute_value_comparison_of_valuation_growth : absolute_value_growth_condition_13
  number_field_log_eq : number_field_absolute_value_condition_89

theorem ModelLiftingPrinciples.top (s : ModelLiftingPrinciples) (c : CoreHypotheses) :
    differential_bound_shift := by
  have pull := s.pull c
  have number_field_valuation_eq_2 := s.number_field_valuation_eq_2 pull s.prime_eq
  have algebra_eq_1 := s.algebra_eq_1 pull s.convergent s.real_nat_eq s.valuation_matrix_of_block_normal_form
  have baseChange := s.baseChange c s.exists_finsupp_finite_place_exponents
  have absolute_value_comparison_of_valuation_growth := s.absolute_value_comparison_of_valuation_growth number_field_valuation_eq_2 algebra_eq_1 s.exists_finsupp_finite_place_exponents
  have number_field_log_eq := s.number_field_log_eq baseChange absolute_value_comparison_of_valuation_growth
  exact number_field_log_eq

end w_arith.PolynomialLinearAlgebra_1.DifferentialExactness
