import P.LaurentEmbeddingBound_M74981
import P.MordellBound_M70303

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1

variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F F⸨X⸩}

def local_character_expansion_condition (g : ℕ) (χ : Fin n → A →ₐ[F] E) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) : Prop := μ ≠ 0 ∧
  (∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧
  ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ (c : A →₀ E) (f : E⸨X⸩), f = (c.sum fun a e => e • ι a) ∧ f.order = -(k : ℤ) ∧
    f.leadingCoeff = 1 ∧ (∀ m, v (f.coeff m) ≤ 1) ∧ ∀ i, v (c.sum fun a e => e * χ i a) ≤ 1

def ideal_absolute_value_condition_1 (g : ℕ) (I : Ideal A) (w : AbsoluteValue F ℝ) : Prop :=
  ∃ (ι : A →ₐ[F] F⸨X⸩) (μ : F) (O : Subring F) (B : Subalgebra O A), local_series_growth g w ι μ ∧ (∀ a, a ∈ O ↔ w a ≤ 1) ∧
    (∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) ∧ Submodule.span F (B : Set A) = ⊤ ∧ Algebra.Smooth O B ∧
    Module.Finite O (B ⧸ I.comap B.val) ∧ Algebra.FormallyUnramified O (B ⧸ I.comap B.val)

def sharp_mordell_bound_for_ideal_height (g : ℕ) (I : Ideal A) (h : ℝ) : Prop := ∃ (E : Type) (_ : Field E) (_ : NumberField E)
  (_ : Algebra F E) (χ : Fin (finrank F (A ⧸ I)) → A →ₐ[F] E) (μ : InfinitePlace E → E) (ν : FinitePlace E → E),
    Function.Injective χ ∧ (∀ i, ∀ f ∈ I, χ i f = 0) ∧
    (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, local_character_expansion_condition g χ v.1 ι (μ v)) ∧ (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, local_character_expansion_condition g χ v.1 ι (ν v)) ∧
    {v : FinitePlace E | v (ν v) ≠ 1}.Finite ∧
    -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (ν v))) ≤ finrank F E * h

def uniform_approximation_bound_1 (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (A : Subalgebra F F⸨X⸩) (I : Ideal A) (S : Finset (FinitePlace F)), laurent_genus_condition g A → I ≠ ⊥ → I.IsRadical →
    finrank F (A ⧸ I) = n → (∀ w ∉ S, ideal_absolute_value_condition_1 g I w.1) →
      sharp_mordell_bound_for_ideal_height g I ((1 + ε) * (finite_place_set_weight (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B)

def sharp_mordell_height_condition_2 : Prop := ∀ g n r : ℕ, 0 < g → ∀ ε > (0 : ℝ), ∃ B : ℝ, uniform_approximation_bound_1 g n r ε B

def iteration_growth_condition (G : ℕ → ℕ) : Prop := ∀ s g n : ℕ, 0 < g → g + n ≤ s →
  sharp_mordell_bound_with_epsilon g n s (1 / (s + 1)) (G s) ∧ uniform_approximation_bound_1 g n s (1 / (s + 1)) (G s)

def sharp_mordell_condition_1 : Prop := iteration_growth_condition fun s => ack 19 (s + 5)

def mordell_height_condition : Prop := Computable (mordell_bound_1 23) ∧ iteration_growth_condition (mordell_bound_1 23)

end w_arith.PolynomialLinearAlgebra_1
