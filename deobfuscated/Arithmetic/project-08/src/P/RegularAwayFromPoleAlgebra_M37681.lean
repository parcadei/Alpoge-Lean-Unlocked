import P.ExistsCountableCompatibleExtension_M14867

noncomputable section

open NumberField Height Module Filter IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1

section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

def bounded_degree_values (φ : K) (m : ℕ) : Submodule k K := Submodule.span k
  {f | IsIntegral (Algebra.adjoin k {φ}) f ∧ IsIntegral (Algebra.adjoin k {φ⁻¹}) (f / φ ^ m)}

variable (K) in
def rational_bivariate_degree_condition (g : ℕ) : Prop := (∃ φ, φ ∉ (algebraMap k K).range) ∧ ∀ φ ∉ (algebraMap k K).range, Transcendental k φ ∧
  FiniteDimensional k⟮φ⟯ K ∧ ∀ᶠ m in atTop, finrank k (bounded_degree_values k φ m) + g = m * finrank k⟮φ⟯ K + 1

variable {k}

def regular_away_from_pole_algebra (j : K →ₐ[k] k⸨X⸩) : Subalgebra k k⸨X⸩ := Algebra.adjoin k
  (j '' {f | ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∃ y ∈ P, (j y).order < 0) → f ∈ P})

variable (K) in
def residue_specialization_preserving_finrank (g : ℕ) (w : AbsoluteValue k ℝ) : Prop := ∃ (V : ValuationSubring K) (κ L : Type) (_ : Field κ)
  (_ : Field L) (_ : Algebra κ L) (ρ : V →+* L) (φ : V), (∀ a, algebraMap k K a ∈ V ↔ w a ≤ 1) ∧ Function.Surjective ρ ∧
    ρ '' {f | f.1 ∈ (algebraMap k K).range} = (algebraMap κ L).range ∧ rational_bivariate_degree_condition κ L g ∧
    ρ φ ∉ (algebraMap κ L).range ∧ finrank κ⟮ρ φ⟯ L = finrank k⟮φ.1⟯ K

end

def series_algebra_height_condition {F : Type} [Field F] [NumberField F] (m : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ) : Prop := ∀ (n : ℕ)
  (η : Fin n → F⸨X⸩) (a : InfinitePlace F → Fˣ) (b : FinitePlace F → Fˣ), (∀ i, laurent_approximation m A (η i)) →
  (∃ i, (η i).coeff 0 ≠ 0) → (∀ i σ, laurent_embedding_condition_1 m A ((a (InfinitePlace.mk σ) : F) • η i) σ) →
  (∀ i v, series_approximation_condition m A ((b v : F) • η i) v.1) → {v : FinitePlace F | v (b v) ≠ 1}.Finite →
    logHeight (fun i => (η i).coeff 0) + (∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) +
      ∑ᶠ v : FinitePlace F, Real.log (v (b v))) ≤ h

def height_approximation_condition_2 (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F E K : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [Field K] [Algebra F K] (j : K →ₐ[F] F⸨X⸩) (S : Finset (FinitePlace F)), finrank ℚ F ≤ r →
  rational_bivariate_degree_condition F K g → (∃ t, (j t).order = 1) → (∀ w ∉ S, residue_specialization_preserving_finrank K g w.1) → ∀ m : ℕ, 0 < m →
    series_algebra_height_condition m (exists_countable_compatible_extension (regular_away_from_pole_algebra j) E) (m * finrank F E *
      ((1 + ε) * (finite_place_set_weight (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B))

end w_arith.PolynomialLinearAlgebra_1
