import P.GermEmbedding_M47192
import P.Value_M83667

noncomputable section

open NumberField Filter
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1

def finite_bad_character_and_ideal_places : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g →
  laurent_genus_condition g A → (∀ (n : ℕ) (χ : Fin n → A →ₐ[F] F), Function.Injective χ →
    {w : FinitePlace F | ¬ sharp_mordell_character_bound g χ w.1}.Finite) ∧
      ∀ I : Ideal A, I ≠ ⊥ → I.IsRadical → {w : FinitePlace F | ¬ ideal_absolute_value_condition_1 g I w.1}.Finite

namespace valuation_operator_compatibility.uniform_extension_property
open CartierDivisor

def laurent_generators_with_cofinite_embeddings : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g →
  laurent_genus_condition g A → ∃ T : Finset A, Algebra.adjoin F (T : Set A) = ⊤ ∧ ∀ᶠ w : FinitePlace F in cofinite,
    ∃ (ι : A →ₐ[F] F⸨X⸩) (O : Subring F), laurent_embedding_bound_2 g w.1 ι 1 (Algebra.adjoin O (T : Set A))

def eventually_bounded_character_family : Prop := ∀ (F R : Type) [Field F] [NumberField F] [CommRing R] [Algebra F R] (T : Finset R) (n : ℕ)
  (χ : Fin n → R →ₐ[F] F), Algebra.adjoin F (T : Set R) = ⊤ → Function.Injective χ →
    ∀ᶠ w : FinitePlace F in cofinite, ∀ O : Subring F, (∀ a, a ∈ O ↔ w a ≤ 1) →
      bounded_character_family χ (Algebra.adjoin O (T : Set R)) w

def eventually_finite_unramified_quotient : Prop := ∀ (F R : Type) [Field F] [NumberField F] [CommRing R] [Algebra F R] (T : Finset R)
  (I : Ideal R), I.IsRadical → Module.Finite F (R ⧸ I) → ∀ᶠ w : FinitePlace F in cofinite, ∀ (O : Subring F)
    (B : Subalgebra O R), (∀ a, a ∈ O ↔ w a ≤ 1) → B = Algebra.adjoin O (T : Set R) →
      Module.Finite O (B ⧸ I.comap B.val) ∧ Algebra.FormallyUnramified O (B ⧸ I.comap B.val)

def number_field_ideal_bound_17 : Prop := Genus_1.OppositeUnipotentFactorization.CoreHypotheses → PolynomialHeights_1.global_abs_value_bound → laurent_generators_with_cofinite_embeddings

theorem ideal_bound_of_projective_generators (uniform_bound_of_projective_generators_1 : laurent_generators_with_cofinite_embeddings) (points : eventually_bounded_character_family) (divisor : eventually_finite_unramified_quotient) (finrank_quotient_eq_index : laurent_fiber_multiplicity_condition) :
    finite_bad_character_and_ideal_places := by
  intro F _ _ g A pos hA
  obtain ⟨T, hT, h⟩ := uniform_bound_of_projective_generators_1 F g A pos hA
  refine ⟨fun n χ hχ => eventually_cofinite.1 ?_, fun I h₀ hI => eventually_cofinite.1 ?_⟩
  · filter_upwards [h, points F A T n χ hT hχ] with w ⟨ι, O, a, b, c, d, e⟩ h'
    exact ⟨ι, 1, O, _, a, b, c, d, e, h' O b⟩
  · filter_upwards [h, divisor F A T I hI (finrank_quotient_eq_index F g A I hA h₀)] with w ⟨ι, O, a, b, c, d, e⟩ h'
    exact ⟨ι, 1, O, _, a, b, c, d, e, h' O _ b rfl⟩

end valuation_operator_compatibility.uniform_extension_property
end w_arith.PolynomialLinearAlgebra_1
