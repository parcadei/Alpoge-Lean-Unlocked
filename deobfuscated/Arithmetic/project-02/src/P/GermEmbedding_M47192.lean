import P.LocalCharacterExpansionCondition_M56556
import P.CoreHypotheses_M83913
import P.ExistsFieldExtensionOfIntegral_M16617

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.CartierDivisor
open DenseRationalPlaceSystem
open Genus_1.OppositeUnipotentFactorization (CoreHypotheses)

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] {A : Subalgebra F F⸨X⸩}

def GeneratingFieldBaseChange {A' : Subalgebra L L⸨X⸩} (j : A →+* A') : Prop :=
  (∀ f, (j f).1 = f.1.map (algebraMap F L)) ∧ Submodule.span L (Set.range j) = ⊤

def laurent_embedding_bound_2 (g : ℕ) (w : AbsoluteValue F ℝ) (ι : A →ₐ[F] F⸨X⸩) (μ : F) {O : Subring F} (B : Subalgebra O A) : Prop :=
  local_series_growth g w ι μ ∧ (∀ a, a ∈ O ↔ w a ≤ 1) ∧ (∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) ∧
    Submodule.span F (B : Set A) = ⊤ ∧ Algebra.Smooth O B

def bounded_character_family {R : Type} [CommRing R] [Algebra F R] {n : ℕ} (χ : Fin n → R →ₐ[F] L) (B : Set R) (v : L → ℝ) : Prop :=
  ∀ i, (∀ f ∈ B, v (χ i f) ≤ 1) ∧ ∀ j ≠ i, ∃ f ∈ B, v (χ i f - χ j f) = 1
end

def GermEmbedding : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] (A : Subalgebra F F⸨X⸩),
  (∃ (A' : Subalgebra L L⸨X⸩) (j : A →+* A'), GeneratingFieldBaseChange j) ∧ ∀ (A' : Subalgebra L L⸨X⸩) (j : A →+* A'),
    GeneratingFieldBaseChange j → (∀ (ι : Type) (b : ι → A), LinearIndependent F b → LinearIndependent L (j ∘ b)) ∧
      ∀ (T : Type) [CommRing T] [Algebra L T] (φ : A →+* T),
        (∀ c, φ (algebraMap F A c) = algebraMap L T (algebraMap F L c)) → ∃ φ' : A' →ₐ[L] T, ∀ f, φ' (j f) = φ f

def absolute_value_extension_condition_19 : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] (g : ℕ) (A : Subalgebra F F⸨X⸩)
  (A' : Subalgebra L L⸨X⸩) (j : A →+* A'), GeneratingFieldBaseChange j → laurent_genus_condition g A → laurent_genus_condition g A'

def absolute_value_comparison_condition_9 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (g : ℕ)
  (A : Subalgebra F F⸨X⸩) (A' : Subalgebra L L⸨X⸩) (j : A →+* A') (w : FinitePlace F) (v : FinitePlace L) ι μ
  (O : Subring F) (B : Subalgebra O A), 0 < g → GeneratingFieldBaseChange j → laurent_genus_condition g A → v ∈ exists_field_extension_of_integral L {w} →
  laurent_embedding_bound_2 g w.1 ι μ B → ∃ (ι' : A' →ₐ[L] L⸨X⸩) (O' : Subring L) (B' : Subalgebra O' A'),
    laurent_embedding_bound_2 g v.1 ι' (algebraMap F L μ) B' ∧ (B' : Set A') = Submodule.span O' (j '' B)

def laurent_fiber_multiplicity_condition : Prop := ∀ (F : Type) [Field F] (g : ℕ) (A : Subalgebra F F⸨X⸩) (I : Ideal A), laurent_genus_condition g A →
  I ≠ ⊥ → Module.Finite F (A ⧸ I)

def dedekind_bound_1 : Prop := ∀ (F R : Type) [Field F] [NumberField F] [CommRing R] [Algebra F R] (I : Ideal R),
  I.IsRadical → Module.Finite F (R ⧸ I) → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
    (χ : Fin (finrank F (R ⧸ I)) → R →ₐ[F] L), IsGalois F L ∧ finrank F L ≤ (finrank F (R ⧸ I)).factorial ∧
      Function.Injective χ ∧ (∀ i, ∀ f ∈ I, χ i f = 0) ∧ ∀ σ : L ≃ₐ[F] L, (∀ i, ∃ i', ∀ f, σ (χ i f) = χ i' f) ∧
        ((∀ i f, σ (χ i f) = χ i f) → σ = 1)

def bounded_characters_of_unramified_quotient : Prop := ∀ (F L R : Type) [Field F] [Field L] [NumberField L] [Algebra F L] [CommRing R]
  [Algebra F R] (n : ℕ) (I : Ideal R) (χ : Fin n → R →ₐ[F] L) (v : FinitePlace L) (O : Subring F) (B : Subalgebra O R),
  (∀ a ∈ O, v (algebraMap F L a) ≤ 1) → Submodule.span F (B : Set R) = ⊤ → Module.Finite O (B ⧸ I.comap B.val) →
  Algebra.FormallyUnramified O (B ⧸ I.comap B.val) → Function.Injective χ → (∀ i, ∀ f ∈ I, χ i f = 0) →
    bounded_character_family χ B v

def unramified_of_bounded_characters : Prop := ∀ (F L R : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] [CommRing R] [Algebra F R] (n : ℕ) (χ : Fin n → R →ₐ[F] L) (B : Set R) (w : FinitePlace F),
  (∀ σ : L ≃ₐ[F] L, (∀ i, ∃ i', ∀ f, σ (χ i f) = χ i' f) ∧ ((∀ i f, σ (χ i f) = χ i f) → σ = 1)) →
  (∀ v ∈ exists_field_extension_of_integral L {w}, bounded_character_family χ B v) → Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal

def place_height_condition_2 : Prop := ∀ (F L E : Type) [Field F] [Field L] [Field E] [Algebra F L] [Algebra L E] [Algebra F E]
  [IsScalarTower F L E] (g n : ℕ) (A : Subalgebra F F⸨X⸩) (A' : Subalgebra L L⸨X⸩) (j : A →+* A')
  (χ : Fin n → A →ₐ[F] E) (χ' : Fin n → A' →ₐ[L] L) (v : AbsoluteValue E ℝ) ι' μ, GeneratingFieldBaseChange j →
  (∀ i f, χ i f = algebraMap L E (χ' i (j f))) → laurent_embedding_bound_1 g χ' v ι' μ → ∃ ι, local_character_expansion_condition g χ v ι μ

def SubmoduleDescent : Prop := ∀ (g n r : ℕ) (ε B : ℝ), 0 < g → 0 ≤ ε → ε ≤ 1 → 0 ≤ B →
  sharp_mordell_bound_with_epsilon g n (r * n.factorial) ε B → uniform_approximation_bound_1 g n r ε (B + 2 * r * n.factorial)

def number_field_norm_reduction : Prop := CoreHypotheses → GermEmbedding → absolute_value_extension_condition_19
def number_field_place_condition_22 : Prop := CoreHypotheses → number_field_absolute_value_condition_12 → GermEmbedding → absolute_value_comparison_condition_9
def absolute_value_bound_condition_28 : Prop := CoreHypotheses → laurent_fiber_multiplicity_condition
def absolute_value_specialization_condition : Prop := number_field_absolute_value_condition_12 → extension_discriminant_place_bound → GermEmbedding → absolute_value_extension_condition_19 → absolute_value_comparison_condition_9 → laurent_fiber_multiplicity_condition →
  dedekind_bound_1 → bounded_characters_of_unramified_quotient → unramified_of_bounded_characters → place_height_condition_2 → SubmoduleDescent

theorem abelian_height_bound_of_germ_embedding (ext : GermEmbedding) (has_100 : number_field_norm_reduction) (model : number_field_place_condition_22) (finrank_quotient_eq_index : absolute_value_bound_condition_28)
    (split : dedekind_bound_1) (exists_uniform_weight_relation : bounded_characters_of_unramified_quotient) (aeval_unramified_of_derivations_eq_zero : unramified_of_bounded_characters) (scaled_ball_mean_le_integral : place_height_condition_2)
    (last : absolute_value_specialization_condition) (c : CoreHypotheses) (sums_1 : number_field_absolute_value_condition_12) (abelian_height_galois_bound : extension_discriminant_place_bound) : SubmoduleDescent :=
  last sums_1 abelian_height_galois_bound ext (has_100 c ext) (model c sums_1 ext) (finrank_quotient_eq_index c) split exists_uniform_weight_relation aeval_unramified_of_derivations_eq_zero scaled_ball_mean_le_integral

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.CartierDivisor
