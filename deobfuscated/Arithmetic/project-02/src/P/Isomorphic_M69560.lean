import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import P.AbelianVariety_M83666
import P.ComputableNatMul_M19748

open ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1

open NumberField CategoryTheory

def Isomorphic_1 {K : faltings_data} (A B : AbelianVariety_2 K) : Prop :=
  ∃ (f : A.X ≅ B.X) (φ : faltings_model_data A →+ faltings_model_data B), ∀ P,
    (φ P).point_morphism_1 = P.point_morphism_1 ≫ f.hom

def uniform_field_bound (g d n N : ℕ) : Prop :=
  ∀ (K : faltings_data) [NumberField K] (A : Fin (N + 1) → AbelianVariety_2 K),
  Module.finrank ℚ K ≤ d → (discr K).natAbs ≤ n → (∀ i, faltings_bound (A i) = g) →
  (∀ i (w : faltings_base_field K) (E : PadicPlaceEmbedding w), n < E.p → padic_embedding_condition (A i) w) → ∃ a b, a ≠ b ∧
    Isomorphic_1 (A a) (A b)

end NumberFieldEmbeddings_1
