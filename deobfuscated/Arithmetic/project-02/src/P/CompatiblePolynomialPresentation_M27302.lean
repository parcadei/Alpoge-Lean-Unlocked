import P.AffineRatioCover_M17344

open ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1

open NumberField IntermediateField

abbrev intermediate_field_type : Type := List base_field × List (List (base_field × List ℕ))

def CompatiblePolynomialPresentation {K : faltings_data} (x : intermediate_field_type) (A : AbelianVariety_2 K) : Prop :=
  (∀ a ∈ x.1, a ∈ K) ∧ (∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K) ∧
  ∃ c : AffineRatioCover A.X (Fin x.1.length), c.represents_in_ratio_cover (0 : faltings_model_data A).point_morphism x.1.get ∧
    ∀ y : Fin x.1.length → base_field, (∃ P : faltings_model_data A, c.represents_in_ratio_cover P.point_morphism y) ↔
      y ≠ 0 ∧ ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0

def abelian_variety_bound (b n : ℕ) {K : faltings_data} (A : AbelianVariety_2 K) : Prop :=
  faltings_bound A ≤ b ∧ ∀ (w : faltings_base_field K) (E : PadicPlaceEmbedding w), n < E.p → padic_embedding_condition A w

end NumberFieldEmbeddings_1
