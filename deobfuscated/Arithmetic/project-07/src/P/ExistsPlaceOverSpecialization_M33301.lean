module
public import P.TangentMinorCrossIdentity_M43764

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open NumberField Module Polynomial IntermediateField w_arith.V AbcStatement_1 Corollaries_1.Curves_1

def exists_place_over_specialization : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K),
  IntegralProjectiveFamily G t y → ∀ (Γ : Finset K) (h_loc_18173 : Finset k), ∃ (Γ₀ : Finset k) (B : k[X]), h_loc_18173 ⊆ Γ₀ ∧ B.Monic ∧
    (∀ i, B.coeff i ∈ Γ₀) ∧ ∀ (F : Type) [Field F] (z₀ : FieldValuedPoint k F), point_preserves_bounded_nonvanishing z₀ Γ₀ → ∀ t' y' : F,
      (spec z₀ G).evalEval t' y' = 0 → (map_polynomial_at_point z₀ B).eval t' ≠ 0 → ∃ z : FieldValuedPoint K F, point_preserves_bounded_nonvanishing z Γ ∧ Over z z₀ ∧
        z.val t = t' ∧ z.val y = y'

def number_field_extension_condition_18 : Prop := exists_place_over_specialization → SiegelGeneratorStep

def specialization_preserves_basis : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K) (𝓑 : Med_100 k K), IntegralProjectiveFamily G t y → 𝓑.t = t → ∃ (Γ : Finset k) (Γ' : Finset K),
    ∀ (F : Type) [Field F] [CharZero F] (z : FieldValuedPoint k F), point_preserves_bounded_nonvanishing z Γ → ∀ (K' : Type) [Field K'] [Algebra F K']
      (t' y' : K'), IntegralProjectiveFamily (spec z G) t' y' → ∀ w : FieldValuedPoint K K', point_preserves_bounded_nonvanishing w Γ' →
        (∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c)) →
        w.val t = t' → w.val y = y' →
          ∃ (h_arg_6813 : Med_100 F K') (e : 𝓑.sta_100 ≃ h_arg_6813.sta_100), h_arg_6813.t = t' ∧ ∀ a, w.val (𝓑.s a) = h_arg_6813.s (e a)

def number_field_intermediate_condition_1 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K) (𝓑 : Med_100 k K), IsCurveFunctionField k K → IntegralProjectiveFamily G t y → 𝓑.t = t → 𝓑.Smooth_1 → ∀ Γ'' : Finset K,
    ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F] (z : FieldValuedPoint k F), point_preserves_bounded_nonvanishing z Γ → ∀ (K' : Type) [Field K']
      [Algebra F K'] (t' y' : K'), IntegralProjectiveFamily (spec z G) t' y' → ∃ w : FieldValuedPoint K K', point_preserves_bounded_nonvanishing w Γ'' ∧
        (∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c)) ∧
        w.val t = t' ∧ w.val y = y' ∧ ∀ a, plane_parametrization_condition F t' (w.val (𝓑.s a))

def exists_regular_specialization : Prop := SeparatingFormFamily → SiegelGeneratorStep → number_field_intermediate_condition_1

def number_field_tower_condition_3 : Prop := specialization_preserves_basis → exists_regular_specialization → absolute_value_height_condition_4

end w_arith.tower_pairing_criterion
