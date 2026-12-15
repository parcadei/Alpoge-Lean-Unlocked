import P.ExplicitInequalities_M68327
import P.MultidegreeRename_M55100
import P.ProjectivePointConditionMono_M65644
import P.LogHeightEqSumOfUnitsOutside_M19130

noncomputable section
namespace w_arith.witt_homogeneous_certificate.derivation_place_condition
open NumberFieldPolynomials_2 NumberField Height MvPolynomial Module V V.ValuationIntegralityCriterion

def number_field_absolute_value_condition_99 : Prop :=
  ∀ (S T : System) (h_loc_2624 : S.σ ≃ T.σ) (h_loc_12029 : S.ν ≃ T.ν) (eB : Set.range S.β ≃ T.B),
    (∀ l, T.β (Equiv.sumCongr h_loc_2624 h_loc_12029 l) = eB ⟨S.β l, Set.mem_range_self l⟩) →
    (∀ i, T.ρ (h_loc_12029 i) = rename (Equiv.sumCongr h_loc_2624 h_loc_12029) (S.ρ i)) → ∀ (Λ : Set (S.σ ⊕ S.ν)) (𝒟 : Set ℕ) (a b : ℕ) (ε : ℝ),
      0 ≤ ε → good_specialization_condition T (Equiv.sumCongr h_loc_2624 h_loc_12029 '' Λ) 𝒟 a b ε (fun _ _ _ => True) →
        good_specialization_condition S Λ 𝒟 a b ε fun _ _ _ => True

def number_field_absolute_value_condition_98 : Prop := number_field_absolute_value_condition_99 → witt_polynomial_condition_3

def absolute_value_height_condition_10 : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) (c : S.B → F), (∀ b, c b ≠ 0) →
    system_height_weight S Λ (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) =
        system_height_weight S Λ x v ∧
      affine_ratio_height S.β Λ (fun l => c (S.β l) * x l) = affine_ratio_height S.β Λ x

def absolute_value_extension_condition_5 : Prop := absolute_value_height_condition_10 → algebraic_coefficient_condition_2

open Classical in
def weighted_norm_mul_le (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] (abv : AbsoluteValue F ℝ) (x : S.σ ⊕ S.ν → F)
    (b : S.B → S.σ ⊕ S.ν) (l : S.σ ⊕ S.ν) : ℝ :=
  if l ∈ Λ then abv (x l) else abv (x (b (S.β l)))

def minor_exchange_inequality : Prop :=
  ∀ (S : System) (F : Type) [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.CubicSplittingHeightData x v →
    ∀ (abv : AbsoluteValue F ℝ) (κ : ℝ), (∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) →
      abv (∑ i, f i) ≤ κ * m) → ∀ (I : S.σ → S.σ ⊕ S.ν), (∀ t, S.β (I t) = S.β (.inl t)) →
    ∀ (s : S.σ) (b : S.σ ⊕ S.ν), S.β b = S.β (.inl s) → ∃ t, S.β (.inl t) = S.β (.inl s) ∧
      abv (x b) * abv (PolynomialAbsoluteValues.row_100 S v I) ≤
        κ * abv (x (I t)) * abv (PolynomialAbsoluteValues.row_100 S v (Function.update I t b))

def absolute_value_bound_9 : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (F : Type) [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.CubicSplittingHeightData x v → (∀ l ∈ Λ, x l ≠ 0) → ∀ (lead : S.B → S.σ) (abv : AbsoluteValue F ℝ) (κ : ℝ), 1 ≤ κ →
    (∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) → abv (∑ i, f i) ≤ κ * m) →
    ∀ b : S.B → S.σ ⊕ S.ν, (∀ s, S.β (b (S.β (.inl s))) = S.β (.inl s)) →
    (∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (b (S.β (.inl s))))) → (∀ s, x (b (S.β (.inl s))) ≠ 0) →
      ∃ I : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (I t) = S.β (.inl t)) ∧
        (∀ s, lead (S.β (.inl s)) = s → I s = b (S.β (.inl s))) ∧
        ∀ J : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (J t) = S.β (.inl t)) →
          abv (PolynomialAbsoluteValues.row_100 S v J) * ∏ t, weighted_norm_mul_le S Λ abv x b (I t) ≤
            κ ^ Fintype.card S.σ * abv (PolynomialAbsoluteValues.row_100 S v I) * ∏ t, weighted_norm_mul_le S Λ abv x b (J t)

def number_field_absolute_value_condition_1 : Prop := minor_exchange_inequality → absolute_value_bound_9

open Classical in
def translated_family_height_lower_bound : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.valid_leading_assignment lead → ∀ (F : Type) [Field F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.CubicSplittingHeightData x v → S.leading_coordinate_condition_1 lead x → (∀ l ∈ Λ, x l ≠ 0) →
    ∀ (abv : AbsoluteValue F ℝ) (κ : ℝ), 1 ≤ κ →
    (∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) → abv (∑ i, f i) ≤ κ * m) →
      ∃ (block_diagonal_adjoint : S.B → S.σ ⊕ S.ν) (I : S.σ → S.σ ⊕ S.ν), (∀ t, S.β (I t) = S.β (.inl t)) ∧
        (∀ t, S.β (block_diagonal_adjoint (S.β (.inl t))) = S.β (.inl t)) ∧ (∀ t, abv (x (I t)) ≤ abv (x (block_diagonal_adjoint (S.β (.inl t))))) ∧
        (∀ t, x (block_diagonal_adjoint (S.β (.inl t))) ≠ 0) ∧
        (∀ s, abv (x (block_diagonal_adjoint (S.β (.inl s)))) = ⨆ l : {l // S.β l = S.β (.inl s)}, abv (x l)) ∧
        ∀ c : S.σ → Fin 3, (∀ t : S.IndependentTriple lead, I t.1 ∈ Λ → c t.1 = 0) →
          (∀ t, S.triple_frame_value lead x (block_diagonal_adjoint, I, c) t ≠ 0) → S.evaluate_indexed_coordinates lead x v (block_diagonal_adjoint, I, c) ≠ 0 ∧
            ∀ I' J' : S.σ → S.σ ⊕ S.ν, S.β ∘ I' = S.β ∘ Sum.inl → S.β ∘ J' = S.β ∘ Sum.inl →
              abv (jacobian_minor Λ x v I' J') ≤ κ ^ Fintype.card S.σ * ((∏ s, abv (x (block_diagonal_adjoint (S.β (.inl s))))) *
                (∏ t : S.IndependentTriple lead, if I t.1 ∈ Λ then 1 else abv (S.triple_frame_value lead x (block_diagonal_adjoint, I, c) t)) *
                  abv (S.evaluate_indexed_coordinates lead x v (block_diagonal_adjoint, I, c)))

def local_field_condition_of_absolute_value_bound : Prop := absolute_value_bound_9 → translated_family_height_lower_bound

def absolute_value_comparison_34 : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.valid_leading_assignment lead → ∀ (F : Type) [Field F] [NumberField F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.CubicSplittingHeightData x v → S.leading_coordinate_condition_1 lead x → (∀ l ∈ Λ, x l ≠ 0) →
    ∀ w : InfinitePlace F, ∃ k : S.Frame, (S.evaluate_indexed_coordinates lead x v k ≠ 0 ∧ ∀ t, S.triple_frame_value lead x k t ≠ 0) ∧
      ∀ I J : S.σ → S.σ ⊕ S.ν, S.β ∘ I = S.β ∘ Sum.inl → S.β ∘ J = S.β ∘ Sum.inl →
        w (jacobian_minor Λ x v I J) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
          ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.evaluate_indexed_coordinates lead x v k))

def number_field_absolute_value_bound_35 : Prop := translated_family_height_lower_bound → absolute_value_comparison_34

def absolute_value_uniformity : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.valid_leading_assignment lead → ∀ (F : Type) [Field F] [NumberField F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.CubicSplittingHeightData x v → S.leading_coordinate_condition_1 lead x → (∀ l ∈ Λ, x l ≠ 0) →
    ∀ w : FinitePlace F, ∃ k : S.Frame, (S.evaluate_indexed_coordinates lead x v k ≠ 0 ∧ ∀ t, S.triple_frame_value lead x k t ≠ 0) ∧
      ((∃ t, w (S.triple_frame_value lead x k t) ≠ 1) → ∃ l ∈ Λ, ∃ l', S.β l' = S.β l ∧ w (x l) < w (x l')) ∧
      ∀ I J : S.σ → S.σ ⊕ S.ν, S.β ∘ I = S.β ∘ Sum.inl → S.β ∘ J = S.β ∘ Sum.inl →
        w (jacobian_minor Λ x v I J) ≤ (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.evaluate_indexed_coordinates lead x v k)

def number_field_absolute_value_condition_75 : Prop := translated_family_height_lower_bound → absolute_value_uniformity

def number_field_absolute_value_property_1 : Prop := absolute_value_comparison_34 → absolute_value_uniformity → system_height_le_adelic_and_fiber_bound

end w_arith.witt_homogeneous_certificate.derivation_place_condition
