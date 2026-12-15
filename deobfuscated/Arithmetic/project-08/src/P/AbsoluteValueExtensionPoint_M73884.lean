module
public import P.FieldValuedPoint_M53298
public import P.InjectiveCommutingContraction_M77983

@[expose] public section

noncomputable section
namespace w_arith.V.bombieri_lang_height_hypothesis
open Polynomial FieldExtensionData

section Defs
variable {M : Type} [Field M] [CharZero M] (O : ValuationSubring M)

def log_derivative_valuation_condition (strict : Prop) (D : Derivation ℚ M M) (g : M) : Prop :=
  O.valuation (D g / g) ≤ 1 ∧ (strict → O.valuation g = 1 → O.valuation (D g / g) < 1)

def edge_embedding_compatible (K₀ K₁ : IntermediateField ℚ M) : Prop := ∀ Ξ : Finset M, (∀ g ∈ Ξ, g ∈ K₁) →
  ∃ h_loc_11587 : Finset M, (∀ g ∈ h_loc_11587, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ h_loc_11587, log_derivative_valuation_condition O strict D g) →
    ∃ D' : Derivation ℚ M M, (∀ x ∈ K₀, D' x = D x) ∧ ∀ g ∈ Ξ, log_derivative_valuation_condition O strict D' g
end Defs

def is_search_approximation : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop)
  (D : Derivation ℚ M M) (f : M[X]) (x : M), f.eval x = 0 → x * f.derivative.eval x ≠ 0 →
  (∀ j, O.valuation (f.coeff j * x ^ j) ≤ O.valuation (x * f.derivative.eval x)) →
  (∀ i j, log_derivative_valuation_condition O strict D (f.coeff i / f.coeff j)) → log_derivative_valuation_condition O strict D x

def absolute_value_valuation_condition_14 : Prop := ∀ (M : Type) [Field M] (O : ValuationSubring M) (x : M) (R : Multiset M),
  (∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)) → ∀ j,
    O.valuation (((X - C x) * (R.map fun y => X - C y).prod).coeff j * x ^ j) ≤
      O.valuation (x * (R.map fun y => x - y).prod)

def absolute_valuation_condition_15 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ (x y₀ : M) (R : Multiset M), y₀ ∈ R → y₀ ≠ x →
  (∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y)) →
  ∃ a, (derivative ((X - C x) * (R.map fun y => X - C y).prod)).eval a = 0 ∧ O.valuation (x - a) = O.valuation (x - y₀)

def absolute_value_bound_condition_2 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ (K₀ : IntermediateField ℚ M) (x : M), IsAlgebraic K₀ x →
  ∃ h_loc_11587 : Finset M, (∀ g ∈ h_loc_11587, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ h_loc_11587, log_derivative_valuation_condition O strict D g) →
    log_derivative_valuation_condition O strict D x

def edge_embedding_compatible_adjoin_singleton : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (K₀ : IntermediateField ℚ M),
  IsAlgClosed K₀ → ∀ x : M, edge_embedding_compatible O K₀ (K₀ ⊔ IntermediateField.adjoin ℚ {x})

def edge_embedding_compatible_top : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ K₀ : IntermediateField ℚ M, edge_embedding_compatible O K₀ ⊤

structure AbsoluteValueExtensionPoint (K : Type) [Field K] : Type 1 where
  F : Type
  [field : Field F]
  z : FieldValuedPoint K F
  w : AbsoluteValue F ℝ
  μ : ℝ
  one_le : 1 ≤ μ
  add_le : ∀ a b, w (a + b) ≤ μ * max (w a) (w b)

attribute [instance] AbsoluteValueExtensionPoint.field

def AbsoluteValueExtensionPoint.size {K : Type} [Field K] (σ : AbsoluteValueExtensionPoint K) (g : K) : ℝ := σ.w (σ.z.val g)

def AbsoluteValueExtensionPoint.AuxiliarySizeBounds {K : Type} [Field K] (σ : AbsoluteValueExtensionPoint K) (G S : Finset K) : Prop :=
  (∀ g ∈ G, g ∈ σ.z.A) ∧ ∀ c ∈ S, σ.size c ≤ σ.μ

def valuation_absolute_value_condition_1 : Prop := ∀ (K : Type) [Field K] (ι : Type) (U : Ultrafilter ι) (σ : ι → AbsoluteValueExtensionPoint K),
  (∀ g, ∀ᶠ i in U, g ∈ (σ i).z.A) → ∃ O : ValuationSubring (AlgebraicClosure K), ∀ g : K,
    (algebraMap K _ g ∈ O ↔ ∃ n : ℕ, ∀ᶠ i in U, (σ i).size g ≤ (σ i).μ ^ n) ∧
    (O.valuation (algebraMap K _ g) < 1 ↔ ∀ n : ℕ, ∀ᶠ i in U, (σ i).μ ^ n * (σ i).size g < 1)

def derivation_coordinates_over_intermediate_field {K ι : Type} [Field K] [CharZero K] [DecidableEq ι] (κ : IntermediateField ℚ K)
    (D : ι → Derivation ℚ K K) (ξ : ι → K) : Prop :=
  (∀ i, derivation_relation κ (D i)) ∧ ∀ i j, D i (ξ j) / ξ j = if i = j then 1 else 0

def adjoin_coordinates {K ι : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) (T : ι → K) : IntermediateField ℚ K :=
  κ ⊔ IntermediateField.adjoin ℚ (Set.range T)

def valuation_comparison_hypothesis : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (t : ℕ)
  (D : Fin t → Derivation ℚ M M) (Ξ : Finset M) (τ₀ : Fin t → M), (∀ a, τ₀ a ∈ Ξ) → der_108 D τ₀ ≠ 0 →
  ∃ (τ : Fin t → M) (D' : Fin t → Derivation ℚ M M), (∀ a, τ a ∈ Ξ) ∧ der_108 D τ ≠ 0 ∧
    (∀ a g, D' a g / g = der_108 D (Function.update τ a g) / der_108 D τ) ∧
    ∀ a, ∀ g ∈ Ξ, log_derivative_valuation_condition O (O.valuation (τ a) ≠ 1) (D' a) g

def absolute_value_compatibility_8 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s t : ℕ) (ξ : Fin s → K)
  (E : Fin s → Derivation ℚ K K) (T : Fin t → K), IsTranscendenceBasis κ ξ → derivation_coordinates_over_intermediate_field κ E ξ → AlgebraicIndependent κ T →
  ∃ (𝒯 : Finset (Fin t → K)) (S G : Finset K) (n : ℕ), (∀ τ ∈ 𝒯, ∀ a, τ a ∈ adjoin_coordinates κ T) ∧
    (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ K)) ∧ ∀ σ : AbsoluteValueExtensionPoint K, σ.AuxiliarySizeBounds G S → ∃ τ ∈ 𝒯, ∃ B : Fin t → Fin s,
      1 ≤ σ.μ ^ n * σ.size (der_108 (E ∘ B) τ) ∧
      (σ.μ = 1 → (∀ j, σ.size (ξ j) = 1) → 1 < σ.size (der_108 (E ∘ B) τ) ∨ ∀ a, σ.size (τ a) = 1)

def weighted_valuation_extension_condition : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → derivation_coordinate_condition κ D T → ∀ U : Finset K,
  ∃ (𝒯 : Finset (Fin s → K)) (G : Finset K) (n : ℕ), (∀ τ ∈ 𝒯, der_108 D τ ≠ 0 ∧ ∀ a, τ a ∈ adjoin_coordinates κ T) ∧
    ∃ S : Finset K, (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ K)) ∧ ∀ σ : AbsoluteValueExtensionPoint K, σ.AuxiliarySizeBounds G S → ∃ τ ∈ 𝒯, ∀ u ∈ U, ∀ a,
      σ.size (der_108 D (Function.update τ a u) / der_108 D τ) ≤ σ.μ ^ n ∧ (σ.μ = 1 → σ.size u = 1 → σ.size (τ a) ≠ 1 →
        σ.size (der_108 D (Function.update τ a u) / der_108 D τ) < 1)

def derivation_extends_to_algebraic_closure : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K),
  ∃ D' : Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K), ∀ g : K, D' (algebraMap K _ g) = algebraMap K _ (D g)

def absolute_value_bound_of_search_approximation : Prop := is_search_approximation → absolute_value_valuation_condition_14 → absolute_valuation_condition_15 → absolute_value_bound_condition_2
def singleton_edge_compatibility_of_valuation : Prop := valuation_compatibility_with_absolute_values → edge_embedding_compatible_adjoin_singleton
def top_edge_compatibility_of_singleton_and_bound : Prop := absolute_value_bound_condition_2 → edge_embedding_compatible_adjoin_singleton → edge_embedding_compatible_top
def absolute_value_compatibility_of_restriction : Prop :=
  valuation_compatibility_with_absolute_values → absolute_value_valuation_condition_1 → derivation_extends_to_algebraic_closure → valuation_absolute_value_condition_1 → valuation_comparison_hypothesis → edge_embedding_compatible_top → absolute_value_compatibility_8
def valuation_extension_of_comparison_and_bound : Prop := derivation_extends_to_algebraic_closure → valuation_absolute_value_condition_1 → valuation_comparison_hypothesis → absolute_value_bound_condition_2 → weighted_valuation_extension_condition

theorem absolute_value_valuation_comparison_3 (dual : valuation_compatibility_with_absolute_values) (ext : absolute_value_valuation_condition_1) (simple : is_search_approximation)
    (exists_uniform_weight_relation : absolute_value_valuation_condition_14) (mab_100 : absolute_valuation_condition_15) (limit : valuation_absolute_value_condition_1) (lift : derivation_extends_to_algebraic_closure) (exists_integral_tuple_of_valuation_bounds : valuation_comparison_hypothesis)
    (is_algebraic_of_is_integral_adjoin : absolute_value_bound_of_search_approximation) (step : singleton_edge_compatibility_of_valuation) (top : top_edge_compatibility_of_singleton_and_bound) (exists_relation_nonzero_mod_residue : absolute_value_compatibility_of_restriction)
    (bound : valuation_extension_of_comparison_and_bound) : absolute_value_compatibility_8 ∧ weighted_valuation_extension_condition :=
  ⟨exists_relation_nonzero_mod_residue dual ext lift limit exists_integral_tuple_of_valuation_bounds (top (is_algebraic_of_is_integral_adjoin simple exists_uniform_weight_relation mab_100) (step dual)),
    bound lift limit exists_integral_tuple_of_valuation_bounds (is_algebraic_of_is_integral_adjoin simple exists_uniform_weight_relation mab_100)⟩

end w_arith.V.bombieri_lang_height_hypothesis
