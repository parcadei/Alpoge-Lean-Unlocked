import P.RationalPlaceNorm_M29851
import P.DerivationJacobianDet_M40541
import P.FieldValuedPoint_M24945

section

noncomputable section
namespace ExplicitBounds_1.LocalArithmetic_1.directional_derivative_nonneg_criterion
open NumberField Module AbcStatement_1 Filter MvPolynomial

def UniformBoxBounds : Prop := (∀ (F : Type) [Field F] [NumberField F], ht (0 : F) = 0 ∧ ht (1 : F) = 0 ∧
    ∀ x y : F, 0 ≤ ht x ∧ ht (x + y) ≤ ht x + ht y + 1 ∧ ht (x * y) ≤ ht x + ht y ∧ ht (-x) = ht x ∧
    ht x⁻¹ = ht x) ∧
  ∀ q : ℚ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], ht (q : F) ≤ C

def arithmetic_field_extension_condition : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → ExplicitBounds_1.FieldExtensionData.derivation_coordinate_condition κ D T →
    ∀ E : Derivation ℚ K K, (∀ x ∈ κ, E x = 0) → E = ∑ j, E (T j) • D j

def derivation_commutes_with_field_embedding : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [CharZero K]
    (j : K₀ →+* K)
  (infinite_place_bounds_1 : IntermediateField ℚ K₀) (κ : IntermediateField ℚ K) (s : ℕ) (T₀ : Fin s → K₀)
  (D₀ : Fin s → Derivation ℚ K₀ K₀)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis infinite_place_bounds_1 T₀ → (∀ x ∈ infinite_place_bounds_1, j x ∈ κ) →
    ExplicitBounds_1.FieldExtensionData.derivation_coordinate_condition infinite_place_bounds_1 D₀ T₀ → ExplicitBounds_1.FieldExtensionData.derivation_coordinate_condition κ D (j ∘ T₀) → ∀ a x, j (D₀ a x) = D a (j x)

def intermediate_field_iteration_condition : Prop := ∃ e : FinitePlace ℚ ≃ Nat.Primes, ∀ w : FinitePlace ℚ,
  Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ, w x = rational_place_norm (some (e w)) x

open Classical in
def exists_adelic_height_eq_place_sum : Prop := ∀ (B τ : Type) [Finite B] [Finite τ] (j : B → ℚ) (u : B → τ → ℚ),
  (∀ β k, u β k ≠ 0) → ∀ b : Option Nat.Primes → B, ∃ a b', w_arith.V.adelic_height j u a b' = ∑ᶠ w,
    (Real.log (rational_place_norm w (j (b w))) - w.elim 0 fun q => if ∃ k,
        rational_place_norm w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0)

def field_extension_conditions_of_valuation : Prop := w_arith.V.FieldExtensionData.absolute_value_valuation_condition_1 → arithmetic_field_extension_condition ∧ derivation_commutes_with_field_embedding
def intermediate_field_extension_bound : Prop := intermediate_field_iteration_condition → exists_adelic_height_eq_place_sum

end ExplicitBounds_1.LocalArithmetic_1.directional_derivative_nonneg_criterion
