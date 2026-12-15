module
public import P.DifferentialPointConfiguration_M63776

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.AbsoluteValueFamily
open NumberField w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.bombieri_lang_height_hypothesis w_arith.V.weighted_order_bound w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open Fintype (card)

def twisted_derivative {M : Type} [Field M] [CharZero M] {s : ℕ} (D : Fin s → Derivation ℚ M M) (τ : Fin s → M) (b : Fin s)
    (f : M) : M :=
  der_108 D (Function.update τ b f) / der_108 D τ

def valuation_le_one_and_strict_if_unit_value {M : Type} [Field M] (O : ValuationSubring M) (strict : Prop) (r f : M) : Prop :=
  O.valuation r ≤ 1 ∧ (strict → O.valuation f = 1 → O.valuation r < 1)

variable (G H : ℕ → ℕ)

def tangent_minor_recurrence_bounds : Prop := ∀ (E : FinitelyIndexedField) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g s : ℕ) (γ : Type) [Fintype γ]
  (c : γ → E.K) (D : Fin s → Derivation ℚ E.K E.K) (τ : Fin s → E.K) (b : Fin s), (∀ q : ℚ, (q : E.K) ∈ O) →
  E.Inv_100 g c → der_108 D τ ≠ 0 → ∀ strict : Prop,
  (∀ f ∈ gen c, Alg_102 (G g) E.y f → valuation_le_one_and_strict_if_unit_value O strict (twisted_derivative D τ b f) f) →
    ∀ x, IsAlgebraic (gen c) x → Alg_102 g E.y x → valuation_le_one_and_strict_if_unit_value O strict (twisted_derivative D τ b x) x

def archimedean_condition : Prop := ∀ (E : FinitelyIndexedField) (g s : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K)
  (D : Fin s → Derivation ℚ E.K E.K) (τ : Fin s → E.K) (b : Fin s), E.Inv_100 g c → der_108 D τ ≠ 0 →
  ∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) → ∀ strict : Prop,
  (∀ f ∈ gen c, Alg_102 (G g) E.y f →
    valuation_le_one_and_strict_if_unit_value O strict (algebraMap E.K _ (twisted_derivative D τ b f)) (algebraMap E.K _ f)) →
    ∀ x, IsAlgebraic (gen c) x → Alg_102 g E.y x →
      valuation_le_one_and_strict_if_unit_value O strict (algebraMap E.K _ (twisted_derivative D τ b x)) (algebraMap E.K _ x)

def absolute_height_condition_1 : Prop := ∀ (E : FinitelyIndexedField) (g s : ℕ) (D : Fin s → Derivation ℚ E.K E.K) (u : Fin s → E.K),
  card E.τ ≤ g → s ≤ g → (∀ a i, Alg_102 g E.y (D a (E.y i))) → (∀ a, Alg_102 g E.y (u a)) →
    Alg_102 (G g) E.y (der_108 D u) ∧ Alg_102 (G g) E.y (der_108 D u)⁻¹

def twisted_derivative_valuation_bounds : Prop := ∀ (E : FinitelyIndexedField) (g s : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K) (D : Fin s → Derivation ℚ E.K E.K)
  (τ₀ : Fin s → E.K), E.Inv_100 g c → s ≤ g → (∀ a i, Alg_102 g E.y (D a (E.y i))) →
  (∀ a, τ₀ a ∈ gen c ∧ Alg_102 (H g) E.y (τ₀ a)) → ∀ (F : Type) [Field F] (z : FieldValuedPoint E.K F)
  (w : AbsoluteValue F ℝ), point_complexity_bound (G g) E.y z → z.val (der_108 D τ₀) ≠ 0 →
    ∃ τ : Fin s → E.K, (∀ a, τ a ∈ gen c ∧ Alg_102 (H g) E.y (τ a)) ∧ der_108 D τ ≠ 0 ∧
      z.val (der_108 D τ) ≠ 0 ∧ ∀ b, ∀ f ∈ gen c, Alg_102 (H g) E.y f →
        w (z.val (twisted_derivative D τ b f)) ≤ 1 ∧
          (w (z.val f) = 1 → w (z.val (τ b)) ≠ 1 → w (z.val (twisted_derivative D τ b f)) < 1)

def twisted_derivative_place_bounds : Prop := ∀ (E : FinitelyIndexedField) (g s : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K)
  (D : Fin s → Derivation ℚ E.K E.K) (τ : Fin s → E.K) (b : Fin s), E.Inv_100 g c → s ≤ g →
  (∀ a i, Alg_102 g E.y (D a (E.y i))) → (∀ a, τ a ∈ gen c ∧ Alg_102 (H g) E.y (τ a)) → der_108 D τ ≠ 0 →
  ∀ (F : Type) [Field F] [CharZero F] (z : FieldValuedPoint E.K F) (w : AbsoluteValue F ℝ), point_complexity_bound (G g) E.y z →
  z.val (der_108 D τ) ≠ 0 → (∀ f ∈ gen c, Alg_102 (H g) E.y f → w (z.val (twisted_derivative D τ b f)) ≤ 1 ∧
    (w (z.val f) = 1 → w (z.val (τ b)) ≠ 1 → w (z.val (twisted_derivative D τ b f)) < 1)) →
  ∀ x, IsAlgebraic (gen c) x → Alg_102 g E.y x →
    (∃ N : ℕ, 0 < N ∧ N ≤ G g ∧ w (N : F) * w (z.val (twisted_derivative D τ b x)) ≤ etale_solution_of_coarsening w (G g)) ∧
      (IsNonarchimedean w → w ((G g).factorial : F) = 1 → w (z.val x) = 1 → w (z.val (τ b)) ≠ 1 →
        w (z.val (twisted_derivative D τ b x)) < 1)

def coefficient_bound_6 : Prop := ∀ G, differential_point_height_condition G → tangent_minor_recurrence_bounds G
def archimedean_condition_of_polynomial_family : Prop := derivation_extends_to_algebraic_closure → ∀ G, tangent_minor_recurrence_bounds G → archimedean_condition G
def absolute_height_at_fourth_iterate : Prop := ∀ G, Num_100 G → Pol_100.EquivariantRadialContraction G → absolute_height_condition_1 G^[4]
def archimedean_bound_of_global_valuation : Prop := number_field_absolute_bound_9 → ∀ G, Num_100 G → Pol_100.EquivariantRadialContraction G → adapted_basis_valuation_condition G → absolute_height_condition_1 G^[4] → twisted_derivative_valuation_bounds G^[12] G
def twisted_derivative_bounds_of_height : Prop := ∀ G, Num_100 G → Pol_100.EquivariantRadialContraction G → adapted_basis_valuation_condition G → arithmetic_period_condition G → archimedean_condition G →
  absolute_height_condition_1 G^[4] → twisted_derivative_place_bounds G^[12] G

def is_archimedean_place_1 : Prop := coefficient_bound_6 → archimedean_condition_of_polynomial_family → absolute_height_at_fourth_iterate → archimedean_bound_of_global_valuation → twisted_derivative_bounds_of_height → global_absolute_value_condition_1

end w_arith.Variants_1.residue_model_polynomial_vector_condition.AbsoluteValueFamily
