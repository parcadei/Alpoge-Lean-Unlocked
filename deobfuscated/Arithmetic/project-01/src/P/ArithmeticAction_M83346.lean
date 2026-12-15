import Mathlib
set_option autoImplicit false

noncomputable section
namespace FieldPredicateClosure
open MvPolynomial Filter

abbrev PadicComplexValuation (K : Type) [Field K] := MvPolynomial (Fin 2) K
abbrev InvariantTensorStabilizer (K : Type) [Field K] := PadicComplexValuation K ≃ₐ[K] PadicComplexValuation K
section
variable {K : Type} [Field K]
def arithmeticAction_1 (f : InvariantTensorStabilizer K) (x : Fin 2 → K) : Fin 2 → K := fun i => eval x (f (X i))
def finrank_adjoin_le_card_of_galois_labels (f : InvariantTensorStabilizer K) : ℕ := max (f (X 0)).totalDegree (f (X 1)).totalDegree
def tensor_stabilizer_condition (f : InvariantTensorStabilizer K) : Prop := ¬ ∃ c, ∀ n : ℕ, finrank_adjoin_le_card_of_galois_labels (f ^ n) ≤ c
def EquivariantAnalyticProjection (f : InvariantTensorStabilizer K) : Set (Fin 2 → K) := Function.periodicPts (arithmeticAction_1 f)
def IsSymplecticLatticeComparison (P : PadicComplexValuation K) : Set (Fin 2 → K) := {x | eval x P = 0}
def tensor_stabilizer_curve_condition (f : InvariantTensorStabilizer K) (C : Set (Fin 2 → K)) : Prop :=
  ∃ (σ : InvariantTensorStabilizer K) (l : ℕ), 0 < l ∧ σ * σ = 1 ∧ σ * f ^ l * σ = (f ^ l)⁻¹ ∧ Function.fixedPoints (arithmeticAction_1 σ) = C
def com_120 (f g : InvariantTensorStabilizer K) : Prop := ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ f ^ m = g ^ n
def subgroup_growth_condition (f g : InvariantTensorStabilizer K) (S : Set (Fin 2 → K)) : Prop :=
  ∃ T : Finset (PadicComplexValuation K), (∀ P ∈ T, Irreducible P ∧ tensor_stabilizer_curve_condition f (IsSymplecticLatticeComparison P) ∧ tensor_stabilizer_curve_condition g (IsSymplecticLatticeComparison P)) ∧ (S \ ⋃ P ∈ T, IsSymplecticLatticeComparison P).Finite
end

def weierstrass_relation_1 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (f : InvariantTensorStabilizer K), tensor_stabilizer_condition f →
  ∀ P : PadicComplexValuation K, Irreducible P → ((EquivariantAnalyticProjection f ∩ IsSymplecticLatticeComparison P).Infinite ↔ tensor_stabilizer_curve_condition f (IsSymplecticLatticeComparison P))
def number_field_polynomial_bound_15 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (f g : InvariantTensorStabilizer K), tensor_stabilizer_condition f → tensor_stabilizer_condition g →
  (¬ com_120 f g ↔ subgroup_growth_condition f g (EquivariantAnalyticProjection f ∩ EquivariantAnalyticProjection g))

abbrev base_field : Type := AlgebraicClosure ℚ
def height_1 (x : Fin 2 → base_field) : ℝ := ∑ i, NumberField.absLogHeight₁ (x i)
def small (f : InvariantTensorStabilizer base_field) (ε : ℝ) : Set (Fin 2 → base_field) :=
  {x | ∃ᶠ n : ℕ in atTop, height_1 (arithmeticAction_1 (f ^ n) x) + height_1 (arithmeticAction_1 (f ^ n)⁻¹ x) ≤ ε * finrank_adjoin_le_card_of_galois_labels (f ^ n)}
def uniform_bombieri_lang : Prop := ∀ f : InvariantTensorStabilizer base_field, tensor_stabilizer_condition f → ∀ P : PadicComplexValuation base_field, Irreducible P → ¬ tensor_stabilizer_curve_condition f (IsSymplecticLatticeComparison P) →
  ∃ ε > 0, (small f ε ∩ IsSymplecticLatticeComparison P).Finite
def arithmetic_polynomial_condition_51 : Prop := ∀ f g : InvariantTensorStabilizer base_field, tensor_stabilizer_condition f → tensor_stabilizer_condition g → ¬ com_120 f g → ∃ ε > 0, subgroup_growth_condition f g (small f ε ∩ small g ε)

end FieldPredicateClosure
