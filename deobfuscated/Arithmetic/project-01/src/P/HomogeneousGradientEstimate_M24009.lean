import P.DifferentialValuationEstimate_M36587
import P.PrimitiveElementPresentation_M64117
import P.PrimitiveElementPresentation_M89957

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1
open MvPolynomial IntermediateField Set
open SmoothHypersurfaces_1.EffectiveForm_1 (bounded_family_relation NaturalScalarFamilyCondition val_166)
open UniformBounds_1 (uniform_hypersurface_condition)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing)
open estimate_le_of_index_le.ConvexCoordinateChart
section differential_membership_iff
variable {L : Type} {N s r : ℕ}
def homogeneous_gradient_estimate (C : ℕ) (e : ℕ → L) (i : ℕ) (l : Fin C) : L := e (i.pair l)
def complex_coefficient_condition (n m C : ℕ) (e : ℕ → ℂ) (ξ : Fin N → ℂ) (η : ℕ → Fin s ⊕ Fin r → ℂ) (f : ℕ → Option (Fin r) → ℂ) : Prop := let y := pre e n
  ∃ i ≤ n, ¬ IrreducibleChartCriterion m (homogeneous_gradient_estimate C e i) ξ (η i) (f i) ∨ (∃ A ≠ 0, ChainMatrixConditions n y A ∧ eval (fun l => f i (some l) / f i none) A = 0) ∨ (∃ o, Int_100 n y (η i) m (f i o)) ∨ ∃ j ≤ n, j ≠ i ∧
    (∃ a : Fin n → ℂ, (∀ l, NaturalScalarFamilyCondition n y (a l)) ∧ ∀ o, bounded_family_relation n (Sum.elim a (η i)) (η j o) ∧ bounded_family_relation n (Sum.elim a (η j)) (η i o)) ∧ (η i = η j ∨ ∃ P, ChainMatrixConditions n y P ∧ eval (η i) P = 0 ∧ eval (η j) P ≠ 0)
end differential_membership_iff
def field_tower_property (P : ℕ → ℕ → ∀ (k L W : Type) [Field k] [Field L] [Field W] [Algebra k L] [Algebra k W] {N : ℕ}, (Fin N → L) → Prop) : Prop := val_166 fun σ C => σ ≤ C ∧ uniform_hypersurface_condition fun k _ =>
  ∀ (L W : Type) [Field L] [Field W] [Algebra k L] [Algebra k W], ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (ξ : Fin N → L), UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) →
    adjoin k (range ξ) = ⊤ → IterateUpperBound σ k W → Nonempty (W →ₐ[k] L) → P σ C k L W ξ
def bounded_generators_with_rational_coordinates : Prop := field_tower_property fun _ C k L W _ _ _ _ _ {N} ξ => ∃ w : Fin C → W, adjoin k (range w) = ⊤ ∧ ∀ j : W →ₐ[k] L, ∃ (a : Fin C → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
  (∀ i, (a i).totalDegree ≤ C) ∧ b.totalDegree ≤ C ∧ ∀ i, j (w i) = aeval ξ (a i) / aeval ξ b
def bounded_generators_for_field_embeddings : Prop := field_tower_property fun σ C k L W _ _ _ _ _ _ ξ => (⊤ : IntermediateField k W) ≠ ⊥ → ∃ r ≤ σ, ∃ m ≤ σ, ∃ (η : Fin C ⊕ Fin r → W) (f : _), ∀ j : W →ₐ[k] L, ∃ κ : Fin C → k, bounded_transcendence_basis_and_generators m κ ξ j η f
def holds_in_bounded_towers (P : ℕ → (ℕ → Prop) → Prop) : Prop := ∀ m C N s r e (ξ : Fin N → ℂ) (η : ℕ → Fin s ⊕ Fin r → ℂ) f, P (m + C + N + s + r) fun n => complex_coefficient_condition n m C e ξ η f
def exists_index_in_bounded_towers : Prop := holds_in_bounded_towers fun _ O => ∃ n, O n
def bounded_tower_witness_condition : Prop := val_166 fun σ c => holds_in_bounded_towers fun s O => s ≤ σ → ∃ n ≤ c, O n
def uniform_witness_bound_of_existence : Prop := exists_index_in_bounded_towers → bounded_tower_witness_condition
def uniform_field_condition (h : ∀ (L : Type) [Field L], Prop) : Prop := val_166 fun σ c => uniform_hypersurface_condition fun k _ => ∀ (L : Type) [Field L] [Algebra k L] m C N s r (ξ : Fin N → L) (W : Fin (c + 1) → IntermediateField k L)
  (κ : Fin (c + 1) → Fin C → k) (η : ∀ i, Fin s ⊕ Fin r → W i) (f : ∀ i, Option (Fin r) → W i), h L → m + C + N + s + r ≤ σ → (∀ i, bounded_transcendence_basis_and_generators m (κ i) ξ (W i).val (η i) (f i)) →
    ∃ i j, i ≠ j ∧ W i = W j ∧ ((∀ o, (η i o : L) = η j o) ∨ eval_eq_zero_of_mapped_theta_vanishing k (η i) ≠ eval_eq_zero_of_mapped_theta_vanishing k (η j))
def collision_criterion_over_complex_embeddable : Prop := bounded_tower_witness_condition → uniform_field_condition fun L _ => Nonempty (L →+* ℂ)
def collision_criterion_descent : Prop := (uniform_field_condition fun L _ => Nonempty (L →+* ℂ)) → uniform_field_condition fun _ _ => True
def paired_bounds_of_collision_criterion : Prop := bounded_generators_for_field_embeddings → (uniform_field_condition fun _ _ => True) → intermediate_field_count_bound ∧ PrimitiveElementPresentation
theorem primitive_presentation_and_integer_condition (adjoin_bound_of_polynomial_relation : bounded_generators_for_field_embeddings) (c : exists_index_in_bounded_towers) (s : uniform_witness_bound_of_existence) (n : collision_criterion_over_complex_embeddable) (d : collision_criterion_descent) (t : paired_bounds_of_collision_criterion) : intermediate_field_count_bound ∧ PrimitiveElementPresentation := t adjoin_bound_of_polynomial_relation (d (n (s c)))
end UniformPoints_1
