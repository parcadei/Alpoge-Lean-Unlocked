module
public import P.InvariantSiegelFamily_M34407

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial

def polynomial_dimension_bound_1 (g : ℕ) : ℕ := (4 * (g + 1)) ^ (4 * g + 4)

def logarithmic_weight_1 (g : ℕ) : ℕ := (4 * (g + 1)) ^ (8 * g + 8)

def polynomial_conversion_property_1 : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (x : E.K), Alg_102 g E.y x →
  ∃ (a : MvPolynomial E.τ ℤ) (W : Polynomial (MvPolynomial E.τ ℤ)), Bounded_1 g a ∧ aeval E.y a ≠ 0 ∧ W.Monic ∧
    W.natDegree ≤ g ∧ (∀ k, Bounded_1 (g * g) (W.coeff k)) ∧ W.eval₂ (aeval E.y).toRingHom (aeval E.y a * x) = 0

def monic_power_remainder_coeff_bound : Prop := ∀ (σ : Type) (g k : ℕ) (W : Polynomial (MvPolynomial σ ℤ)), W.Monic →
  (∀ i, Bounded_1 g (W.coeff i)) → ∀ j, Bounded_1 ((g + 1) * k) ((Polynomial.X ^ k %ₘ W).coeff j)

def chart_polynomial_condition_3 : Prop := ∀ (α β σ : Type) [Fintype α] [Fintype β] [Fintype σ] (s : ℕ)
  (c : α → β → MvPolynomial σ ℤ), (∀ a b, Bounded_1 s (c a b)) →
  2 * Fintype.card β * (s + 1) ^ Fintype.card σ < Fintype.card α →
    ∃ ξ : α → ℤ, ξ ≠ 0 ∧ (∀ a, (ξ a).natAbs ≤ Fintype.card α * 2 ^ s) ∧ ∀ b, ∑ a, ξ a • c a b = 0

def exceptional_of_bounded_monic_relations : Prop := monic_power_remainder_coeff_bound → chart_polynomial_condition_3 →
  ∀ (σ κ K : Type) [Fintype σ] [Fintype κ] [Field K] (g : ℕ) (y : σ → K) (z : κ → K)
    (a : κ → MvPolynomial σ ℤ) (W : κ → Polynomial (MvPolynomial σ ℤ)),
    Fintype.card σ < Fintype.card κ → Fintype.card κ ≤ g → (∀ l, Bounded_1 g (a l) ∧ aeval y (a l) ≠ 0) →
    (∀ l, (W l).Monic ∧ (W l).natDegree ≤ g ∧ ∀ i, Bounded_1 (g * g) ((W l).coeff i)) →
    (∀ l, (W l).eval₂ (aeval y).toRingHom (aeval y (a l) * z l) = 0) → Exceptional_1 (logarithmic_weight_1 g) z

def polynomial_reduction_condition_15 : Prop := ∀ G G', Lift G G' → ∀ g, logarithmic_weight_1 g ≤ G' g

def polynomial_presentation_condition_8 : Prop := polynomial_conversion_property_1 → monic_power_remainder_coeff_bound → chart_polynomial_condition_3 → exceptional_of_bounded_monic_relations → polynomial_reduction_condition_15 → intermediate_field_integrality_27

end w_arith.V.EffectiveForm_1.Pol_100
