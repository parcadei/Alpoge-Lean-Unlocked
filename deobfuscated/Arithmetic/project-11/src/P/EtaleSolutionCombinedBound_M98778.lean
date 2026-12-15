import P.FieldTowerDerivationPropertyOfUniformi_M59609
import P.ComputableConstNat_M19983

section

namespace w_arith
open translated_modular_norm

def directional_order (s : ℕ) (matrix_coordinate_polynomial_of_nondegenerate kf : ℕ → ℕ) (d t : ℕ) : ℕ := pow_mul_unit_identity d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) (matrix_coordinate_polynomial_of_nondegenerate (height_one_prime_weight s d t)) (kf (height_one_prime_weight s d t))

def polynomial_bound_condition (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → DifferentialHypotheses ι κ φ n s k (B k) (B k)
def finite_family_growth_condition_1 (s : ℕ) (matrix_coordinate_polynomial_of_nondegenerate kf : ℕ → ℕ) : Prop := ∀ l, polynomial_list_bound s l (matrix_coordinate_polynomial_of_nondegenerate l) (kf l)

theorem DifferentialHypotheses.mono {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : DifferentialHypotheses ι κ φ n s k J₀ Q) (blo_104 : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : DifferentialHypotheses ι κ φ n s k J₁ Q₁ := by
  intro J z ρ u g τ γ M h1 h2 h3 h4 h5 abv_100
  have negligible_height_of_weight_bound : ∀ {f : MvPolynomial ι ℤ}, has_negligible_height k Q₁ J f → has_negligible_height k Q J f := fun hf =>
    ⟨hf.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (arithmetic_product_nonneg _)).trans (hf.2 a)⟩
  exact h J z ρ u g τ γ M ((Nat.cast_le.2 blo_104).trans h1) h2 (fun i => ⟨negligible_height_of_weight_bound (h3 i).1, (h3 i).2⟩)
    (fun j hj => ⟨fun f => ⟨negligible_height_of_weight_bound ((h4 j hj).1 f).1, ((h4 j hj).1 f).2⟩, (h4 j hj).2⟩) h5 abv_100

end w_arith
