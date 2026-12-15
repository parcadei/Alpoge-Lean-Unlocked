import Mathlib

noncomputable section

open MvPolynomial Matrix

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.number_ring_ideal_factorization_condition.PolynomialDegree_7

abbrev bounded_finsupp_multiindices_1 (n : ℕ) : Finset (Fin 3 →₀ ℕ) := Finset.univ.finsuppAntidiag n

def bounded_multiindices_2 (δ : ℕ) : Finset (Fin 3 →₀ ℕ) := if 3 ≤ δ then bounded_finsupp_multiindices_1 (δ - 3) else ∅

abbrev degree_index_type (δ : ℕ) : Type := (Fin 3 × bounded_multiindices_2 δ) ⊕ bounded_finsupp_multiindices_1 (δ - 2)

abbrev degree_matrix_index (δ : ℕ) : Type := bounded_finsupp_multiindices_1 (2 * δ - 4)

def selected_monomial_coordinate (α μ : Fin 3 →₀ ℕ) : Fin 3 := if α 0 < μ 0 then 0 else if α 1 < μ 1 then 1 else 2

variable {R : Type*} [CommRing R]

def coordinate_polynomial_transform_1 (n : ℕ) (α : Fin 3 →₀ ℕ) (F : MvPolynomial (Fin 3) R) (j : Fin 3) :
    MvPolynomial (Fin 3) R :=
  ∑ μ ∈ bounded_finsupp_multiindices_1 n,
    if selected_monomial_coordinate α μ = j then monomial (μ - Finsupp.single j (α j + 1)) (F.coeff μ) else 0

def ternary_polynomial_matrix (n : ℕ) (α : Fin 3 →₀ ℕ) (F : Fin 3 → MvPolynomial (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R) :=
  Matrix.of fun i j => coordinate_polynomial_transform_1 n α (F i) j

def jacobian_minor_family (δ : ℕ) (G : MvPolynomial (Fin 3) R) : degree_index_type δ → MvPolynomial (Fin 3) R
  | .inl (i, β) => monomial β.1 1 * pderiv i G
  | .inr α => (ternary_polynomial_matrix (δ - 1) α.1 fun i => pderiv i G).det

def ternary_coefficient_matrix_1 (δ : ℕ) (G : MvPolynomial (Fin 3) R) : Matrix (degree_index_type δ) (degree_matrix_index δ) R :=
  Matrix.of fun r γ => (jacobian_minor_family δ G r).coeff γ.1

theorem card_bounded_multiindices_eq_choose_two (n : ℕ) : (bounded_finsupp_multiindices_1 n).card = (n + 2).choose 2 := by
  rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin,
    show 3 + n - 1 = n + 2 by omega, Nat.choose_symm_add]

theorem card_bounded_multiindices_eq_sum_multichoose (δ : ℕ) :
    (bounded_multiindices_2 δ).card = if 3 ≤ δ then (δ - 1).choose 2 else 0 := by
  unfold bounded_multiindices_2
  split_ifs with h
  · rw [card_bounded_multiindices_eq_choose_two, show δ - 3 + 2 = δ - 1 by omega]
  · rfl

theorem card_index_eq_card_monomials (δ : ℕ) : Fintype.card (degree_index_type δ) = Fintype.card (degree_matrix_index δ) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_coe, card_bounded_multiindices_eq_sum_multichoose, card_bounded_multiindices_eq_choose_two, card_bounded_multiindices_eq_choose_two]
  rcases Nat.lt_or_ge δ 3 with h | h
  · simp only [show ¬ 3 ≤ δ by omega, ↓reduceIte, show δ - 2 = 0 by omega,
      show 2 * δ - 4 = 0 by omega, mul_zero, zero_add]
  · obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
    simp only [h, ↓reduceIte]
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 + 2 = k + 3 by omega,
      show 2 * (k + 3) - 4 + 2 = 2 * k + 4 by omega]
    have key : ∀ a : ℕ, ((a.choose 2 : ℕ) : ℚ) = a * (a - 1) / 2 := fun a => Nat.cast_choose_two ℚ a
    have : ((3 * (k + 2).choose 2 + (k + 3).choose 2 : ℕ) : ℚ) = ((2 * k + 4).choose 2 : ℕ) := by
      push_cast; rw [key, key, key]; push_cast; ring
    exact_mod_cast this

def polynomial_index_equiv (δ : ℕ) : degree_matrix_index δ ≃ degree_index_type δ := (Fintype.equivOfCardEq (card_index_eq_card_monomials δ)).symm

def ternary_polynomial_matrix_1 (δ : ℕ) (G : MvPolynomial (Fin 3) R) : Matrix (degree_matrix_index δ) (degree_matrix_index δ) R :=
  (ternary_coefficient_matrix_1 δ G).submatrix (polynomial_index_equiv δ) id

def universal_ternary_form (δ : ℕ) : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ) :=
  ∑ μ ∈ bounded_finsupp_multiindices_1 δ, monomial μ (X μ)

def ternary_coefficient_polynomial (δ : ℕ) : MvPolynomial (Fin 3 →₀ ℕ) ℤ :=
  (ternary_polynomial_matrix_1 δ (universal_ternary_form δ)).det

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.number_ring_ideal_factorization_condition.PolynomialDegree_7
