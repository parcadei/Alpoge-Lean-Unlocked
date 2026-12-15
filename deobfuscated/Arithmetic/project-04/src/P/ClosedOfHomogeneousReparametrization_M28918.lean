import P.EmbeddingParameterCondition_M94429
import P.ClosedOfHomogeneousReparametrization_M36300
import P.MonomialEqProdSuccPow_M71505
import P.TwoSidedPhaseProductIdentity_M71933
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedPolynomial_5.ContainsSpecialLinear_1
open MvPolynomial Module ValuedFieldExtensions_6 AlgebraicCoordinates_1
noncomputable section
variable {L : Type} [Field L] (O : ValuationSubring L) {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

theorem valuation_det_le_prod_row_sup_1 (A : Matrix ι ι L) (n : ι → O.ValueGroup) (h : ∀ i j, O.valuation (A i j) ≤ n j) :
    O.valuation A.det ≤ ∏ j, n j := AlgebraicCoordinates_1.ContainsSpecialLinear_1.valuation_det_le_prod_row_sup_1 O A n h
theorem closed_of_homogeneous_reparametrization (A : Matrix ι ι L) (hA : ∀ i j, A i j ∈ O) (S : Submodule L (ι → L)) (t : O.ValueGroup)
    (h : ∀ c ∈ S, (∀ i, c i ∈ O) → ∀ j, O.valuation (Matrix.vecMul c A j) ≤ t) : O.valuation A.det ≤ t ^ finrank L S :=
  AlgebraicCoordinates_1.ContainsSpecialLinear_1.closed_of_homogeneous_reparametrization O A hA S t h
theorem valuation_matrix_product_bound_1 (A : Matrix ι ι L) (hA : ∀ i j, A i j ∈ O) (C : Matrix ι' ι L) (B : Matrix ι ι' L) (t : O.ValueGroup)
    (n : ι' → O.ValueGroup) (h : ∀ i j, O.valuation ((C * A) i j) ≤ t) (hB : ∀ j i, O.valuation (B j i) ≤ n i) :
    O.valuation (C * B).det * O.valuation A.det ≤ t ^ Fintype.card ι' * ∏ i, n i := AlgebraicCoordinates_1.ContainsSpecialLinear_1.valuation_matrix_product_bound_1 O A hA C B t n h hB
theorem character_pow_eq_det_scalar [CharZero L] (χ : Matrix ι ι L →* L) (M : Matrix ι ι L) (h : M.det ≠ 0) :
    χ M ^ Fintype.card ι = χ (M.det • (1 : Matrix ι ι L)) := AlgebraicCoordinates_1.ContainsSpecialLinear_1.character_pow_eq_det_scalar χ M h
theorem exists_bounded_span_polynomial [CharZero L] (hO : ∀ q : ℚ, (q : L) ∈ O) (y : ι' → ι → L) :
    ∃ c : ι → ℕ, ∀ i, O.valuation (∑ a, c a * y i a) = sup_coordinate_valuation O (y i) := AlgebraicCoordinates_1.ContainsSpecialLinear_1.exists_bounded_span_polynomial O hO y

variable {N : ℕ}
theorem embedding_coefficient_tower {n m : ℕ} (g : Fin n → EmbeddingParameters L N) (hg : LinearIndependent L g) (hm : ∀ a, (g a).IsHomogeneous m)
    (E : Fin n → Subfield L) (z : Fin n → finite_coordinate_space L N) (hc : ∀ i a α, (g a).coeff α ∈ E i) (hz : ∀ i j, j < i → ∀ a, z j a ∈ E i)
    (h : ∀ i, coordinate_pair_over_subfield (E i) (z i)) : (Matrix.of fun a i => eval (z i) (g a)).det ≠ 0 :=
  ValuedLinearCoordinates.embedding_coefficient_tower g hg hm E z hc hz h
theorem twice_card_binary_lie_data (k : ℕ) : Fintype.card (ExtendedLieSubalgebraData N k) = (k + N).choose N :=
  ValuedLinearCoordinates.twice_card_binary_lie_data k
theorem lie_data_card_mono {k k' : ℕ} (h : k ≤ k') : Fintype.card (ExtendedLieSubalgebraData N k) ≤ Fintype.card (ExtendedLieSubalgebraData N k') :=
  ValuedLinearCoordinates.lie_data_card_mono h
theorem lie_data_card_doubling_le (n b : ℕ) : Fintype.card (ExtendedLieSubalgebraData N (8 * n + b)) ≤ 2 ^ N * Fintype.card (ExtendedLieSubalgebraData N (4 * n + b)) :=
  ValuedLinearCoordinates.lie_data_card_doubling_le n b
theorem lie_data_card_scale_comparison (hN : 1 ≤ N) {n b : ℕ} (hb : b + 2 ≤ n) :
    4 * Fintype.card (ExtendedLieSubalgebraData N (2 * n + b)) ≤ 3 * Fintype.card (ExtendedLieSubalgebraData N (4 * n + b)) :=
  ValuedLinearCoordinates.lie_data_card_scale_comparison hN hb
theorem monomial_eq_prod_succ_pow (k : ℕ) : ∃ μ : Basis (ExtendedLieSubalgebraData N k) L (homogeneousSubmodule (Fin (N + 1)) L k),
    ∀ α, (μ α : EmbeddingParameters L N) = X 0 ^ (k - α.1.degree) * ∏ i : Fin N, X i.succ ^ α.1 i :=
  ValuedLinearCoordinates.monomial_eq_prod_succ_pow k
theorem exists_basis_of_power_relations {s b₀ : ℕ} (Φ : Fin (N + 1) → EmbeddingParameters L N) (hΦ : ∀ i, (Φ i).IsHomogeneous s)
    (A : Fin (N + 1) → Fin (N + 1) → EmbeddingParameters L N) (h : ∀ j, X j ^ b₀ = ∑ i, A j i * Φ i) (a k : ℕ)
    (hk : k = a * s + (N + 1) * b₀) :
    ∃ g : Basis (ExtendedLieSubalgebraData N k) L (homogeneousSubmodule (Fin (N + 1)) L k), ∀ α, embedding_parameter_condition Φ a ((N + 1) * b₀) (g α) :=
  ValuedLinearCoordinates.exists_basis_of_power_relations Φ hΦ A h a k hk

end
end ValuedPolynomial_5.ContainsSpecialLinear_1
