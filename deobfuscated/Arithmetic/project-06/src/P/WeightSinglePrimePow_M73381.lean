import P.MvPolynomialCoordinateCondition_M29530

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1

namespace mv_polynomial_coordinate_condition

abbrev constant_arity_term (r m : ℕ) (y : SevenIndexConstraint r) : RelationTerm (block_index r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem block_polynomial_eq_pow (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : SevenIndexConstraint r) :
    idempotent_block_polynomial p K r m y = X (constant_arity_term r m y) ^ p ^ m := by
  simp [idempotent_block_polynomial, disjoint_average_norm_dist_bounds, exists_universal_support_polynomial, block_index, constant_arity_term]

theorem coordinate_pow_eq_monomial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : SevenIndexConstraint r) (N : ℕ) :
    idempotent_block_polynomial p K r m y ^ N = monomial (Finsupp.single (constant_arity_term r m y) (p ^ m * N)) 1 := by
  rw [block_polynomial_eq_pow, ← pow_mul, X_pow_eq_monomial]

theorem weight_single_prime_pow (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : SevenIndexConstraint r) (N : ℕ) (ω : SevenIndexConstraint r → ℝ) :
    finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single (constant_arity_term r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul]
  simp only [exists_monic_division_degree_bound, block_index]
  push_cast
  field_simp
  ring

end mv_polynomial_coordinate_condition

open mv_polynomial_coordinate_condition in
theorem polynomial_coordinate_condition_holds : mv_polynomial_coordinate_condition := by
  intro p _ K _ r m y N Q R ω γ hQ hmem
  rw [weight_filtration_1, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (constant_arity_term r m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, coordinate_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single (constant_arity_term r m y) (p ^ m * N) + a) ≤ γ := hmem (Finset.mem_coe.mpr hs)
  rw [support_partial_degree_add, weight_single_prime_pow] at exists_weighted_homogeneous_monic_relation
  show finrank_adjoin_le_card_of_galois_labels p ω a ≤ γ - N * ω y
  linarith

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
