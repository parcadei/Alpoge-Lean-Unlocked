module
public import P.DyadicScaleBounds_M53251

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private theorem local_pair_weighted_homogeneous {w : Fin 2 → ℕ} {δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous w Φ δ) : IsWeightedHomogeneous w (local_pair_of_polynomial p Φ) δ := by
  intro n hn
  apply hΦ
  intro h0
  apply hn
  simp [local_pair_of_polynomial, coeff_map, h0]

private theorem weighted_homogeneous_pderiv {w : Fin 2 → ℕ} {φ : local_pair_relation p} {δ : ℕ}
    (h : φ.IsWeightedHomogeneous w δ) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (δ - w i) := by
  intro n hn
  rw [coeff_pderiv] at hn
  have h2 := h (left_ne_zero_of_mul hn)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem weighted_homogeneous_C_mul {w : Fin 2 → ℕ} {φ : local_pair_relation p} {δ : ℕ} (c : preserves_product_and_polynomial p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)

private theorem pair_relation_weighted_homogeneous {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {l m : ZMod p}
    (hΦ : IsWeightedHomogeneous (w_arith.Roth_1.wt a b) Φ δ) (hab : a = b ∨ l * m = 0) :
    ∃ w : ℕ, (polynomial_pair_relation p l m Φ).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) w := by
  have h0 := weighted_homogeneous_pderiv (local_pair_weighted_homogeneous (p := p) hΦ) 0
  have h1 := weighted_homogeneous_pderiv (local_pair_weighted_homogeneous (p := p) hΦ) 1
  have e0 : w_arith.Roth_1.wt a b 0 = a := rfl
  have e1 : w_arith.Roth_1.wt a b 1 = b := rfl
  rw [e0] at h0
  rw [e1] at h1
  rcases hab with rfl | hlm
  · exact ⟨_, (weighted_homogeneous_C_mul _ h0).add (weighted_homogeneous_C_mul _ h1)⟩
  · rcases mul_eq_zero.1 hlm with rfl | rfl
    · refine ⟨δ - b, ?_⟩
      have : polynomial_pair_relation p 0 m Φ = C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m) * pderiv 1 (local_pair_of_polynomial p Φ) := by simp [polynomial_pair_relation]
      rw [this]
      exact weighted_homogeneous_C_mul _ h1
    · refine ⟨δ - a, ?_⟩
      have : polynomial_pair_relation p l 0 Φ = C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l) * pderiv 0 (local_pair_of_polynomial p Φ) := by simp [polynomial_pair_relation]
      rw [this]
      exact weighted_homogeneous_C_mul _ h0

private theorem local_pair_derivative_formula (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    polynomial_pair_relation p l m Φ ^ p = C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l) * pderiv 0 (local_pair_of_polynomial p Φ) ^ p +
      C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m) * pderiv 1 (local_pair_of_polynomial p Φ) ^ p := by
  haveI : CharP (preserves_product_and_polynomial p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (preserves_product_and_polynomial p)).injective p
  haveI : CharP (local_pair_relation p) p := charP_of_injective_algebraMap (algebraMap (preserves_product_and_polynomial p) (local_pair_relation p)).injective p
  rw [polynomial_pair_relation, add_pow_char, mul_pow, mul_pow, ← C_pow, ← C_pow, ← map_pow (algebraMap (ZMod p) (preserves_product_and_polynomial p)),
    ← map_pow (algebraMap (ZMod p) (preserves_product_and_polynomial p)), ZMod.pow_card, ZMod.pow_card]

theorem polynomial_estimate_of_auxiliary_bound (h_arg_1643 : auxiliary_degree_condition_2) : local_pair_condition_of_weighted_homogeneous := by
  intro p _ a b δ Φ l m hΦ hrel hab
  haveI : DecompositionMonoid (local_pair_relation p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (local_pair_relation p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (local_pair_relation p); exact inferInstance)
  obtain ⟨w, hw⟩ := pair_relation_weighted_homogeneous (p := p) hΦ hab
  obtain ⟨g, hg⟩ := (h_arg_1643 p a b δ Φ).2 hΦ l m
  refine ⟨polynomial_pair_relation p l m Φ ^ p,
    C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l) * (C (b : preserves_product_and_polynomial p) * X 1 ^ p * local_relation_of_bivariate p Φ) -
      C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m) * (C (a : preserves_product_and_polynomial p) * X 0 ^ p * local_relation_of_bivariate p Φ), g, p • w, ?_, hw.pow p,
    hrel.pow_left, hg⟩
  rw [local_pair_derivative_formula, residue_auxiliary_polynomial_1, auxiliary_coeff_poly, auxiliary_polynomial_coefficient]
  simp only [map_add, map_mul, map_sub, map_neg, map_pow]
  ring

end w_arith.Roth_1.NaturalScalarFamilyCondition
