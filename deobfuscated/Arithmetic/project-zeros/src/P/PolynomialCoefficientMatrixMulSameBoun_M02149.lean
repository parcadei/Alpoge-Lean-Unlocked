module
public import P.FieldRangeLeOfRatiosGenerate_M75980

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.Loc.PolynomialReduction.upper_half_plane_relation

open Ari_102 Ari_102.weighted_atlas_transform Polynomial

theorem polynomial_coefficient_matrix_mul_same_bound (p q : ℤ[X]) (b : ℕ) : rectangular_polynomial_matrix (p * q) b b = rectangular_polynomial_matrix p b b * rectangular_polynomial_matrix q b b := by
  ext r i
  rw [Matrix.mul_apply]
  simp only [rectangular_polynomial_matrix]
  rw [mul_assoc, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Prod.swap_prod_mk]
  have hr : (r : ℕ) < b := r.isLt
  let g : ℕ → ℤ := fun k => (p * X ^ k).coeff (r : ℕ) * (q * X ^ (i : ℕ)).coeff k
  have e1 : ∀ k ∈ Finset.range ((r : ℕ).succ),
      p.coeff ((r : ℕ) - k) * (q * X ^ (i : ℕ)).coeff k = g k := by
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [g]
    rw [coeff_mul_X_pow' p k, if_pos (by omega)]
  rw [Finset.sum_congr rfl e1]
  rw [Finset.sum_subset (s₂ := Finset.range b) ?_ ?_]
  · exact (Fin.sum_univ_eq_sum_range g b).symm
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  · intro j _ hj
    rw [Finset.mem_range] at hj
    rw [coeff_mul_X_pow' p j, if_neg (by omega), zero_mul]

theorem coefficient_matrix_congr {p q : ℤ[X]} {b : ℕ} (h : ∀ i < b, p.coeff i = q.coeff i) :
    rectangular_polynomial_matrix p b b = rectangular_polynomial_matrix q b b := by
  ext r i
  simp only [rectangular_polynomial_matrix, coeff_mul_X_pow']
  split_ifs with hi
  · exact h _ (by omega)
  · rfl

theorem coefficient_matrix_constant (c : ℤ) (b : ℕ) : rectangular_polynomial_matrix (C c) b b = c • (1 : Matrix (Fin b) (Fin b) ℤ) := by
  ext r i
  simp only [rectangular_polynomial_matrix, coeff_C_mul, coeff_X_pow, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.ext_iff]

theorem det_polynomial_coefficient_matrix (p : ℤ[X]) (b : ℕ) : (rectangular_polynomial_matrix p b b).det = p.coeff 0 ^ b := by
  rw [Matrix.det_of_lowerTriangular]
  · simp only [rectangular_polynomial_matrix, coeff_mul_X_pow', le_refl, if_true, Nat.sub_self]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro r i hri
    have hlt : (r : ℕ) < i := hri
    simp only [rectangular_polynomial_matrix, coeff_mul_X_pow']
    rw [if_neg (by omega)]

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.Loc.PolynomialReduction.upper_half_plane_relation
