module
public import P.DetImPos_M71312
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

open Polynomial Finset
open scoped BigOperators Matrix

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.PolynomialMatrices

def sum_bilinear_columns_mul_transpose (p q : ℝ[X]) : Polynomial ℝ[X] := q.map (C : ℝ →+* ℝ[X]) * Polynomial.C p

theorem coeff_tensor_polynomial (p q : ℝ[X]) (i j : ℕ) : ((sum_bilinear_columns_mul_transpose p q).coeff j).coeff i = p.coeff i * q.coeff j := by
  rw [sum_bilinear_columns_mul_transpose, coeff_mul_C, coeff_map, coeff_C_mul, mul_comm]

theorem tensor_polynomial_mul (p p' q q' : ℝ[X]) : sum_bilinear_columns_mul_transpose (p * p') (q * q') = sum_bilinear_columns_mul_transpose p q * sum_bilinear_columns_mul_transpose p' q' := by
  simp only [sum_bilinear_columns_mul_transpose, Polynomial.map_mul, map_mul]
  ring

theorem sum_product_eq_product_sum_blocks (p q : ℝ[X]) (n : ℕ) : sum_bilinear_columns_mul_transpose (p ^ n) (q ^ n) = sum_bilinear_columns_mul_transpose p q ^ n := by
  simp only [sum_bilinear_columns_mul_transpose, Polynomial.map_pow, map_pow]
  ring

theorem bilinear_constants (a b : ℝ) : sum_bilinear_columns_mul_transpose (C a) (C b) = C (C (a * b)) := by
  simp only [sum_bilinear_columns_mul_transpose, map_C, map_mul]
  ring

def exists_partial_specialization_lift (σ τ : ℝ) : Polynomial ℝ[X] →+* ℝ := (evalRingHom σ).comp (evalRingHom (C τ))

theorem eval_bilinear_columns (σ τ : ℝ) (p q : ℝ[X]) : exists_partial_specialization_lift σ τ (sum_bilinear_columns_mul_transpose p q) = p.eval σ * q.eval τ := by
  simp only [exists_partial_specialization_lift, sum_bilinear_columns_mul_transpose, RingHom.comp_apply, coe_evalRingHom, eval_mul, eval_C, eval_map,
    eval₂_at_apply]
  ring

theorem specialize_constant (σ τ a : ℝ) : exists_partial_specialization_lift σ τ (C (C a)) = a := by
  simp [exists_partial_specialization_lift]

theorem specialize_product_model (σ τ : ℝ) : exists_partial_specialization_lift σ τ bivariate_real_polynomial = ProductCoordinateModel σ τ := by
  simp [exists_partial_specialization_lift, bivariate_real_polynomial, ProductCoordinateModel]
  ring

theorem exists_endomorphism_of_transcendence_basis {P Q : Polynomial ℝ[X]} (h : ∀ σ τ, exists_partial_specialization_lift σ τ P = exists_partial_specialization_lift σ τ Q) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Polynomial.C_injective (R := ℝ)))
  rintro _ ⟨τ, rfl⟩
  exact Polynomial.funext fun σ => h σ τ

theorem tensor_polynomial_add_expansion (v : Fin 3) : bivariate_real_polynomial = sum_bilinear_columns_mul_transpose (relation_term_value v) (relation_term_value v) + sum_bilinear_columns_mul_transpose (le_of_index_le v) (le_of_index_le v) :=
  exists_endomorphism_of_transcendence_basis fun σ τ => by
    rw [map_add, eval_bilinear_columns, eval_bilinear_columns, specialize_product_model]
    exact RealPolynomial.eval_relation_pair_sum v σ τ

theorem relation_self_pairing : ∑ v, C (C (exists_bounded_projective_scaling v)) * sum_bilinear_columns_mul_transpose (relation_term_value v) (relation_term_value v) = bivariate_real_polynomial :=
  exists_endomorphism_of_transcendence_basis fun σ τ => by
    rw [map_sum, specialize_product_model]
    simp only [map_mul, specialize_constant, eval_bilinear_columns]
    exact RealPolynomial.sum_relation_eval_eq_product σ τ

def homogeneous_gradient_estimate (r : ℕ) (v : Fin 3) (l : ℕ) : ℝ[X] :=
  C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * relation_term_value v ^ (r - l) * le_of_index_le v ^ l

theorem coefficient_eq_gradient_coeff (r : ℕ) (v : Fin 3) (k l : Fin (r + 1)) : fin_100 r v k l = (homogeneous_gradient_estimate r v l).coeff k := rfl

theorem tensor_polynomial_pow_expansion (r : ℕ) (v : Fin 3) (l : ℕ) :
    sum_bilinear_columns_mul_transpose (homogeneous_gradient_estimate r v l) (homogeneous_gradient_estimate r v l) =
      (r.choose l : Polynomial ℝ[X]) * sum_bilinear_columns_mul_transpose (relation_term_value v) (relation_term_value v) ^ (r - l) * sum_bilinear_columns_mul_transpose (le_of_index_le v) (le_of_index_le v) ^ l := by
  rw [homogeneous_gradient_estimate, tensor_polynomial_mul, tensor_polynomial_mul, bilinear_constants, sum_product_eq_product_sum_blocks, sum_product_eq_product_sum_blocks, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp only [map_natCast]

theorem sum_choose_mul_pow_eq_add_pow {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    ∑ l ∈ range (n + 1), (n.choose l : R) * x ^ (n - l) * y ^ l = (x + y) ^ n := by
  rw [add_comm x y, add_pow]
  refine sum_congr rfl fun l _ => ?_
  ring

theorem sum_choose_weighted_pred {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    ∑ l ∈ range (n + 1), ((n : R) - l) * ((n.choose l : R) * x ^ (n - l) * y ^ l) =
      n * x * (x + y) ^ (n - 1) := by
  rcases n with _ | m
  · simp
  · rw [sum_range_succ, Nat.add_sub_cancel, ← sum_choose_mul_pow_eq_add_pow x y m, mul_sum]
    simp only [sub_self, zero_mul, add_zero]
    refine sum_congr rfl fun l hl => ?_
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hl)
    have h := congrArg (Nat.cast : ℕ → R) (Nat.choose_mul_succ_eq m l)
    push_cast [Nat.cast_sub (by omega : l ≤ m + 1)] at h
    rw [show m + 1 - l = (m - l) + 1 by omega, pow_succ]
    push_cast
    linear_combination (-(x ^ (m - l) * x * y ^ l)) * h

theorem gradient_self_pairing (r : ℕ) (v : Fin 3) :
    bivariate_real_polynomial ^ r = ∑ l ∈ range (r + 1), sum_bilinear_columns_mul_transpose (homogeneous_gradient_estimate r v l) (homogeneous_gradient_estimate r v l) := by
  rw [tensor_polynomial_add_expansion v, ← sum_choose_mul_pow_eq_add_pow]
  exact sum_congr rfl fun l _ => (tensor_polynomial_pow_expansion r v l).symm

theorem coefficient_matrix_mul_transpose (r : ℕ) (v : Fin 3) : fin_100 r v * (fin_100 r v)ᵀ = automorphy_coefficient_locus r := by
  ext i j
  show ∑ l, fin_100 r v i l * fin_100 r v j l = ((bivariate_real_polynomial ^ r).coeff j).coeff i
  rw [gradient_self_pairing r v, finset_sum_coeff, finset_sum_coeff, Finset.sum_range]
  simp only [coeff_tensor_polynomial, coefficient_eq_gradient_coeff]

theorem relation_pairing_mul_pow (r : ℕ) (v : Fin 3) :
    ∑ l ∈ range (r + 1), C (C ((r : ℝ) - (l : ℝ))) * sum_bilinear_columns_mul_transpose (homogeneous_gradient_estimate r v l) (homogeneous_gradient_estimate r v l) =
      C (C (r : ℝ)) * sum_bilinear_columns_mul_transpose (relation_term_value v) (relation_term_value v) * bivariate_real_polynomial ^ (r - 1) := by
  simp only [map_sub, map_natCast]
  rw [tensor_polynomial_add_expansion v, ← sum_choose_weighted_pred]
  exact sum_congr rfl fun l _ => by rw [tensor_polynomial_pow_expansion]

theorem sum_gradient_self_pairing (r : ℕ) :
    ∑ v, C (C (exists_bounded_projective_scaling v)) * ∑ l ∈ range (r + 1), C (C ((r : ℝ) - (l : ℝ))) * sum_bilinear_columns_mul_transpose (homogeneous_gradient_estimate r v l) (homogeneous_gradient_estimate r v l) =
      C (C (r : ℝ)) * bivariate_real_polynomial ^ r := by
  simp only [relation_pairing_mul_pow]
  have e : ∀ v, C (C (exists_bounded_projective_scaling v)) * (C (C (r : ℝ)) * sum_bilinear_columns_mul_transpose (relation_term_value v) (relation_term_value v) * bivariate_real_polynomial ^ (r - 1)) =
      (C (C (r : ℝ)) * bivariate_real_polynomial ^ (r - 1)) * (C (C (exists_bounded_projective_scaling v)) * sum_bilinear_columns_mul_transpose (relation_term_value v) (relation_term_value v)) := fun v => by ring
  simp only [e, ← mul_sum, relation_self_pairing]
  rcases r with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    ring

theorem sum_mul_transpose_eq_smul (r : ℕ) :
    ∑ v, exists_bounded_projective_scaling v • (fin_100 r v * Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) *
      (fin_100 r v)ᵀ) = (r : ℝ) • automorphy_coefficient_locus r := by
  ext i j
  have key := congrArg (fun P : Polynomial ℝ[X] => (P.coeff j).coeff i) (sum_gradient_self_pairing r)
  simp only [finset_sum_coeff, coeff_C_mul, coeff_tensor_polynomial, Finset.sum_range] at key
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Eq.trans ?_ key
  refine sum_congr rfl fun v _ => ?_
  congr 1
  refine sum_congr rfl fun l _ => ?_
  simp only [coefficient_eq_gradient_coeff]
  ring

end ExtendedRiemannHypothesis_1.Filter.PolynomialMatrices
