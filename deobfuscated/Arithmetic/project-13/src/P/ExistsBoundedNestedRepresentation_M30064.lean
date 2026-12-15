import P.FgAdjoinAndIsTranscendenceBasis_M97238
import P.OptionEquivLeftRenameSome_M27457
import P.ExistsConjugateCompanionOfTraceZero_M57360

section

noncomputable section
namespace w_arith.One
namespace companion_polynomial_absolute_value_bound
open Polynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1 PolynomialRelations_5

theorem tuple_polynomial_coeff_bound (D d : ℕ) (i : ℕ) :
    is_admissible_polynomial D 0 (3 * d + 2) ((polynomial_of_tuple (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).coeff
        i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ :=
    MvPolynomial.X none ^ d + ∑ j : Fin d, MvPolynomial.X (some j) * MvPolynomial.X none ^ (j : ℕ)
  have hQ : w_arith.V.EffectiveForm_1.Bounded_1 (3 * d + 2) Q := by
    refine effective_form_bound_mono (g := 2 * d + 1) (by omega) (bounded_add_2 (g := 2 * d)
      (effective_form_bound_mono (g := d * 1) (by omega) ?_)
      (effective_form_bound_mono (g := d + (Finset.univ : Finset (Fin d)).card) (by simp; omega)
        (bounded_sum_of_card_le_pow_two _ _ fun j _ => ?_)))
    · exact bounded_pow_1 (degree_coeff_bound_variable (σ := Option (Fin d)) none) d
    · exact effective_form_bound_mono (g := 1 + (j : ℕ) * 1) (by have := j.2; omega)
        (mv_polynomial_mul_bounded_add (degree_coeff_bound_variable _) (bounded_pow_1 (degree_coeff_bound_variable _) _))
  have is_unit_of_matrix_base_change : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
      polynomial_of_tuple (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) := by
    simp [Q, polynomial_of_tuple, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
        Polynomial.map_sum]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (height_bound_option_equiv_left_1 hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← is_unit_of_matrix_base_change, coeff_map]

theorem reflected_tuple_coeff_bound (D d : ℕ) (i : ℕ) :
    is_admissible_polynomial D 0 (3 * d + 2) (((-1) ^ d *
        (polynomial_of_tuple (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
      (1 - X)).coeff i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ := MvPolynomial.C ((-1 : ℤ) ^ d) *
    ((1 - MvPolynomial.X none) ^ d + ∑ j : Fin d,
        MvPolynomial.X (some j) * (1 - MvPolynomial.X none) ^ (j : ℕ))
  have h1 : w_arith.V.EffectiveForm_1.Bounded_1 2 (1 - MvPolynomial.X none : MvPolynomial (Option (Fin d)) ℤ) := by
    rw [sub_eq_add_neg, ← MvPolynomial.C_1]
    exact bounded_add_2 (bounded_int_const (by norm_num)) (bounded_neg (degree_coeff_bound_variable _))
  have hQ : w_arith.V.EffectiveForm_1.Bounded_1 (3 * d + 2) Q := by
    refine effective_form_bound_mono (g := 0 + (3 * d + 2)) (by omega)
        (mv_polynomial_mul_bounded_add (g := 0) (bounded_int_const (by simp)) ?_)
    refine bounded_add_2 (g := 3 * d + 1) (effective_form_bound_mono (g := d * 2) (by omega) ?_)
      (effective_form_bound_mono (g := 2 * d + 1 + (Finset.univ : Finset (Fin d)).card) (by simp; omega)
        (bounded_sum_of_card_le_pow_two _ _ fun j _ => ?_))
    · exact bounded_pow_1 h1 d
    · exact effective_form_bound_mono (g := 1 + (j : ℕ) * 2) (by have := j.2; omega)
        (mv_polynomial_mul_bounded_add (degree_coeff_bound_variable _) (bounded_pow_1 h1 _))
  have is_unit_of_matrix_base_change : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
      (-1) ^ d * (polynomial_of_tuple (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X) := by
    simp [Q, polynomial_of_tuple, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
      Polynomial.map_sum, Polynomial.sum_comp]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (height_bound_option_equiv_left_1 hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← is_unit_of_matrix_base_change, coeff_map]

theorem exists_bounded_nested_representation {σ : Type} {b : ℕ} {F : MvPolynomial σ ℤ} (h : w_arith.V.EffectiveForm_1.Bounded_1 b F) :
    w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.projective_point_field_condition 2 b F := h

theorem thirteen_pow_le_factorial_sq (d : ℕ) : 13 ^ d ≤ (d + 3).factorial ^ 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d + 1 + 3 = (d + 3) + 1 by ring, Nat.factorial_succ, mul_pow, pow_succ, mul_comm]
    exact Nat.mul_le_mul (le_trans (by norm_num)
        (Nat.pow_le_pow_left (show 4 ≤ d + 3 + 1 by omega) 2)) ih

theorem factorial_expression_le_degree_cutoff (d x' : ℕ) :
    d.factorial * ((d + 1).factorial ^ 2 - x') + 13 ^ d * d.factorial ^ 2 *
        (3 * d + 2 + d.factorial) ≤
      degree_cutoff d := by
  set G := (d + 3).factorial
  have h1 : d.factorial ≤ G := Nat.factorial_le (by omega)
  have h2 : (d + 1).factorial ≤ G := Nat.factorial_le (by omega)
  have abv_100 : 6 ≤ G := by
    have h := Nat.factorial_le (show 3 ≤ d + 3 by omega)
    have h3 : Nat.factorial 3 = 6 := rfl
    omega
  have h3 : 3 * d + 2 ≤ G := by
    have hf : d + 2 ≤ (d + 2).factorial := Nat.self_le_factorial _
    have hG : G = (d + 3) * (d + 2).factorial := Nat.factorial_succ (d + 2)
    nlinarith
  have hA : d.factorial * ((d + 1).factorial ^ 2 - x') ≤ G * G ^ 2 :=
    Nat.mul_le_mul h1 ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left h2 2))
  have hB : 13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial) ≤ G ^ 2 * G ^ 2 * (G + G) :=
    Nat.mul_le_mul (Nat.mul_le_mul (thirteen_pow_le_factorial_sq d) (Nat.pow_le_pow_left h1 2))
        (Nat.add_le_add h3 h1)
  have hG : G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) ≤ G ^ 6 := by
    have h5 : G ^ 3 ≤ G ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    calc G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) = G ^ 3 + 2 * G ^ 5 := by ring
      _ ≤ 3 * G ^ 5 := by omega
      _ ≤ G * G ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ = G ^ 6 := by ring
  exact (Nat.add_le_add hA hB).trans hG

end companion_polynomial_absolute_value_bound

open companion_polynomial_absolute_value_bound PolynomialRelations_5 w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1 in
theorem polynomial_absolute_value_bound_holds : companion_polynomial_absolute_value_bound := by
  refine ⟨fun R S _ _ _ _ φ d t => PolynomialDeterminant.tuple_to_list_map φ t, fun d => ?_⟩
  intro 𝒮
  refine ⟨PolynomialDeterminant.length_tuple_to_list_le _, fun f hf =>
    ⟨PolynomialIdeal_2.variable_list_degree_le_factorial_sq d f hf, ?_⟩⟩
  have hD0 : 0 < d.factorial := Nat.factorial_pos d
  have key : ∃ x', x' + 1 ≤ d.factorial ^ 2 * (0 + 1) ∧
      is_admissible_polynomial d.factorial x' (13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial)) f := by
    simp only [𝒮, tuple_to_list, List.mem_append] at hf
    rcases hf with hf | hf
    · exact exists_admissible_polynomial_factorial_bound hD0 d 0 _ _ dvd_rfl (PolynomialIdeal_2.exponent_condition_variable_tuple d).1 (by simp)
        (tuple_polynomial_coeff_bound _ d) f hf
    · exact exists_admissible_polynomial_factorial_bound hD0 d 0 _ _ dvd_rfl (PolynomialIdeal_2.reflected_polynomial_bounds d).1 (by simp)
        (reflected_tuple_coeff_bound _ d) f hf
  obtain ⟨x', hx', hs⟩ := key
  have hE : x' ≤ (d + 1).factorial ^ 2 := by
    have := Nat.pow_le_pow_left (Nat.factorial_le (show d ≤ d + 1 by omega)) 2
    omega
  obtain ⟨F, hF, hb⟩ := hs.scale_data_of_finite_set ((d + 1).factorial ^ 2 - x')
  rw [Nat.add_sub_cancel' hE] at hF
  refine ⟨F, exists_bounded_nested_representation (effective_form_bound_mono (factorial_expression_le_degree_cutoff d x') hb), ?_⟩
  rw [hF, MvPolynomial.smul_eq_C_mul]

end w_arith.One

end

end

section

noncomputable section
namespace w_arith.One
open Polynomial

variable {R : Type} [CommRing R]

private def extended_coefficient {n : ℕ} (a : Fin n → R) (i : ℕ) : R := if h : i < n then a ⟨i, h⟩ else 0

private def indexed_polynomial_of_coefficients {n : ℕ} (a : Fin n → R) (k : ℕ) : R[X] :=
  ∏ i ∈ Finset.range k, (X - C (extended_coefficient a i))

private theorem indexed_polynomial_succ {n : ℕ} (a : Fin n → R) (k : ℕ) :
    indexed_polynomial_of_coefficients a (k + 1) = indexed_polynomial_of_coefficients a k * (X - C (extended_coefficient a k)) :=
  Finset.prod_range_succ _ _

private theorem indexed_polynomial_monic {n : ℕ} (a : Fin n → R) (k : ℕ) : (indexed_polynomial_of_coefficients a k).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

private theorem nat_degree_indexed_polynomial [Nontrivial R] {n : ℕ} (a : Fin n → R) (k : ℕ) :
    (indexed_polynomial_of_coefficients a k).natDegree = k := by
  rw [indexed_polynomial_of_coefficients, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

private theorem indexed_polynomial_eq_prod {n : ℕ} (a : Fin n → R) : indexed_polynomial_of_coefficients a n = ∏ i,
    (X - C (a i)) := by
  rw [indexed_polynomial_of_coefficients, ← Fin.prod_univ_eq_prod_range]
  simp [extended_coefficient]

private def indexed_polynomial_coeff_matrix {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k => (indexed_polynomial_of_coefficients a k).coeff i

private def matrix_of_coeffs {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j k => if j = k then a k else if (j : ℕ) = k + 1 then 1 else 0

private theorem is_unit_coefficient_matrix [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    IsUnit (indexed_polynomial_coeff_matrix a) := by
  have ht := Matrix.matrixOfPolynomials_isUpperTriangular (fun k : Fin n => indexed_polynomial_of_coefficients a k)
    fun k => (nat_degree_indexed_polynomial a k).le
  rw [Matrix.isUnit_iff_isUnit_det, indexed_polynomial_coeff_matrix, Matrix.det_of_isUpperTriangular ht]
  have hd : ∀ k : Fin n, (indexed_polynomial_of_coefficients a k).coeff k = 1 := fun k => by
    have := (indexed_polynomial_monic a k).coeff_natDegree
    rwa [nat_degree_indexed_polynomial] at this
  simp [hd]

private theorem companion_mul_coeff {n : ℕ} (g p : R[X]) (i : Fin n) :
    ∑ j, exists_conjugate_companion_of_trace_zero n g i j * p.coeff j = (X * p).coeff i - g.coeff i * p.coeff (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [Fin.sum_univ_castSucc]
  simp only [exists_conjugate_companion_of_trace_zero, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, add_tsub_cancel_right]
  have eva_108 : ∀ j : Fin m, ¬ (j : ℕ) + 1 = m + 1 := fun j => by have := j.isLt; omega
  simp only [eva_108, ite_false, ite_true, ite_mul, one_mul, zero_mul]
  induction i using Fin.cases with
  | zero => simp
  | succ i =>
    rw [Finset.sum_eq_single i]
    · simp [coeff_X_mul]; ring
    · intro j _ hj
      have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
      simp [this]
    · simp

private theorem companion_intertwines_coefficient_matrix [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    exists_conjugate_companion_of_trace_zero n (∏ i, (X - C (a i))) * indexed_polynomial_coeff_matrix a = indexed_polynomial_coeff_matrix a * matrix_of_coeffs a := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [indexed_polynomial_coeff_matrix, Matrix.of_apply]
  rw [companion_mul_coeff]
  have hsplit : ∀ j : Fin n, (indexed_polynomial_of_coefficients a j).coeff i * matrix_of_coeffs a j k =
      (if j = k then (indexed_polynomial_of_coefficients a k).coeff i * a k else 0) +
        (if (j : ℕ) = k + 1 then (indexed_polynomial_of_coefficients a j).coeff i else 0) := fun j => by
    simp only [matrix_of_coeffs, Matrix.of_apply]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hk : extended_coefficient a k = a k := by simp [extended_coefficient]
  have hsucc := congrArg (fun p => p.coeff (i : ℕ)) (indexed_polynomial_succ a k)
  simp only [hk, mul_sub, coeff_sub, coeff_mul_C] at hsucc
  rw [← indexed_polynomial_eq_prod, mul_comm (indexed_polynomial_of_coefficients a k) X] at *
  by_cases hlt : (k : ℕ) + 1 < n
  · rw [Finset.sum_eq_single ⟨k + 1, hlt⟩]
    · have h0 : (indexed_polynomial_of_coefficients a k).coeff (n - 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [nat_degree_indexed_polynomial]; omega)
      simp only [ite_true, h0, mul_zero, sub_zero]
      rw [hsucc]; ring
    · intro j _ hj
      have : ¬ (j : ℕ) = k + 1 := fun h => hj (Fin.ext h)
      simp [this]
    · simp
  · have hn : n = (k : ℕ) + 1 := by have := k.isLt; omega
    have h1 : (indexed_polynomial_of_coefficients a k).coeff    (n - 1) = 1 := by
      have := (indexed_polynomial_monic a k).coeff_natDegree
      rw [nat_degree_indexed_polynomial] at this
      rwa [show n - 1 = (k : ℕ) by omega]
    have hz : ∀ j : Fin n, ¬ (j : ℕ) = k + 1 := fun j => by have := j.isLt; omega
    simp only [hz, ite_false, Finset.sum_const_zero, add_zero, h1, mul_one]
    rw [congrArg (indexed_polynomial_of_coefficients a) hn, hsucc]; ring

private theorem lower_triangular_mul_diag {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
    (hB : B.IsLowerTriangular) (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hB (show OrderDual.toDual i < OrderDual.toDual j from h), mul_zero]
    · rw [hA (show OrderDual.toDual j < OrderDual.toDual i from h), zero_mul]
  · simp

private theorem aeval_lower_triangular_diagonal {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
    (h : R[X]) : (aeval A h).IsLowerTriangular ∧ ∀ i, aeval A h i i = h.eval (A i i) := by
  induction h using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, Matrix.algebraMap_eq_diagonal]
    exact ⟨Matrix.blockTriangular_diagonal _, fun i => by simp⟩
  | add p q hp hq =>
    rw [map_add]
    exact ⟨hp.1.add hq.1, fun i => by simp [hp.2, hq.2]⟩
  | monomial k c ih =>
    have he : aeval A (C c * X ^ (k + 1)) = aeval A (C c * X ^ k) * A := by
      simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he]
    exact ⟨ih.1.mul hA, fun i => by
      rw [lower_triangular_mul_diag ih.1 hA, ih.2]; simp [pow_succ, mul_assoc]⟩

private theorem aeval_intertwines_1 {n : ℕ} {M P L : Matrix (Fin n) (Fin n) R} (hML : M * P = P * L)
    (h : R[X]) : aeval M h * P = P * aeval L h := by
  induction h using Polynomial.induction_on with
  | C c => simp [Algebra.commutes]
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial k c ih =>
    have he : ∀ A : Matrix (Fin n) (Fin n) R, aeval A (C c * X ^ (k + 1)) =
        aeval A (C c * X ^ k) * A := by
      intro A; simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he, he, mul_assoc, hML, ← mul_assoc, ih, mul_assoc]

theorem charpoly_aeval_companion_of_prod_linear : absolute_value_polynomial_condition_1 := by
  intro R _ _ _ n a h
  obtain ⟨U, hU⟩ := is_unit_coefficient_matrix a
  have hL : (matrix_of_coeffs a).IsLowerTriangular :=
      fun j k (hjk : OrderDual.toDual k < OrderDual.toDual j) => by
    have h_lt_250 : j < k := hjk
    have h1 : j ≠ k := h_lt_250.ne
    have h2 : ¬ (j : ℕ) = k + 1 := by have : (j : ℕ) < k := h_lt_250; omega
    simp [matrix_of_coeffs, h1, h2]
  have hconj : aeval (exists_conjugate_companion_of_trace_zero n (∏ i, (X - C (a i)))) h =
      (U : Matrix (Fin n) (Fin n) R) * aeval (matrix_of_coeffs a) h * (U : Matrix (Fin n) (Fin n) R)⁻¹ := by
    rw [hU, ← aeval_intertwines_1 (companion_intertwines_coefficient_matrix a) h, ← hU, ← Matrix.coe_units_inv,
        mul_assoc,
      Units.mul_inv, mul_one]
  rw [hconj, Matrix.charpoly_units_conj, ← Matrix.charpoly_transpose]
  have hT : (aeval (matrix_of_coeffs a) h).transpose.IsUpperTriangular := fun i j (hij : j < i) =>
    (aeval_lower_triangular_diagonal hL h).1 (show OrderDual.toDual i < OrderDual.toDual j from hij)
  refine (Matrix.charpoly_of_isUpperTriangular _ hT).trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [Matrix.transpose_apply, (aeval_lower_triangular_diagonal hL h).2]
  simp [matrix_of_coeffs]

end w_arith.One

end

end

section

noncomputable section
namespace w_arith.One
open Polynomial w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

namespace arithmetic_absolute_value_bound

theorem polynomial_of_tuple_monic_degree {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] {d : ℕ} (t : Fin d → R) :
    (polynomial_of_tuple t).Monic ∧ (polynomial_of_tuple t).natDegree = d := by
  have h := degree_sum_fin_lt t
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [polynomial_of_tuple, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem map_polynomial_of_tuple {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (f : R →+* S)
    {d : ℕ} (t : Fin d → R) : (polynomial_of_tuple t).map f = polynomial_of_tuple (fun l => f (t l)) := by
  simp [polynomial_of_tuple, Polynomial.map_sum]

theorem embedding_matrix_mul_left_mul {F L : Type} [Field F] [NumberField F] [Field L]
    [CharZero L] {d : ℕ}
    (σ : Fin d → (F →ₐ[ℚ] L)) (e : Module.Basis (Fin d) ℚ F) (x : F) :
    (Matrix.of fun i j => σ i (e j)) * (Algebra.leftMulMatrix e x).map (algebraMap ℚ L) =
      Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j) := by
  ext i j
  have h : σ i (x * e j) = ∑ k, σ i (e k) * algebraMap ℚ L (e.repr (x * e j) k) := by
    conv_lhs => rw [← e.sum_repr (x * e j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.of_apply, ← map_mul, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  rfl

theorem embedding_matrix_nonsingular {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (e : Module.Basis (Fin d) ℚ F) :
    (Matrix.of fun i j => σ i (e j)).det ≠ 0 := by
  have hT : (Matrix.of fun i j => σ i (e j)) =
      (Algebra.embeddingsMatrixReindex ℚ L e σ).transpose := by
    ext i j
    rfl
  rw [hT, Matrix.det_transpose]
  intro h0
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ L e σ
  rw [h0, zero_pow two_ne_zero, ← map_zero (algebraMap ℚ L)] at h
  exact Algebra.discr_not_zero_of_basis ℚ e ((algebraMap ℚ L).injective h)

theorem charpoly_lmul_map_eq_prod {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x : F) (hd : Module.finrank ℚ F = d) :
    (Algebra.lmul ℚ F x).charpoly.map (algebraMap ℚ L) = ∏ i, (X - C (σ i x)) := by
  let e : Module.Basis (Fin d) ℚ F := Module.finBasisOfFinrankEq ℚ F hd
  have hQ : IsUnit (Matrix.of fun i j => σ i (e j)).det := (embedding_matrix_nonsingular σ e).isUnit
  have hM : (Algebra.leftMulMatrix e x).map (algebraMap ℚ L) =
      (Matrix.of fun i j => σ i (e j))⁻¹ *
        (Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j)) := by
    rw [← embedding_matrix_mul_left_mul (fun i => σ i) e x, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul ℚ F x) e, ← Algebra.leftMulMatrix_apply,
    ← Matrix.charpoly_map, hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hQ,
    Matrix.mul_one, Matrix.charpoly_diagonal]

theorem roots_prod_linear {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (v : Fin d → R) :
    (∏ i, (X - C (v i))).roots = Multiset.map v Finset.univ.val := by
  have h := roots_multiset_prod_X_sub_C (Multiset.map v Finset.univ.val)
  rwa [Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod] at h

theorem filter_card_eq_count {α : Type} [DecidableEq α] {d : ℕ} (f : Fin d → α) (c : α) :
    (Finset.univ.filter fun j => f j = c).card =
        Multiset.count c (Multiset.map f Finset.univ.val) := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ => eq_comm

theorem exists_perm_of_multiset_map_eq {α : Type} [DecidableEq α] {d : ℕ} (f g : Fin d → α)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ e : Fin d ≃ Fin d, ∀ i, g (e i) = f i := by
  have hc : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := fun c => by
    rw [Fintype.card_subtype, Fintype.card_subtype, filter_card_eq_count, filter_card_eq_count, h]
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), Equiv.ofFiberEquiv_map _⟩

def first_order_pair_hom (L : Type) [CommRing L] : PowerSeries L →+* DualNumber L where
  toFun f := TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr (PowerSeries.coeff 1 f)
  map_one' := by ext <;> simp [PowerSeries.coeff_one]
  map_mul' f g := by
    ext
    · simp
    · simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp

theorem first_order_pair_hom_apply {L : Type} [CommRing L] (f : PowerSeries L) :
    first_order_pair_hom L f = TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr
        (PowerSeries.coeff 1 f) :=
  rfl

theorem dual_eval_snd_eq_derivative_mul {L : Type} [CommRing L] (P U : L[X]) (y b : L) :
    (eval (TrivSqZeroExt.inl y + TrivSqZeroExt.inr b)
      (P.map (TrivSqZeroExt.inlHom L L) + C DualNumber.eps * U.map
          (TrivSqZeroExt.inlHom L L))).snd =
      (derivative P).eval y * b + U.eval y := by
  have hsq : (TrivSqZeroExt.inr b : DualNumber L) ^ 2 = 0 := by
    rw [sq, TrivSqZeroExt.inr_mul_inr]
  have hinl : ∀ Q : L[X], eval (TrivSqZeroExt.inl y) (Q.map (TrivSqZeroExt.inlHom L L)) =
      TrivSqZeroExt.inl (Q.eval y) := fun Q => eval_map_apply (TrivSqZeroExt.inlHom L L) y
  rw [eval_add_of_sq_eq_zero _ _ _ hsq]
  simp [derivative_map, hinl]
  ring

theorem dual_inr_eq_eps_mul {L : Type} [CommRing L] (b : L) :
    (TrivSqZeroExt.inr b : DualNumber L) = DualNumber.eps * TrivSqZeroExt.inl b := by
  ext <;> simp

end arithmetic_absolute_value_bound

end w_arith.One

end

end

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests
open Polynomial NumberField w_arith.One w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

def nonarchimedean_extension : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ),
    IsNonarchimedean w →
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
      (w' : AbsoluteValue L ℝ),
    IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z

end w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests

end

end
