module
public import P.AnalyticGroupCoordinatesAtOne_M09964

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

private lemma monic_nat_degree_normalized_derivative [Nontrivial R] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r + 1) :
    (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).Monic ∧
      (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).natDegree = r := by
  have hle : (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).natDegree ≤ r :=
    (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le B).trans (by omega))
  have hc : (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).coeff r = 1 := by
    rw [coeff_C_mul, coeff_derivative, show B.coeff (r + 1) = 1 by rw [← hr]; exact hB,
      one_mul, show ((r : R) + 1) = algebraMap ℚ R (r + 1) by simp, ← map_mul,
      inv_mul_cancel₀ (by positivity), map_one]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one r hle hc,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; exact one_ne_zero)⟩

theorem matrix_polynomial_monic (r : ℕ) (B : R[X]) : (polynomial_transform_over_rat_algebra r B).Monic :=
  Matrix.charpoly_monic _

theorem matrix_polynomial_nat_degree [Nontrivial R] (r : ℕ) (B : R[X]) : (polynomial_transform_over_rat_algebra r B).natDegree = r := by
  rw [polynomial_transform_over_rat_algebra, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem recursive_comp_monic_and_nat_degree [Nontrivial R] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r) : (recursive_polynomial_comp r B).Monic ∧ (recursive_polynomial_comp r B).natDegree = r.factorial := by
  induction r generalizing B with
  | zero => simp [recursive_polynomial_comp]
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih (matrix_polynomial_monic r B) (matrix_polynomial_nat_degree r B)
    rw [recursive_polynomial_comp]
    refine ⟨h1.comp hB (by omega), ?_⟩
    rw [natDegree_comp_eq_of_mul_ne_zero (by simp [h1.leadingCoeff, hB.leadingCoeff]), h2, hr,
      Nat.factorial_succ, mul_comm]

theorem polynomial_matrix_map_1 [Nontrivial R] {r : ℕ} {B : R[X]} (hB : B.Monic) (hr : B.natDegree = r + 1)
    (f : R →+* S) : polynomial_transform_over_rat_algebra r (B.map f) = (polynomial_transform_over_rat_algebra r B).map f := by
  rw [polynomial_transform_over_rat_algebra, polynomial_transform_over_rat_algebra, ← Matrix.charpoly_map]
  congr 1
  ext i j
  rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, ← coeff_map,
    map_modByMonic f (monic_nat_degree_normalized_derivative hB hr).1, Polynomial.map_mul,
    Polynomial.map_pow, map_X, Polynomial.map_mul, map_C, derivative_map,
    RingHom.map_rat_algebraMap f]

theorem recursive_comp_map [Nontrivial R] [Nontrivial S] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r) (f : R →+* S) : recursive_polynomial_comp r (B.map f) = (recursive_polynomial_comp r B).map f := by
  induction r generalizing B with
  | zero => simp [recursive_polynomial_comp]
  | succ r ih =>
    rw [recursive_polynomial_comp, recursive_polynomial_comp, polynomial_matrix_map_1 hB hr,
      ih (matrix_polynomial_monic r B) (matrix_polynomial_nat_degree r B), Polynomial.map_comp]

theorem map_polynomial_coordinate [Nontrivial R] [Nontrivial S] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r) (f : R →+* S) (i : Fin r) :
    recursive_matrix_polynomial_data r (B.map f) i = f (recursive_matrix_polynomial_data r B i) := by
  induction r generalizing B with
  | zero => exact i.elim0
  | succ r ih =>
    induction i using Fin.cases with
    | zero =>
      simp only [recursive_matrix_polynomial_data, Fin.cons_zero]
      rw [polynomial_matrix_map_1 hB hr, recursive_comp_map (matrix_polynomial_monic r B) (matrix_polynomial_nat_degree r B),
        eval_zero_map]
    | succ i =>
      simp only [recursive_matrix_polynomial_data, Fin.cons_succ]
      rw [polynomial_matrix_map_1 hB hr]
      exact ih (matrix_polynomial_monic r B) (matrix_polynomial_nat_degree r B) i

end

private lemma critical_value_is_root {k : Type} [Field k] [CharZero k] {r : ℕ} {B : k[X]}
    (hB : B.Monic) (hr : B.natDegree = r + 1) {b : k} (hb : (derivative B).eval b = 0) :
    (polynomial_transform_over_rat_algebra r B).eval (B.eval b) = 0 := by
  obtain ⟨hD, h_loc_9630⟩ := monic_nat_degree_normalized_derivative hB hr
  rw [polynomial_transform_over_rat_algebra, Matrix.eval_charpoly, ← Matrix.exists_vecMul_eq_zero_iff]
  set D := C (algebraMap ℚ k ((r + 1 : ℚ)⁻¹)) * derivative B with h_arg_7868
  have h_loc_20842 : D.eval b = 0 := by simp [h_arg_7868, hb]
  have hD1 : D ≠ 1 := fun h => by simp [h] at h_loc_20842
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h =>
    hD1 (eq_one_of_monic_natDegree_zero hD (h_loc_9630.trans h))
  refine ⟨fun i => b ^ (i : ℕ), fun h => by simpa using congr_fun h ⟨0, hr0⟩, ?_⟩
  ext j
  have h_loc_874 : ((B * X ^ (j : ℕ)) %ₘ D).eval b = B.eval b * b ^ (j : ℕ) := by
    have h := congr_arg (eval b) (modByMonic_add_div (B * X ^ (j : ℕ)) D)
    rwa [eval_add, eval_mul, h_loc_20842, zero_mul, add_zero, eval_mul, eval_pow, eval_X] at h
  have hsum : ∑ i : Fin r, b ^ (i : ℕ) * ((B * X ^ (j : ℕ)) %ₘ D).coeff i =
      B.eval b * b ^ (j : ℕ) := by
    rw [← h_loc_874, eval_eq_sum_range' ((natDegree_modByMonic_lt _ hD hD1).trans_eq h_loc_9630),
      ← Fin.sum_univ_eq_sum_range (fun i => ((B * X ^ (j : ℕ)) %ₘ D).coeff i * b ^ i)]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Matrix.vecMul_sub, Pi.sub_apply, Matrix.scalar_apply, Matrix.vecMul_diagonal,
    Pi.zero_apply]
  rw [sub_eq_zero, mul_comm]
  exact hsum.symm

theorem recursive_comp_eval_mem_range {k : Type} [Field k] [CharZero k] {r : ℕ} {B : k[X]} (hB : B.Monic)
    (hr : B.natDegree = r) (b : k)
    (hb : B.eval b = 0 ∨ (derivative (recursive_polynomial_comp r B)).eval b = 0) :
    ∃ i, (recursive_polynomial_comp r B).eval b = recursive_matrix_polynomial_data r B i := by
  induction r generalizing B b with
  | zero => simp [eq_one_of_monic_natDegree_zero hB hr, recursive_polynomial_comp] at hb
  | succ r ih =>
    have hS := matrix_polynomial_monic r B
    have h_loc_15499 := matrix_polynomial_nat_degree r B
    rw [recursive_polynomial_comp, derivative_comp, eval_mul, eval_comp, mul_eq_zero] at hb
    rw [recursive_polynomial_comp, eval_comp]
    rcases hb with hb | hb | hb
    · exact ⟨0, by simp [recursive_matrix_polynomial_data, hb]⟩
    · obtain ⟨i, hi⟩ := ih hS h_loc_15499 (B.eval b) (Or.inl (critical_value_is_root hB hr hb))
      exact ⟨i.succ, by simp [recursive_matrix_polynomial_data, hi]⟩
    · obtain ⟨i, hi⟩ := ih hS h_loc_15499 (B.eval b) (Or.inr hb)
      exact ⟨i.succ, by simp [recursive_matrix_polynomial_data, hi]⟩

theorem exists_universal_recursive_coeff (r : ℕ) :
    ∃ (p : ℕ → MvPolynomial (Fin r) ℚ) (a : Fin r → MvPolynomial (Fin r) ℚ),
      ∀ (F : Type) [Field F] [CharZero F] (B : F[X]), B.Monic → B.natDegree = r →
        (∀ j, (recursive_polynomial_comp r B).coeff j = MvPolynomial.aeval (fun i : Fin r => B.coeff i) (p j)) ∧
          ∀ i, recursive_matrix_polynomial_data r B i = MvPolynomial.aeval (fun i : Fin r => B.coeff i) (a i) := by
  set U : (MvPolynomial (Fin r) ℚ)[X] :=
    X ^ r + ∑ i : Fin r, C (MvPolynomial.X i) * X ^ (i : ℕ) with hU
  have exists_weighted_homogeneous_monic_relation := degree_sum_fin_lt (fun i : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) ℚ))
  have h_monic_17 : U.Monic := monic_X_pow_add exists_weighted_homogeneous_monic_relation
  have log_height_nat_cast_le_finrank_mul : U.natDegree = r := by
    rw [hU, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  refine ⟨fun j => (recursive_polynomial_comp r U).coeff j, recursive_matrix_polynomial_data r U, fun F _ _ B hB hr => ?_⟩
  set f : MvPolynomial (Fin r) ℚ →+* F := (MvPolynomial.aeval (R := ℚ) fun i : Fin r => B.coeff i).toRingHom with hf
  have is_unit_of_matrix_base_change : U.map f = B := by
    conv_rhs => rw [hB.as_sum, hr]
    simp [hU, hf, Polynomial.map_sum, ← Fin.sum_univ_eq_sum_range (fun i => C (B.coeff i) * X ^ i)]
  refine ⟨fun j => ?_, fun i => ?_⟩
  · conv_lhs => rw [← is_unit_of_matrix_base_change]
    rw [recursive_comp_map h_monic_17 log_height_nat_cast_le_finrank_mul f, coeff_map]
    rfl
  · conv_lhs => rw [← is_unit_of_matrix_base_change]
    rw [map_polynomial_coordinate h_monic_17 log_height_nat_cast_le_finrank_mul f]
    rfl

end w_arith.scalar_extension_condition_1
