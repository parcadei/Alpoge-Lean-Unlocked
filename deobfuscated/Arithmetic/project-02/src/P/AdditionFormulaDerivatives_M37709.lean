import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate




namespace kernel_embedding_estimate

open MvPolynomial

theorem value_direct_sum_ge_log_card {A B M ι : Type} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M]
    [Module A M] [Module B M] [IsScalarTower A B M] [Fintype ι] [DecidableEq ι]
    (d : Derivation A B M) (x : ι → B) (p : MvPolynomial ι A) :
    d (aeval x p) = ∑ j, aeval x (pderiv j p) • d (x j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, map_add,
      add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    simp [Pi.single_apply]

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}
  (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n))

def exists_invertible_matrix_of_embeddings (q : MvPolynomial (Fin (n + 1)) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) B :=
  (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) q P.relation i)).map (aeval P.val)

theorem polynomial_transform_eq_det (q : MvPolynomial (Fin (n + 1)) A) :
    aeval P.val (auxiliary_polynomial_transform P.relation q) = (exists_invertible_matrix_of_embeddings P q).det := by
  rw [auxiliary_polynomial_transform]
  exact RingHom.map_det (aeval (R := A) P.val).toRingHom _

theorem differential_sum_erase (p q : MvPolynomial (Fin (n + 1)) A) (v : Fin (n + 1) → B) :
    (exists_invertible_matrix_of_embeddings P p).updateRow 0 v = (exists_invertible_matrix_of_embeddings P q).updateRow 0 v := by
  ext i j
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [Matrix.updateRow_apply, exists_invertible_matrix_of_embeddings]

theorem exists_spanning_families_of_power_bound (p q : MvPolynomial (Fin (n + 1)) A) (k : Fin (n + 1)) :
    (exists_invertible_matrix_of_embeddings P p).adjugate k 0 = (exists_invertible_matrix_of_embeddings P q).adjugate k 0 := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply, differential_sum_erase]

variable {M : Type} [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]

theorem row (d : Derivation A B M) (p : MvPolynomial (Fin (n + 1)) A) (i : Fin (n + 1)) :
    ∑ k, exists_invertible_matrix_of_embeddings P p i k • d (P.val k) = if i = 0 then d (aeval P.val p) else 0 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [exists_invertible_matrix_of_embeddings, Matrix.map_apply, Matrix.of_apply, Fin.cons_zero, ite_true]
    rw [value_direct_sum_ge_log_card]
  · simp only [exists_invertible_matrix_of_embeddings, Matrix.map_apply, Matrix.of_apply, Fin.cons_succ, Fin.succ_ne_zero,
      ite_false]
    rw [← value_direct_sum_ge_log_card, P.aeval_val_relation, map_zero]

theorem addition_formula_derivatives (d : Derivation A B M) (p : MvPolynomial (Fin (n + 1)) A) (j : Fin (n + 1)) :
    (exists_invertible_matrix_of_embeddings P p).det • d (P.val j) = (exists_invertible_matrix_of_embeddings P p).adjugate j 0 • d (aeval P.val p) := by
  have h : ∀ k, ((exists_invertible_matrix_of_embeddings P p).adjugate * exists_invertible_matrix_of_embeddings P p) j k = ((exists_invertible_matrix_of_embeddings P p).det • (1 : Matrix _ _ B)) j k := by
    intro k
    rw [Matrix.adjugate_mul]
  calc (exists_invertible_matrix_of_embeddings P p).det • d (P.val j)
      = ∑ k, ((exists_invertible_matrix_of_embeddings P p).det • (1 : Matrix _ _ B)) j k • d (P.val k) := by
        simp [Matrix.one_apply]
    _ = ∑ k, ∑ i, ((exists_invertible_matrix_of_embeddings P p).adjugate j i * exists_invertible_matrix_of_embeddings P p i k) • d (P.val k) := by
        simp only [← h, Matrix.mul_apply, Finset.sum_smul]
    _ = ∑ i, (exists_invertible_matrix_of_embeddings P p).adjugate j i • ∑ k, exists_invertible_matrix_of_embeddings P p i k • d (P.val k) := by
        rw [Finset.sum_comm]
        simp [Finset.smul_sum, mul_smul]
    _ = _ := by simp [row]

end kernel_embedding_estimate

theorem projective_polynomial_bound : polynomial_bound_of_adapted_lift := by
  intro _ A B _ _ _ δ ⟨n, P, hP⟩ M _ _ _ _ d u f
  classical
  obtain ⟨p, rfl⟩ := P.aeval_val_surjective u
  obtain ⟨q, rfl⟩ := P.aeval_val_surjective f
  rw [hP, hP, kernel_embedding_estimate.polynomial_transform_eq_det, kernel_embedding_estimate.polynomial_transform_eq_det, kernel_embedding_estimate.value_direct_sum_ge_log_card d P.val q, Finset.smul_sum,
    Matrix.det_eq_sum_mul_adjugate_row (kernel_embedding_estimate.exists_invertible_matrix_of_embeddings P q) 0, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm, kernel_embedding_estimate.addition_formula_derivatives, kernel_embedding_estimate.exists_spanning_families_of_power_bound P q p, ← mul_smul]
  simp [kernel_embedding_estimate.exists_invertible_matrix_of_embeddings]

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
