module
public import Q.ArithmeticAction_M31110

@[expose] public section

noncomputable section
namespace MultivariatePolynomial_2
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k S S' : Type*} [CommRing k] [CommRing S] [CommRing S']
  [Algebra k S] [Algebra k S']

theorem ev_variable (z : Fin n → WittVector p S) (v : V n) : ev k z (X v) = (z v.1).coeff v.2 := by
  simp [ev]
theorem map_coordinate_eval (φ : S →ₐ[k] S') (z : Fin n → WittVector p S) (P : MvPolynomial (V n) k) :
    φ (ev k z P) = ev k (fun i => WittVector.map (φ : S →+* S') (z i)) P := by
  have : φ.comp (ev k z) = ev k (fun i => WittVector.map (φ : S →+* S') (z i)) := by
    ext v; simp [ev]
  exact DFunLike.congr_fun this P
theorem map_universal_witt_polynomial_1 (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (ev k z : MvPolynomial (V n) k →+* S) (exists_universal_support_polynomial p k i) = z i := by
  ext j; simp [ev, exists_universal_support_polynomial]
theorem specialization_relation_congr (φ : S →ₐ[k] S') (c : WittVector p k) :
    WittVector.map (φ : S →+* S') (algebraic_relation_of_cofinite_specializations p k S c) = algebraic_relation_of_cofinite_specializations p k S' c := by
  ext j; simp [algebraic_relation_of_cofinite_specializations]
theorem witt_map_action (φ : S →ₐ[k] S') (B : Matrix (Fin n) (Fin n) (WittVector p k))
    (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (φ : S →+* S') (arithmeticAction_1 B z i) =
      arithmeticAction_1 B (fun i => WittVector.map (φ : S →+* S') (z i)) i := by
  simp only [arithmeticAction_1, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, specialization_relation_congr]
theorem map_witt_coordinates (φ : S →+* S') (y : ℕ → S) :
    WittVector.map φ (map_one_intertwine_iff p y) = map_one_intertwine_iff p fun j => φ (y j) := by
  ext j; by_cases h : j = 0 <;> simp [map_one_intertwine_iff, h]
theorem map_parameter_chart (φ : S →+* S') (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector.map φ (exists_chart_for_parameter_fiber p e i0 y i) = exists_chart_for_parameter_fiber p e i0 (fun v => φ (y v)) i := by
  by_cases h : i = i0 <;> simp [exists_chart_for_parameter_fiber, h, map_witt_coordinates]
theorem matrix_action_comp_1 (B' B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p S) :
    arithmeticAction_1 B' (arithmeticAction_1 B z) = arithmeticAction_1 (B' * B) z := by
  simp only [arithmeticAction_1, Matrix.mulVec_mulVec, Matrix.map_mul]
theorem one_matrix_action (z : Fin n → WittVector p S) :
    arithmeticAction_1 (1 : Matrix (Fin n) (Fin n) (WittVector p k)) z = z := by
  simp [arithmeticAction_1]
theorem witt_action_add (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z z' : Fin n → WittVector p S) :
    arithmeticAction_1 B (fun i => z i + z' i) = fun i => arithmeticAction_1 B z i + arithmeticAction_1 B z' i :=
  Matrix.mulVec_add _ z z'
theorem eval_elimination_coordinate (P : MvPolynomial (V n) k) : ev k (exists_universal_support_polynomial p k) P = P := by
  have : ev k (exists_universal_support_polynomial p k) = AlgHom.id k (MvPolynomial (V n) k) := by
    ext v : 1; simp [ev, exists_universal_support_polynomial]
  rw [this]; rfl
theorem ev_eq_of_truncate_eq {m : ℕ} {z z' : Fin n → WittVector p S} {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m})
    (h : ∀ i, WittVector.truncate (m + 1) (z i) = WittVector.truncate (m + 1) (z' i)) :
    ev k z P = ev k z' P := by
  rw [mem_supported] at hP
  refine MvPolynomial.hom_congr_vars (f₁ := (ev k z : MvPolynomial (V n) k →+* S))
    (f₂ := (ev k z' : MvPolynomial (V n) k →+* S)) ?_ ?_ rfl
  · ext c; simp [ev]
  · intro v wed_100 _
    simpa [ev] using truncate_eq_iff_coeff_eq.1 (h v.1) v.2 (hP wed_100)
theorem truncate_action_congr {m : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z z' : Fin n → WittVector p S}
    (h : ∀ i, WittVector.truncate m (z i) = WittVector.truncate m (z' i)) (i : Fin n) :
    WittVector.truncate m (arithmeticAction_1 B z i) = WittVector.truncate m (arithmeticAction_1 B z' i) := by
  simp only [arithmeticAction_1, Matrix.mulVec, dotProduct, map_sum, map_mul, h]

end MultivariatePolynomial_2
