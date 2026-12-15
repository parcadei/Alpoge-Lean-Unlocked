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
  simp only [ev, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp [WittVector.map_coeff]
theorem map_universal_witt_polynomial_1 (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (ev k z : MvPolynomial (V n) k →+* S) (exists_universal_support_polynomial p k i) = z i := by
  ext j
  simp [exists_universal_support_polynomial, ev, WittVector.map_coeff]
theorem specialization_relation_congr (φ : S →ₐ[k] S') (c : WittVector p k) :
    WittVector.map (φ : S →+* S') (algebraic_relation_of_cofinite_specializations p k S c) = algebraic_relation_of_cofinite_specializations p k S' c := by
  ext j
  simp [algebraic_relation_of_cofinite_specializations, WittVector.map_coeff]
theorem witt_map_action (φ : S →ₐ[k] S') (B : Matrix (Fin n) (Fin n) (WittVector p k))
    (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (φ : S →+* S') (arithmeticAction_1 B z i) =
      arithmeticAction_1 B (fun i => WittVector.map (φ : S →+* S') (z i)) i := by
  simp [arithmeticAction_1, Matrix.mulVec, dotProduct, map_sum, specialization_relation_congr]
theorem map_witt_coordinates (φ : S →+* S') (y : ℕ → S) :
    WittVector.map φ (map_one_intertwine_iff p y) = map_one_intertwine_iff p fun j => φ (y j) := by
  ext j
  by_cases hj : j = 0 <;> simp [map_one_intertwine_iff, hj, WittVector.map_coeff]
theorem map_parameter_chart (φ : S →+* S') (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector.map φ (exists_chart_for_parameter_fiber p e i0 y i) = exists_chart_for_parameter_fiber p e i0 (fun v => φ (y v)) i := by
  simp only [exists_chart_for_parameter_fiber, map_mul, map_pow, WittVector.map_teichmuller, map_witt_coordinates]
  split_ifs <;> simp [map_witt_coordinates]
theorem matrix_action_comp_1 (B' B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p S) :
    arithmeticAction_1 B' (arithmeticAction_1 B z) = arithmeticAction_1 (B' * B) z := by
  unfold arithmeticAction_1
  rw [Matrix.mulVec_mulVec, Matrix.map_mul]
theorem one_matrix_action (z : Fin n → WittVector p S) :
    arithmeticAction_1 (1 : Matrix (Fin n) (Fin n) (WittVector p k)) z = z := by
  unfold arithmeticAction_1
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
theorem witt_action_add (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z z' : Fin n → WittVector p S) :
    arithmeticAction_1 B (fun i => z i + z' i) = fun i => arithmeticAction_1 B z i + arithmeticAction_1 B z' i := by
  unfold arithmeticAction_1
  exact Matrix.mulVec_add _ z z'
theorem eval_elimination_coordinate (P : MvPolynomial (V n) k) : ev k (exists_universal_support_polynomial p k) P = P := by
  have hX : (fun v : V n => (exists_universal_support_polynomial p k v.1).coeff v.2) = X := by
    funext v
    simp [exists_universal_support_polynomial]
  simp only [ev, hX, aeval_X_left_apply]
theorem ev_eq_of_truncate_eq {m : ℕ} {z z' : Fin n → WittVector p S} {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m})
    (h : ∀ i, WittVector.truncate (m + 1) (z i) = WittVector.truncate (m + 1) (z' i)) :
    ev k z P = ev k z' P := by
  rw [supported_eq_range_rename] at hP
  obtain ⟨Q, rfl⟩ := hP
  simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
  refine congrArg (fun f : _ → S => aeval f Q) (funext fun ⟨v, wed_100⟩ => ?_)
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff ⟨v.2, Nat.lt_succ_of_le wed_100⟩) (h v.1)
theorem truncate_action_congr {m : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z z' : Fin n → WittVector p S}
    (h : ∀ i, WittVector.truncate m (z i) = WittVector.truncate m (z' i)) (i : Fin n) :
    WittVector.truncate m (arithmeticAction_1 B z i) = WittVector.truncate m (arithmeticAction_1 B z' i) := by
  simp only [arithmeticAction_1, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, h]
end MultivariatePolynomial_2
