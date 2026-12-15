module
public import P.MatrixSubstitution_M39432

@[expose] public section

noncomputable section

namespace w_arith.witt_homogeneous_certificate.operator_compatibility

open MvPolynomial Matrix

private lemma exists_ne_zero_of_trivial_common_zeros {ι K : Type} [Field K] {q : ℕ} (f : ι → MvPolynomial (Fin (q + 1)) K)
    (hz : ∀ t : Fin (q + 1) → AlgebraicClosure K, (∀ a, aeval t (f a) = 0) → t = 0) : ∃ a, f a ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := congrFun (hz (fun _ => 1) (fun a => by simp [h a])) 0
  simp at h1

private lemma exists_nonzero_multihomogeneous_eval {K : Type} [Field K] [Infinite K] {q : ℕ} {p : MvPolynomial (Fin (q + 1)) K}
    (hp : p ≠ 0) : ∃ v : Fin (q + 1) → K, eval v p ≠ 0 ∧ v 0 ≠ 0 := by
  have hX : p * X 0 ≠ 0 := mul_ne_zero hp (X_ne_zero 0)
  by_contra h
  push Not at h
  refine hX (MvPolynomial.funext fun v => ?_)
  rw [map_mul, eval_X, map_zero]
  by_cases wed_100 : eval v p = 0
  · rw [wed_100, zero_mul]
  · rw [h v wed_100, mul_zero]

private def coordinate_matrix_1 {K : Type} [Field K] {q : ℕ} (v : Fin (q + 1) → K) :
    Matrix (Fin (q + 1)) (Fin (q + 1)) K :=
  fun i j => if j = 0 then v i else if i = j then 1 else 0

private lemma det_column_replacement {K : Type} [Field K] {q : ℕ} (v : Fin (q + 1) → K) :
    (coordinate_matrix_1 v).det = v 0 := by
  rw [Matrix.det_of_isLowerTriangular]
  · rw [Fin.prod_univ_succ]
    simp [coordinate_matrix_1, Fin.succ_ne_zero]
  · intro i j hij
    rw [OrderDual.toDual_lt_toDual] at hij
    have hj : j ≠ 0 := ((Fin.zero_le i).trans_lt hij).ne'
    simp [coordinate_matrix_1, hj, hij.ne]

theorem polynomial_transformation_condition_holds : polynomial_coefficient_hypothesis := by
  intro hL q m N h_monic_17 ι K _ _ _ f hf hz g hg
  obtain ⟨a₀, ha₀⟩ := exists_ne_zero_of_trivial_common_zeros f hz
  obtain ⟨v, hc, height_cons_one_le_sum⟩ := exists_nonzero_multihomogeneous_eval ha₀
  set A := coordinate_matrix_1 v with h_arg_14139
  set c := eval v (f a₀) with h_arg_12545
  have hA : IsUnit A.det := by rw [det_column_replacement]; exact height_cons_one_le_sum.isUnit
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  set f' : ι → MvPolynomial (Fin (q + 1)) K := fun b => C c⁻¹ * matrix_substitution_1 A (f b) with h_arg_13360
  have hf' : ∀ b, (f' b).IsHomogeneous m := fun b =>
    ((hL K (q + 1) A A (f b)).2.2.1 m (hf b)).C_mul c⁻¹
  have hz' : ∀ t : Fin (q + 1) → AlgebraicClosure K, (∀ b, aeval t (f' b) = 0) → t = 0 := by
    intro t ht
    have hs : ∀ b, aeval (A.map (algebraMap K (AlgebraicClosure K)) *ᵥ t) (f b) = 0 := by
      intro b
      have h1 := ht b
      rw [h_arg_13360, map_mul, aeval_C, (hL K (q + 1) A A (f b)).2.2.2.1 (AlgebraicClosure K) t] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · simp [hc] at h
      · have exists_ad_nilpotent_eigenvector_of_row_pairings : A.map (algebraMap K (AlgebraicClosure K)) *ᵥ t =
            fun i => ∑ j, algebraMap K (AlgebraicClosure K) (A i j) * t j :=
          funext fun i => by simp [Matrix.mulVec, dotProduct]
        rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
        exact h
    have h0 := hz _ hs
    calc t = (A⁻¹ * A).map (algebraMap K (AlgebraicClosure K)) *ᵥ t := by
          rw [hBA, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
      _ = (A⁻¹).map (algebraMap K (AlgebraicClosure K)) *ᵥ (A.map (algebraMap K (AlgebraicClosure K)) *ᵥ t) := by
          rw [Matrix.map_mul, Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hmonic : ∃ b, (f' b).coeff (Finsupp.single 0 m) = 1 := by
    refine ⟨a₀, ?_⟩
    have h1 := (hL K (q + 1) A A (f a₀)).2.2.2.2 m (Nat.succ_pos q) (hf a₀)
    rw [Fin.zero_eta] at h1
    have hcol : (fun i => A i 0) = v := funext fun i => by simp [h_arg_14139, coordinate_matrix_1]
    rw [h_arg_13360, coeff_C_mul, h1, hcol, ← h_arg_12545, inv_mul_cancel₀ hc]
  have hg' := h_monic_17 ι K f' hf' hz' hmonic (matrix_substitution_1 A g) ((hL K (q + 1) A A g).2.2.1 N hg)
  have key : matrix_substitution_1 A⁻¹ (matrix_substitution_1 A g) = g := by
    rw [(hL K (q + 1) A A⁻¹ g).1, hAB, (hL K (q + 1) 1 1 g).2.1]
  rw [← key]
  have h1 := Ideal.mem_map_of_mem (matrix_substitution_1 A⁻¹) hg'
  rw [Ideal.map_span] at h1
  refine (Ideal.span_le.mpr ?_) h1
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  have hC : matrix_substitution_1 A⁻¹ (C c⁻¹) = C c⁻¹ := by simp [matrix_substitution_1]
  rw [h_arg_13360, map_mul, hC, (hL K (q + 1) A A⁻¹ (f b)).1, hAB, (hL K (q + 1) 1 1 (f b)).2.1]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨b, rfl⟩)

end w_arith.witt_homogeneous_certificate.operator_compatibility
