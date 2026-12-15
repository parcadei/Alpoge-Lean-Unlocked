import P.RadicalMapMaximalIdealOfReducedFibers_M20961

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField

private lemma valuation_cover_diagonal_ne_zero (hD : absolute_value_comparison_1) {F ι : Type} [Field F] {n : ℕ}
    (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (i : Fin n) : (valuation_cover_of_finite_data M τ).2 i i ≠ 0 := by
  unfold valuation_cover_of_finite_data
  split_ifs with h
  · obtain ⟨Y, B, h_loc_22259⟩ := hD F ι n M τ h
    have hs : matrix_factorization_condition M τ (Classical.epsilon fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
        matrix_factorization_condition M τ p.1 p.2).1 (Classical.epsilon fun p : Matrix ι (Fin n) F ×
        Matrix (Fin n) (Fin n) F => matrix_factorization_condition M τ p.1 p.2).2 :=
      Classical.epsilon_spec (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
        matrix_factorization_condition M τ p.1 p.2) ⟨(Y, B), h_loc_22259⟩
    intro h0
    have hi := hs.2.2.1 i
    rw [h0, zero_mul] at hi
    exact h i.succ hi.symm
  · simp

private lemma bool_scalar_ne_zero {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : NumberFieldBoundParameters F s r)
    (b : Bool) : d.bool_scalar b ≠ 0 := by
  have eval_weighted_homogeneous_smul_1 : d.eval_weighted_homogeneous_scale ≠ 0 := (Nat.ceil_pos.mpr (Real.exp_pos _)).ne'
  cases b <;> simp [NumberFieldBoundParameters.bool_scalar, eval_weighted_homogeneous_smul_1]

theorem polynomial_matrix_estimate : arithmetic_polynomial_height_condition := by
  intro hD F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_loc_14065, -, -, -, -, hK, -⟩ := hP
  refine ⟨fun l => h_loc_14065.ne_zero l, fun a => ⟨(hK.1 a).1, bool_scalar_ne_zero d a⟩, fun j => ⟨?_, ?_⟩⟩
  · exact hC.2.2.1 j
  · intro f i
    exact valuation_cover_diagonal_ne_zero hD _ _ i

end w_arith.FixedDegree_1
