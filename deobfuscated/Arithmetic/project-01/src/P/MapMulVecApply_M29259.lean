module
public import P.AffineRatioCover_M61271

@[expose] public section

noncomputable section

namespace w_arith.number_field_absolute_value_condition_33

open MvPolynomial Matrix

private theorem map_mul_vec_apply {k σ μ ι : Type} [Field k] [Fintype ι]
    (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) (B : Matrix μ ι (MvPolynomial σ k))
    (x : ι → MvPolynomial σ k) (m : μ) : (B.map φ *ᵥ fun i => φ (x i)) m = φ ((B *ᵥ x) m) := by
  simp [Matrix.mulVec, dotProduct, map_sum]

theorem polynomial_matrix_degree_bound_2.polynomial_condition_of_map {k σ μ ι : Type} [Field k] [Fintype ι] {A : Matrix μ ι (MvPolynomial σ k)} {β : ℕ}
    (ψ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) (hψ : ∀ Q, (ψ Q).totalDegree = Q.totalDegree)
    (h : polynomial_matrix_degree_bound_2 (A.map ψ) β) : polynomial_matrix_degree_bound_2 A β := by
  have hsymm : ∀ Q, (ψ.symm Q).totalDegree = Q.totalDegree := fun Q => by
    simpa using (hψ (ψ.symm Q)).symm
  have hlo_120 : (A.map ψ).map ψ.symm = A := by
    ext i j
    simp
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x hx => ?_, fun x e he => ?_⟩
  · have hx' : A.map ψ *ᵥ (fun i => ψ (x i)) = 0 := by
      funext m
      rw [map_mul_vec_apply, hx]
      simp
    have positive_matrix_family_data : ∀ v ∈ Submodule.span (MvPolynomial σ k)
        {v | A.map ψ *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β},
        (fun i => ψ.symm (v i)) ∈
          Submodule.span (MvPolynomial σ k) {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β} := by
      intro v wed_100
      induction wed_100 using Submodule.span_induction with
      | mem v wed_100 =>
        obtain ⟨hv1, polynomial_span_condition_holds⟩ := wed_100
        apply Submodule.subset_span
        refine ⟨?_, fun i => (hsymm _).trans_le (polynomial_span_condition_holds i)⟩
        funext m
        rw [← hlo_120, map_mul_vec_apply, hv1]
        simp
      | zero =>
        convert Submodule.zero_mem _ using 1
        funext i
        simp
      | add v w _ _ wed_100 hw =>
        convert Submodule.add_mem _ wed_100 hw using 1
        funext i
        simp
      | smul a v _ wed_100 =>
        convert Submodule.smul_mem _ (ψ.symm a) wed_100 using 1
        funext i
        simp
    simpa using positive_matrix_family_data _ (h1 _ hx')
  · have lie_bracket_eq_zero_of_ne : ∀ m, ((A.map ψ *ᵥ fun i => ψ (x i)) m).totalDegree ≤ e := by
      intro m
      rw [map_mul_vec_apply, hψ]
      exact he m
    obtain ⟨x', h_loc_19464, h_arg_3009⟩ := h2 _ e lie_bracket_eq_zero_of_ne
    refine ⟨fun i => ψ.symm (x' i), ?_, fun i => (hsymm _).trans_le (h_arg_3009 i)⟩
    funext m
    conv_lhs => rw [← hlo_120]
    rw [map_mul_vec_apply, h_loc_19464, map_mul_vec_apply]
    simp

end w_arith.number_field_absolute_value_condition_33
