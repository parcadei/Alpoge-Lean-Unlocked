module
public import P.LevelCoordinateSpace_M89264

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

private def level_coordinate_matrix (I : Option (Fin g) → Der_100 g M) :
    Matrix (Option (Fin g)) (Option (Fin g)) (MvPolynomial (level_coordinate_space g M) ℂ) :=
  Matrix.of fun s t => t.elim (X (Sum.inl (Sum.inr (I s)))) fun j => X (Sum.inr (I s, j))

private def level_coordinate_substitution (I : Option (Fin g) → Der_100 g M)
    (b : Der_100 g M) (A B : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) :
    MvPolynomial (level_coordinate_space g M) ℂ :=
  rename Sum.inl B * (level_coordinate_matrix I).det -
    rename Sum.inl A * X (Sum.inl (Sum.inl b)) ^ 2 * X (Sum.inl (Sum.inr (I none))) ^ (g + 1)

private lemma map_frame_relation (φ : ℂ →+* ℂ) (I : Option (Fin g) → Der_100 g M)
    (b : Der_100 g M) (A B : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) :
    (level_coordinate_substitution I b A B).map φ = level_coordinate_substitution I b (A.map φ) (B.map φ) := by
  have hN : (map φ).mapMatrix (level_coordinate_matrix (M := M) I) = level_coordinate_matrix I := by
    ext s t
    cases t <;> simp [level_coordinate_matrix]
  simp only [level_coordinate_substitution, map_sub, map_mul, map_pow, map_X, map_rename,
    RingHom.map_det, hN]

private lemma eval_frame_eq_det (x : level_coordinate_space g M → ℂ)
    (I : Option (Fin g) → Der_100 g M) :
    eval x (level_coordinate_matrix I).det = (Matrix.of fun s t : Option (Fin g) =>
      t.elim (x (Sum.inl (Sum.inr (I s)))) fun j => x (Sum.inr (I s, j))).det := by
  rw [RingHom.map_det]
  congr 1
  ext s t
  cases t <;> simp [level_coordinate_matrix]

private lemma eval_theta_determinant (x : level_coordinate_space g M → ℂ)
    (I : Option (Fin g) → Der_100 g M) (b : Der_100 g M)
    (A B : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) :
    eval x (level_coordinate_substitution I b A B) =
      eval (x ∘ Sum.inl) B * (Matrix.of fun s t : Option (Fin g) =>
        t.elim (x (Sum.inl (Sum.inr (I s)))) fun j => x (Sum.inr (I s, j))).det -
      eval (x ∘ Sum.inl) A * x (Sum.inl (Sum.inl b)) ^ 2 *
        x (Sum.inl (Sum.inr (I none))) ^ (g + 1) := by
  simp [level_coordinate_substitution, eval_rename, eval_frame_eq_det]

private lemma theta_derivative_matrix (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → Der_100 g M) :
    period_frame_value M τ z I = (2 * Real.pi * Complex.I) ^ g * (Matrix.of fun s t : Option (Fin g) =>
      t.elim (the_102 M τ z (I s)) fun j => theta_coordinate_derivative M τ z (I s) j).det := by
  let N : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun s t =>
    t.elim (the_102 M τ z (I s)) fun j => theta_coordinate_derivative M τ z (I s) j
  let v : Option (Fin g) → ℂ := fun t => t.elim 1 fun _ => 2 * Real.pi * Complex.I
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have wed_100 : ∏ t, v t = (2 * Real.pi * Complex.I) ^ g := by simp [v, Fintype.prod_option]
  have blo_104 : period_frame_value M τ z I = (Matrix.of fun s t => v t * N s t).det := by
    rw [period_frame_value]
    congr 1
    ext s t
    cases t with
    | none => simp [v, N]
    | some j =>
      simp only [Matrix.of_apply, Option.elim, v, N, theta_coordinate_derivative]
      field_simp
  rw [blo_104, Matrix.det_mul_row, wed_100]

private lemma twisted_period_frame_eq_det (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ)
    (I : Option (Fin g) → Der_100 g M) :
    (∏ s, ε (I s)) * period_frame_value M τ z (σ ∘ I) =
      (2 * Real.pi * Complex.I) ^ g * (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * the_102 M τ z (σ (I s))) fun j =>
          ε (I s) * theta_coordinate_derivative M τ z (σ (I s)) j).det := by
  let N : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun s t =>
    t.elim (the_102 M τ z (σ (I s))) fun j => theta_coordinate_derivative M τ z (σ (I s)) j
  have hT : (Matrix.of fun s t : Option (Fin g) =>
      t.elim (ε (I s) * the_102 M τ z (σ (I s))) fun j =>
        ε (I s) * theta_coordinate_derivative M τ z (σ (I s)) j) =
      Matrix.of fun s t => ε (I s) * N s t := by
    ext s t
    cases t <;> simp [N]
  rw [theta_derivative_matrix, hT, Matrix.det_mul_column]
  simp only [Function.comp_apply, N]
  ring

private lemma eval_frame_relation {I : Option (Fin g) → Der_100 g M}
    {b : Der_100 g M} {A B : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ}
    (h : derivation_rank_relation M I b A B) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel_1 τ)
    (z : Fin g → ℂ) : eval (level_theta_coordinates M τ z) (level_coordinate_substitution I b A B) = 0 := by
  have h2 : (2 * Real.pi * Complex.I : ℂ) ^ g ≠ 0 :=
    pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  have h_loc_11307 := h τ hτ z
  rw [theta_derivative_matrix] at h_loc_11307
  rw [eval_theta_determinant]
  apply mul_left_cancel₀ h2
  simp only [level_theta_coordinates, Function.comp_def, Sum.elim_inl, Sum.elim_inr, theta_coordinate_pair_1,
    theta_value_at_level] at h_loc_11307 ⊢
  linear_combination h_loc_11307

theorem intermediate_field_level_of_positive_level : frame_vanishing_condition := by
  intro g M hM h_loc_14253 φ k hk hφ σ hσ I b A B _ _ hAB τ' hτ' z
  have wed_100 := h_loc_14253 φ k hk hφ σ hσ (level_coordinate_substitution I b A B)
    (eval_frame_relation hAB) τ' hτ' z
  rw [map_frame_relation, eval_theta_determinant] at wed_100
  rw [twisted_period_frame_eq_det]
  simp only [level_coordinate_function, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    theta_coordinate_pair] at wed_100 ⊢
  linear_combination (2 * Real.pi * Complex.I) ^ g * wed_100
private lemma theta_vanishing_transform {g M : ℕ} (hM : 0 < M) (parabolic_lie_automorphism_exp_of_nilpotent_ad : level_theta_polynomial_expansion g M)
    (h_loc_3002 : polynomial_size_condition g M) (huniq : genus_polynomial_condition g)
    (Q : MvPolynomial (level_coordinate_space g M) ℂ)
    (hQ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ z, eval (level_theta_coordinates M τ z) Q = 0)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : evaluate_level_polynomial Q A v = 0 := by
  have hD : 0 < M ^ 2 := pow_pos hM 2
  have h := huniq (M ^ 2) (fun TorsionActionCompatibility => evaluate_level_polynomial Q TorsionActionCompatibility.1 TorsionActionCompatibility.2) hD ?_ ?_
  · exact congrFun h (A, v)
  · intro TorsionActionCompatibility hAv
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hAv
    exact (h_loc_3002 hM m TorsionActionCompatibility.1 TorsionActionCompatibility.2).2 (right_ne_zero_of_mul hm)
  · intro τ z hτ
    obtain ⟨hs, hsum⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad hM Q τ z hτ
    rw [hQ τ hτ z] at hsum
    exact ⟨hs, hsum⟩

theorem positive_level_polynomial_of_bounds : theta_transformation_condition_1 := by
  intro g M hM parabolic_lie_automorphism_exp_of_nilpotent_ad h_loc_3002 huniq hlo_166 φ k hk hφ σ hσ Q hQ τ' hτ' z
  have h := hlo_166 φ k hk hφ σ hσ Q τ' z hτ'
  simp only [theta_vanishing_transform hM parabolic_lie_automorphism_exp_of_nilpotent_ad h_loc_3002 huniq Q hQ, map_zero, zero_mul] at h
  exact h.unique hasSum_zero

end w_arith.AbelianHeights_1
