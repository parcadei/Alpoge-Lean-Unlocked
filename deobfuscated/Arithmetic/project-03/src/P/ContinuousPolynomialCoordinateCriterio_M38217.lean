module

public import P.UniformCoordinateCondition_M46431

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial RealPolynomialCoordinates

variable {g : ℕ}

private def upper_triangular_coordinate (p : upper_triangular_indices g) : ℂ := if p.1.1 = p.1.2 then 1 / 2 else 1

private def symmetric_matrix_coordinate (p : upper_triangular_indices g) (X : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  upper_triangular_coordinate p * X p.1.1 p.1.2

private lemma symmetric_matrix_basis_expansion {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    ∑ p : upper_triangular_indices g, symmetric_matrix_coordinate p X • upper_triangular_basis_matrix p = X := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : upper_triangular_indices g)]
  · simp only [Matrix.smul_apply, upper_triangular_basis_matrix, Matrix.add_apply, Matrix.single_apply,
      symmetric_matrix_coordinate, upper_triangular_coordinate, smul_eq_mul]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [min_eq_left h.le, max_eq_right h.le, h.ne, h.ne']
    · simp; ring
    · simp [min_eq_right h.le, max_eq_left h.le, h.ne, h.ne', hX.apply a b]
  · rintro ⟨⟨j, k⟩, hjk⟩ _ eva_108
    simp only [Matrix.smul_apply, upper_triangular_basis_matrix, Matrix.add_apply, Matrix.single_apply,
      smul_eq_mul]
    have h1 : ¬ (j = a ∧ k = b) := by
      rintro ⟨rfl, rfl⟩; exact eva_108 (Subtype.ext (by simp [min_eq_left hjk, max_eq_right hjk]))
    have h2 : ¬ (k = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩; exact eva_108 (Subtype.ext (by simp [min_eq_right hjk, max_eq_left hjk]))
    simp [h1, h2]
  · simp

private lemma upper_basis_norm_le_one (p : upper_triangular_indices g) : ‖upper_triangular_coordinate p‖ ≤ 1 := by
  unfold upper_triangular_coordinate
  split_ifs <;> norm_num

private lemma upper_coordinates_norm_lt {X : Matrix (Fin g) (Fin g) ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i j, ‖X i j‖ < ε) : ‖fun p : upper_triangular_indices g => symmetric_matrix_coordinate p X‖ < ε := by
  rw [pi_norm_lt_iff hε]
  intro p
  unfold symmetric_matrix_coordinate
  rw [norm_mul]
  calc ‖upper_triangular_coordinate p‖ * ‖X p.1.1 p.1.2‖ ≤ 1 * ‖X p.1.1 p.1.2‖ := by
        gcongr
        exact upper_basis_norm_le_one p
    _ < ε := by rw [one_mul]; exact h _ _

private lemma upper_deformation_sub_eq {τ τ'' : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (h_loc_20515 : τ''.IsSymm) : upper_triangular_deformation τ (fun p => symmetric_matrix_coordinate p (τ'' - τ)) = τ'' := by
  unfold upper_triangular_deformation
  rw [symmetric_matrix_basis_expansion (h_loc_20515.sub hτ)]
  abel

theorem continuous_polynomial_coordinate_criterion : polynomial_continuity_condition := by
  intro h_arg_6247 g M hM h4 h_arg_12937 h_arg_5458 τ z₀ hτ hz₀ U hU
  obtain ⟨T, hT, h_ne_zero_192⟩ := h_arg_6247 g M hM h4 τ hτ
  obtain ⟨c, hc⟩ := hz₀
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨O₂, h_loc_12713, to_homogeneous_elimination_data⟩ := h_arg_5458 τ z₀ hτ ⟨c, hc⟩ ε hε
  let O₁ : Set (Der_100 g M ⊕ Der_100 g M → ℂ) :=
    {x | eval (fun c => x (Sum.inl c)) (rank_condition_polynomial_1 T) ≠ 0} ∩ {x | x (Sum.inr c) ≠ 0}
  have h_loc_11790 : IsOpen O₁ := by
    refine IsOpen.inter (isOpen_ne_fun ?_ continuous_const)
      (isOpen_ne_fun (continuous_apply _) continuous_const)
    exact (MvPolynomial.continuous_eval (rank_condition_polynomial_1 T)).comp
      (continuous_pi fun c => continuous_apply _)
  have hp₀ : theta_coordinate_pair_1 M τ z₀ ∈ O₁ := ⟨h_ne_zero_192, hc⟩
  refine ⟨O₁ ∩ O₂, Filter.inter_mem (h_loc_11790.mem_nhds hp₀) h_loc_12713, ?_⟩
  rintro x ⟨h_loc_21712, h_arg_13574, h_arg_577⟩
  obtain ⟨τ', hτ', z, s, r, rfl⟩ := h_arg_12937 x h_loc_21712 ⟨T, hT, h_arg_13574.1⟩ ⟨c, h_arg_13574.2⟩
  obtain ⟨τ'', z', s', r', h_loc_20515, heq, h_arg_5293, h_lt_767, h_lt_263, hrε⟩ := to_homogeneous_elimination_data τ' z s r hτ' h_arg_577
  refine ⟨(fun p => symmetric_matrix_coordinate p (τ'' - τ), z', s', r'), hball ?_, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, Prod.dist_eq,
      max_lt_iff, dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, sub_zero]
    refine ⟨upper_coordinates_norm_lt hε fun i j => ?_, (pi_norm_lt_iff hε).2 fun j => ?_, h_lt_263, hrε⟩
    · simpa only [Matrix.sub_apply] using h_arg_5293 i j
    · simpa only [Pi.sub_apply] using h_lt_767 j
  · change paired_theta_evaluation M (upper_triangular_deformation τ _) z' s' r' = _
    rw [upper_deformation_sub_eq hτ.1 h_loc_20515.1]
    exact heq

end w_arith.AbelianHeights_1
