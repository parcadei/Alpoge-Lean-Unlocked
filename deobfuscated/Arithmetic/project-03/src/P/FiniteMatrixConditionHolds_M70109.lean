module
public import P.PairedThetaEvaluationApproximation_M06785

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g : ℕ}

private def triangular_coordinate (p : upper_triangular_indices g) : ℂ := if p.1.1 = p.1.2 then 1 / 2 else 1

private def upper_entry (p : upper_triangular_indices g) (X : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  triangular_coordinate p * X p.1.1 p.1.2

private lemma sum_upper_entries_smul_basis {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    ∑ p : upper_triangular_indices g, upper_entry p X • upper_triangular_basis_matrix p = X := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : upper_triangular_indices g)]
  · simp only [Matrix.smul_apply, upper_triangular_basis_matrix, Matrix.add_apply, Matrix.single_apply,
      upper_entry, triangular_coordinate, smul_eq_mul]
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

private lemma norm_upper_basis_le_one (p : upper_triangular_indices g) : ‖triangular_coordinate p‖ ≤ 1 := by
  unfold triangular_coordinate
  split_ifs <;> norm_num

private lemma norm_upper_entries_lt {X : Matrix (Fin g) (Fin g) ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i j, ‖X i j‖ < ε) : ‖fun p : upper_triangular_indices g => upper_entry p X‖ < ε := by
  rw [pi_norm_lt_iff hε]
  intro p
  unfold upper_entry
  rw [norm_mul]
  calc ‖triangular_coordinate p‖ * ‖X p.1.1 p.1.2‖ ≤ 1 * ‖X p.1.1 p.1.2‖ := by
        gcongr
        exact norm_upper_basis_le_one p
    _ < ε := by rw [one_mul]; exact h _ _

private lemma deformation_upper_sub {τ τ'' : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (h_loc_20515 : τ''.IsSymm) : upper_triangular_deformation τ (fun p => upper_entry p (τ'' - τ)) = τ'' := by
  unfold upper_triangular_deformation
  rw [sum_upper_entries_smul_basis (h_loc_20515.sub hτ)]
  abel

theorem finite_matrix_condition_holds : finite_matrix_condition_31 := by
  intro h_loc_5635 h_arg_6247 h_arg_5368 g
  obtain ⟨M₁, hM₁, h_arg_12937⟩ := h_loc_5635 g
  obtain ⟨M₂, hM₂, h_arg_5458⟩ := h_arg_5368 g
  refine ⟨4 * M₁ * M₂, Nat.mul_pos (Nat.mul_pos (by norm_num) hM₁) hM₂,
    fun M hM hdvd τ z₀ hτ hz₀ U hU => ?_⟩
  have h1 : M₁ ∣ M := dvd_trans ⟨4 * M₂, by ring⟩ hdvd
  have h2 : M₂ ∣ M := dvd_trans (Dvd.intro_left _ rfl) hdvd
  have h4 : 4 ∣ M := dvd_trans ⟨M₁ * M₂, by ring⟩ hdvd
  obtain ⟨T, hT, h_ne_zero_192⟩ := h_arg_6247 g M hM h4 τ hτ
  obtain ⟨c, hc⟩ := hz₀
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨O₂, h_loc_12713, to_homogeneous_elimination_data⟩ := h_arg_5458 M hM h2 τ z₀ hτ ⟨c, hc⟩ ε hε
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
  obtain ⟨τ', hτ', z, s, r, rfl⟩ := h_arg_12937 M hM h1 x h_loc_21712 ⟨T, hT, h_arg_13574.1⟩ ⟨c, h_arg_13574.2⟩
  obtain ⟨τ'', z', s', r', h_loc_20515, heq, h_arg_5293, h_lt_767, h_lt_263, hrε⟩ := to_homogeneous_elimination_data τ' z s r hτ' h_arg_577
  refine ⟨(fun p => upper_entry p (τ'' - τ), z', s', r'), hball ?_, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, Prod.dist_eq,
      max_lt_iff, dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, sub_zero]
    refine ⟨norm_upper_entries_lt hε fun i j => ?_, (pi_norm_lt_iff hε).2 fun j => ?_, h_lt_263, hrε⟩
    · simpa only [Matrix.sub_apply] using h_arg_5293 i j
    · simpa only [Pi.sub_apply] using h_lt_767 j
  · show paired_theta_evaluation M (upper_triangular_deformation τ _) z' s' r' = _
    rw [deformation_upper_sub hτ.1 h_loc_20515.1]
    exact heq

end w_arith.AbelianHeights_1
