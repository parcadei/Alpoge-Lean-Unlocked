module
public import P.ThetaFourierAverage_M18663
public import P.NormThetaTermAtZero_M62836
public import P.ThetaValueEqZeroShift_M24649
public import P.NormDetProductLe_M60663
public import P.DistLeOfApproximatesLinear_M35967
public import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private lemma weighted_degree_pair (a b : Fin g) (u : Fin g → ℝ) :
    weighted_degree_1 {a, b} u = (u a : ℂ) * u b := by
  simp only [weighted_degree_1, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton]

theorem exp_le_norm_derivation_divergence (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 0 < M → uniform_parameter_and_period_bounds g c M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_bound_1 c τ →
        C * Real.exp (-K * period_matrix_bound τ / M ^ 2) ≤ ‖derivation_divergence M τ‖ := by
  classical
  obtain ⟨v, wed_100, hA⟩ := w_arith.AnalyticHypotheses.exists_quadratic_eval_det_ne_zero g
  obtain ⟨A, h_arg_14139⟩ : ∃ A : Matrix (Option (upper_triangular_indices g)) (Option (upper_triangular_indices g)) ℂ,
      A = Matrix.of fun s t => t.elim (1 : ℂ) fun p => (v s p.1.1 : ℂ) * v s p.1.2 := ⟨_, rfl⟩
  rw [← h_arg_14139] at hA
  have hA1 : ∀ s t, ‖A s t‖ ≤ 1 := by
    intro s t
    have hv1 : ∀ j, ‖(v s j : ℂ)‖ ≤ 1 := fun j => by
      rw [Complex.norm_intCast]
      exact_mod_cast wed_100 s j
    cases t with
    | none => simp [h_arg_14139]
    | some p =>
      rw [h_arg_14139, Matrix.of_apply, Option.elim_some, norm_mul]
      exact (mul_le_mul (hv1 _) (hv1 _) (norm_nonneg _) zero_le_one).trans (mul_one 1).le
  have h_ne_zero_323 : 1 ≤ ‖A.det‖ := by
    obtain ⟨Z, int_109⟩ : ∃ Z : Matrix (Option (upper_triangular_indices g)) (Option (upper_triangular_indices g)) ℤ,
        Z = Matrix.of fun s t => t.elim (1 : ℤ) fun p => v s p.1.1 * v s p.1.2 := ⟨_, rfl⟩
    have h_le_1240 : A.det = (Z.det : ℂ) := by
      rw [Int.cast_det]
      congr 1
      ext s t
      cases t <;> simp [h_arg_14139, int_109]
    have h_diff : Z.det ≠ 0 := fun h => hA (by rw [h_le_1240, h, Int.cast_zero])
    rw [h_le_1240, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs h_diff
  set δ : ℝ := 1 / matrix_size_bound_5 g with h_arg_13908
  have hδ : 0 < δ := by
    have := two_le_matrix_size_bound g
    positivity
  have h_ne_zero_893 : ∀ B : Matrix (Option (upper_triangular_indices g)) (Option (upper_triangular_indices g)) ℂ,
      (∀ i j, ‖B i j - A i j‖ ≤ δ) → ‖A.det‖ / 2 ≤ ‖B.det‖ := by
    intro B hB
    refine w_arith.AnalyticHypotheses.determinant_perturbation_bound A B hA1 h_ne_zero_323 fun i j => ?_
    have h := hB i j
    rw [h_arg_13908, matrix_size_bound_5, ← card_optional_triangular_indices] at h
    push_cast at h ⊢
    exact h
  obtain ⟨K₀, hK₀, h_arg_1354⟩ := exists_theta_term_lower_bound g hc
  refine ⟨Fintype.card (Option (upper_triangular_indices g)) * K₀, by positivity, fun M h_lt_1269 hG => ?_⟩
  have hM₁ := (hG g le_rfl).1
  have h_le_7933 : 1 ≤ M := h_lt_1269
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast h_le_7933
  have h_loc_10337 : (M : ℂ) ≠ 0 := by exact_mod_cast h_lt_1269.ne'
  obtain ⟨w, hw⟩ : ∃ w : Option (upper_triangular_indices g) → Multiset (Fin g),
      w = fun t => t.elim 0 fun p => {p.1.1, p.1.2} := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Option (upper_triangular_indices g) → ℂ,
      d = fun t => t.elim 1 fun _ => ((M : ℂ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have has_matrix_derivative_at_ratio : ∀ t, d t ≠ 0 := by
    intro t
    cases t <;> simp [hd, h_loc_10337]
  have hnd : ∀ t, ‖d t‖ = t.elim 1 fun _ => ((M : ℝ) ^ 2)⁻¹ := by
    intro t
    cases t <;> simp [hd]
  have hmw : ∀ s t, weighted_degree_1 (w t) (fun j => (v s j : ℝ) / M) = A s t * d t := by
    intro s t
    cases t with
    | none => simp [hw, hd, h_arg_14139, weighted_degree_1]
    | some p =>
      simp only [hw, hd, h_arg_14139, Option.elim, weighted_degree_pair, Matrix.of_apply]
      push_cast
      ring
  have hcard : ∀ t, (w t).card ≤ 2 := by
    intro t
    cases t <;> simp [hw]
  choose l hl h_le_3392 using fun s : Option (upper_triangular_indices g) =>
    w_arith.AbelianHeights_1.theta_eq_linear_combination h_lt_1269 (v s)
  have h_ne_zero_1198 : 0 < ‖A.det‖ := norm_pos_iff.mpr hA
  refine ⟨‖A.det‖ / 2 * ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (upper_triangular_indices g), by positivity,
    fun τ hτ => ?_⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Option (upper_triangular_indices g) → ℂ,
      θ = fun s => theta_series_lattice_term τ 0 fun j => (v s j : ℝ) / M := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Option (upper_triangular_indices g)) (Option (upper_triangular_indices g)) ℂ,
      P = Matrix.of fun s t => theta_derivative_term_1 (w t) M τ (fun j => (v s j : ℝ) / M) 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Option (upper_triangular_indices g)) (Option (upper_triangular_indices g)) ℂ,
      B = Matrix.of fun s t => P s t / (θ s * d t) := ⟨_, rfl⟩
  have h_ne_zero_1249 : ∀ s, θ s ≠ 0 := fun s => by
    rw [hθ]
    exact Complex.exp_ne_zero _
  have hBA : ∀ s t, ‖B s t - A s t‖ ≤ δ := by
    intro s t
    have h := hM₁ τ hτ (v s) (wed_100 s) (w t) (hcard t)
    rw [hmw] at h
    have he : B s t - A s t = (P s t - A s t * d t * θ s) / (θ s * d t) := by
      rw [hB, Matrix.of_apply]
      field_simp [h_ne_zero_1249 s, has_matrix_derivative_at_ratio t]
    have h_loc_7233 : δ / (M : ℝ) ^ 2 ≤ δ * ‖d t‖ := by
      rw [hnd]
      cases t with
      | none =>
        simpa using div_le_self hδ.le (one_le_pow₀ hMr)
      | some p => simp [div_eq_mul_inv]
    have hpos : 0 < ‖θ s‖ * ‖d t‖ := mul_pos (norm_pos_iff.mpr (h_ne_zero_1249 s)) (norm_pos_iff.mpr (has_matrix_derivative_at_ratio t))
    rw [he, norm_div, norm_mul, div_le_iff₀ hpos]
    calc ‖P s t - A s t * d t * θ s‖ ≤ δ / (M : ℝ) ^ 2 * ‖θ s‖ := by
          rw [hP, Matrix.of_apply, hθ]
          exact h
      _ ≤ δ * ‖d t‖ * ‖θ s‖ := mul_le_mul_of_nonneg_right h_loc_7233 (norm_nonneg _)
      _ = δ * (‖θ s‖ * ‖d t‖) := by ring
  have dif_105 : P.det = (∏ s, θ s) * ((∏ t, d t) * B.det) := by
    have e1 : P = Matrix.of fun s t => θ s * (Matrix.of fun s t => d t * B s t) s t := by
      ext s t
      rw [Matrix.of_apply, Matrix.of_apply, hB, Matrix.of_apply]
      field_simp [h_ne_zero_1249 s, has_matrix_derivative_at_ratio t]
    rw [e1, Matrix.det_mul_column, Matrix.det_mul_row]
  have hD : ∏ t, ‖d t‖ = ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (upper_triangular_indices g) := by
    rw [Fintype.prod_option]
    simp [hnd]
  have hE : Real.exp (-(Fintype.card (Option (upper_triangular_indices g)) * K₀) * period_matrix_bound τ / M ^ 2) ≤
      ∏ s, ‖θ s‖ := by
    calc Real.exp (-(Fintype.card (Option (upper_triangular_indices g)) * K₀) * period_matrix_bound τ / M ^ 2)
        = ∏ _s : Option (upper_triangular_indices g), Real.exp (-K₀ * period_matrix_bound τ / M ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
          ring_nf
      _ ≤ ∏ s, ‖θ s‖ := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun s _ => by
          rw [hθ]
          exact h_arg_1354 M τ hτ (v s) (wed_100 s)
  have hPl : P = Matrix.of fun s t => ∑ c, l s c *
      t.elim (theta_value_at_level M τ c) fun p => period_upper_entry M τ c p := by
    ext s t
    rw [hP, Matrix.of_apply, Matrix.of_apply, h_le_3392 s (w t) τ hτ.1 0]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    cases t with
    | none =>
      rw [hw]
      exact (theta_value_eq_zero_shift M τ 0 c).symm
    | some p =>
      rw [hw]
      exact (period_upper_entry_eq_theta_partial M hτ.1 c p).symm
  have height_linear_forms_le : ‖P.det‖ ≤ ‖derivation_divergence M τ‖ := by
    rw [hPl]
    exact w_arith.AnalyticHypotheses.norm_det_product_le l hl fun c t => t.elim (theta_value_at_level M τ c) fun p =>
      period_upper_entry M τ c p
  refine le_trans ?_ height_linear_forms_le
  rw [dif_105, norm_mul, norm_mul, norm_prod, norm_prod, hD]
  calc ‖A.det‖ / 2 * ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (upper_triangular_indices g) *
        Real.exp (-(Fintype.card (Option (upper_triangular_indices g)) * K₀) * period_matrix_bound τ / M ^ 2)
      = Real.exp (-(Fintype.card (Option (upper_triangular_indices g)) * K₀) * period_matrix_bound τ / M ^ 2) *
          (((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (upper_triangular_indices g) * (‖A.det‖ / 2)) := by ring
    _ ≤ (∏ s, ‖θ s‖) * (((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (upper_triangular_indices g) * ‖B.det‖) :=
        mul_le_mul hE (mul_le_mul_of_nonneg_left (h_ne_zero_893 B hBA) (by positivity)) (by positivity)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)

theorem derivation_divergence_lower_bound (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (M₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, M₀ ≤ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_bound_1 c τ →
        C * Real.exp (-K * period_matrix_bound τ / M ^ 2) ≤ ‖derivation_divergence M τ‖ := by
  obtain ⟨K, hK, hKM⟩ := exp_le_norm_derivation_divergence g hc
  obtain ⟨M₀, h_loc_3537⟩ := eventually_matrix_finset_condition g hc
  exact ⟨max M₀ 1, K, hK, fun M hM =>
    hKM M (le_trans (le_max_right _ _) hM) (h_loc_3537 M (le_trans (le_max_left _ _) hM))⟩

end w_arith.AbelianHeights_1
