module
public import P.AevalScaledAlgebraMapOfHomogeneous_M28587
public import P.CardBinaryRankConditions_M15273
public import P.DistLeOfApproximatesLinear_M35967
public import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private theorem matrix_size_bound_le (i : Fin g) :
    (1 : ℝ) / matrix_size_bound_5 g ≤
      1 / (2 * (Fintype.card (Fin g)).factorial * Fintype.card (Fin g) * 2 ^ Fintype.card (Fin g)) := by
  have hg : 0 < g := i.pos
  have hn : g ≤ frame_dimension_bound g + 1 := by
    unfold frame_dimension_bound
    have : 2 * g ≤ g * (g + 1) := by nlinarith
    omega
  have hle : 2 * g.factorial * g * 2 ^ g ≤ matrix_size_bound_5 g := by
    unfold matrix_size_bound_5
    gcongr
  rw [Fintype.card_fin]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast hle

theorem theta_matrix_norm_lower_bound (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 0 < M → uniform_parameter_and_period_bounds g c M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_bound_1 c τ →
        C * Real.exp (-K * period_matrix_bound τ / M ^ 2) ≤ ‖theta_matrix_value M τ‖ := by
  classical
  obtain ⟨K₀, hK₀, h_arg_1354⟩ := exists_theta_term_lower_bound g hc
  refine ⟨g * K₀, by positivity, fun M h_lt_1269 hA => ?_⟩
  have hM₁ := (hA g le_rfl).1
  have hδ : (0 : ℝ) ≤ 1 / matrix_size_bound_5 g := by positivity
  have h_le_7933 : 1 ≤ M := h_lt_1269
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast h_le_7933
  have h_loc_10337 : (M : ℂ) ≠ 0 := by exact_mod_cast h_lt_1269.ne'
  obtain ⟨v, wed_100⟩ : ∃ v : Fin g → Fin g → ℤ, v = fun i => Pi.single i 1 := ⟨_, rfl⟩
  have hv1 : ∀ i j, |v i j| ≤ 1 := by
    intro i j
    simp only [wed_100, Pi.single_apply]
    split_ifs <;> simp
  have hmw : ∀ i j, weighted_degree_1 {j} (fun k => (v i k : ℝ) / M) =
      (1 : Matrix (Fin g) (Fin g) ℂ) i j * (M : ℂ)⁻¹ := by
    intro i j
    rw [wed_100]
    by_cases h : i = j
    · subst h
      simp [weighted_degree_1]
    · simp [weighted_degree_1, Matrix.one_apply_ne h, Pi.single_apply, Ne.symm h]
  choose l hl h_le_3392 using fun i : Fin g => theta_eq_linear_combination h_lt_1269 (v i)
  refine ⟨1 / 2 * ((M : ℝ)⁻¹) ^ g, by positivity, fun τ hτ => ?_⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin g → ℂ, θ = fun i => theta_series_lattice_term τ 0 fun k => (v i k : ℝ) / M := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin g) (Fin g) ℂ,
      P = Matrix.of fun i j => theta_derivative_term_1 {j} M τ (fun k => (v i k : ℝ) / M) 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin g) (Fin g) ℂ,
      B = Matrix.of fun i j => P i j / (θ i * (M : ℂ)⁻¹) := ⟨_, rfl⟩
  have h_ne_zero_1249 : ∀ i, θ i ≠ 0 := fun i => by
    rw [hθ]
    exact Complex.exp_ne_zero _
  have has_matrix_derivative_at_ratio : (M : ℂ)⁻¹ ≠ 0 := inv_ne_zero h_loc_10337
  have hBA : ∀ i j, ‖B i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j‖ ≤ 1 / matrix_size_bound_5 g := by
    intro i j
    have h := hM₁ τ hτ (v i) (hv1 i) {j} (by simp)
    rw [hmw] at h
    have he : B i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j =
        (P i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j * (M : ℂ)⁻¹ * θ i) / (θ i * (M : ℂ)⁻¹) := by
      rw [hB, Matrix.of_apply]
      field_simp [h_ne_zero_1249 i, has_matrix_derivative_at_ratio]
    have h_loc_7233 : 1 / matrix_size_bound_5 g / (M : ℝ) ^ 2 ≤ 1 / matrix_size_bound_5 g * ‖(M : ℂ)⁻¹‖ := by
      rw [norm_inv, Complex.norm_natCast, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hδ (by positivity) (by nlinarith)
    have hpos : 0 < ‖θ i‖ * ‖(M : ℂ)⁻¹‖ := mul_pos (norm_pos_iff.mpr (h_ne_zero_1249 i)) (norm_pos_iff.mpr has_matrix_derivative_at_ratio)
    rw [he, norm_div, norm_mul, div_le_iff₀ hpos]
    calc ‖P i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j * (M : ℂ)⁻¹ * θ i‖ ≤ 1 / matrix_size_bound_5 g / (M : ℝ) ^ 2 * ‖θ i‖ := by
          rw [hP, Matrix.of_apply, hθ]
          exact h
      _ ≤ 1 / matrix_size_bound_5 g * ‖(M : ℂ)⁻¹‖ * ‖θ i‖ := mul_le_mul_of_nonneg_right h_loc_7233 (norm_nonneg _)
      _ = 1 / matrix_size_bound_5 g * (‖θ i‖ * ‖(M : ℂ)⁻¹‖) := by ring
  have dif_105 : P.det = (∏ i, θ i) * ((∏ _j : Fin g, (M : ℂ)⁻¹) * B.det) := by
    have e1 : P = Matrix.of fun i j => θ i * (Matrix.of fun i j => (fun _ : Fin g => (M : ℂ)⁻¹) j * B i j) i j := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, hB, Matrix.of_apply]
      field_simp [h_ne_zero_1249 i, has_matrix_derivative_at_ratio]
    rw [e1, Matrix.det_mul_column, Matrix.det_mul_row]
  have hD : ∏ _j : Fin g, ‖(M : ℂ)⁻¹‖ = ((M : ℝ)⁻¹) ^ g := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_inv, Complex.norm_natCast]
  have hE : Real.exp (-(g * K₀) * period_matrix_bound τ / M ^ 2) ≤ ∏ i, ‖θ i‖ := by
    calc Real.exp (-(g * K₀) * period_matrix_bound τ / M ^ 2)
        = ∏ _i : Fin g, Real.exp (-K₀ * period_matrix_bound τ / M ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          ring_nf
      _ ≤ ∏ i, ‖θ i‖ := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => by
          rw [hθ]
          exact h_arg_1354 M τ hτ (v i) (hv1 i)
  have hPl : P = Matrix.of fun i j => ∑ c, l i c * theta_partial_derivative {j} M τ 0 c := by
    ext i j
    rw [hP, Matrix.of_apply, Matrix.of_apply, h_le_3392 i {j} τ hτ.1 0]
  have height_linear_forms_le : ‖P.det‖ ≤ ‖theta_matrix_value M τ‖ := by
    rw [hPl]
    exact w_arith.AnalyticHypotheses.norm_det_product_le l hl fun c j => theta_partial_derivative {j} M τ 0 c
  have h_loc_20854 : ∀ i j, ‖B i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j‖ ≤
      1 / (2 * (Fintype.card (Fin g)).factorial * Fintype.card (Fin g) * 2 ^ Fintype.card (Fin g)) :=
    fun i j => (hBA i j).trans (matrix_size_bound_le i)
  have h_le_2249 := w_arith.AnalyticHypotheses.determinant_perturbation_bound 1 B (fun i j => by
    by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.one_apply_ne h]) (by simp) h_loc_20854
  rw [Matrix.det_one, norm_one] at h_le_2249
  refine le_trans ?_ height_linear_forms_le
  rw [dif_105, norm_mul, norm_mul, norm_prod, norm_prod, hD]
  calc 1 / 2 * ((M : ℝ)⁻¹) ^ g * Real.exp (-(g * K₀) * period_matrix_bound τ / M ^ 2)
      = Real.exp (-(g * K₀) * period_matrix_bound τ / M ^ 2) * (((M : ℝ)⁻¹) ^ g * (1 / 2)) := by ring
    _ ≤ (∏ i, ‖θ i‖) * (((M : ℝ)⁻¹) ^ g * ‖B.det‖) :=
        mul_le_mul hE (mul_le_mul_of_nonneg_left h_le_2249 (by positivity)) (by positivity)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)


theorem exists_representative_exponential_bound (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 0 < M → uniform_parameter_and_period_bounds g c (M / 2) → 2 ∣ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_bound_1 c τ → ∀ s : Der_100 g M,
        ∃ a, rank_data_compatible a s ∧ C * Real.exp (-K * period_matrix_bound τ / M ^ 2) ≤ ‖theta_value_at_level M τ a‖ := by
  classical
  obtain ⟨K₀, hK₀, h_arg_1354⟩ := exists_theta_term_lower_bound g hc
  refine ⟨K₀, hK₀, fun M hM hA h2 => ⟨1 / 2, by norm_num, fun τ hτ s => ?_⟩⟩
  obtain ⟨N, rfl⟩ := h2
  have hR : period_size_condition g c N := by
    have h := (hA g le_rfl).2
    rwa [Nat.mul_div_cancel_left N two_pos] at h
  have h_le_1119 : 0 < N := by omega
  have lie_103 : (0 : ℝ) < N := by exact_mod_cast h_le_1119
  obtain ⟨v, wed_100⟩ : ∃ v : Fin g → ℕ, v = fun j => (s.1 j : ℕ) % 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin g → ℕ, e = fun j => (s.2 j : ℕ) % 2 := ⟨_, rfl⟩
  have polynomial_span_condition_holds : ∀ j, v j ≤ 1 := fun j => by rw [wed_100]; exact Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)
  have intertwine_transformed_operator : ∀ j, e j ≤ 1 := fun j => by rw [he]; exact Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)
  let a : (Fin g → Fin N) → Der_100 g (2 * N) := fun b =>
    (fun j => ⟨v j, by have := polynomial_span_condition_holds j; omega⟩, fun j => ⟨e j + 2 * b j, by have := intertwine_transformed_operator j; have := (b j).isLt; omega⟩)
  have to_homogeneous_elimination_data : ∀ b, rank_data_compatible (a b) s := fun b j => by
    constructor
    · show v j % 2 = _
      rw [wed_100]
      exact Nat.mod_mod _ _
    · show (e j + 2 * (b j : ℕ)) % 2 = _
      rw [he]
      dsimp only
      omega
  obtain ⟨u, hu⟩ : ∃ u : Fin g → ℝ, u = fun j => ((v j : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin g → ℝ, r = fun j => ((e j : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) := ⟨_, rfl⟩
  have h_loc_12846 : ∀ j, |(N : ℝ) * u j| ≤ 1 := fun j => by
    have h1 : ((v j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast polynomial_span_condition_holds j
    have h : (N : ℝ) * u j = (v j : ℝ) / 2 := by
      rw [hu]
      push_cast
      field_simp
    rw [h, abs_of_nonneg (by positivity)]
    linarith
  have hdom := hR τ hτ u r h_loc_12846
  have h_loc_5629 : Real.exp (-K₀ * period_matrix_bound τ / ((2 * N : ℕ) : ℝ) ^ 2) ≤ ‖theta_series_lattice_term τ 0 u‖ := by
    have h := h_arg_1354 (2 * N) τ hτ (fun j => (v j : ℤ)) fun j => by
      have := polynomial_span_condition_holds j
      rw [abs_le]
      constructor <;> omega
    have hu' : (fun j => (((v j : ℤ) : ℝ)) / ((2 * N : ℕ) : ℝ)) = u := by
      rw [hu]
      funext j
      simp
    rwa [hu'] at h
  have h_loc_12994 : ∀ b : Fin g → Fin N, theta_multiderivative_term 0 τ u (fun j => (r j : ℂ) + ((b j : ℕ) : ℂ) / N) =
      theta_value_at_level (2 * N) τ (a b) := fun b => by
    rw [theta_value_at_level, theta_value_eq_zero_shift, theta_partial_derivative]
    congr 1
    funext j
    show (r j : ℂ) + ((b j : ℕ) : ℂ) / N = (0 : Fin g → ℂ) j + (((e j + 2 * (b j : ℕ) : ℕ)) : ℂ) / ((2 * N : ℕ) : ℂ)
    rw [hr, Pi.zero_apply, zero_add]
    push_cast
    field_simp
  have hnorm : ∀ b : Fin g → Fin N,
      ‖exp (-(2 * Real.pi * I * ∑ j, (u j : ℂ) * ((b j : ℕ) : ℂ) / N))‖ = 1 := fun b => by
    have h : -(2 * Real.pi * I * ∑ j, (u j : ℂ) * ((b j : ℕ) : ℂ) / N) =
        ((-(2 * Real.pi * ∑ j, u j * ((b j : ℕ) : ℝ) / N) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [h, norm_exp_ofReal_mul_I]
  have h_loc_3284 : ‖theta_derivative_term_1 0 N τ u fun j => (r j : ℂ)‖ ≤
      ((N : ℝ) ^ g)⁻¹ * ∑ b : Fin g → Fin N, ‖theta_value_at_level (2 * N) τ (a b)‖ := by
    rw [theta_fourier_average 0 h_le_1119 hτ.1, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)) (by positivity)
    rw [norm_mul, hnorm b, one_mul, h_loc_12994 b]
  have hsum : ∑ _b : Fin g → Fin N, ‖theta_derivative_term_1 0 N τ u fun j => (r j : ℂ)‖ ≤
      ∑ b : Fin g → Fin N, ‖theta_value_at_level (2 * N) τ (a b)‖ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact (le_inv_mul_iff₀ (by positivity)).mp h_loc_3284
  obtain ⟨b, -, hb⟩ := Finset.exists_le_of_sum_le ⟨fun _ => ⟨0, h_le_1119⟩, Finset.mem_univ _⟩ hsum
  refine ⟨a b, to_homogeneous_elimination_data b, ?_⟩
  calc 1 / 2 * Real.exp (-K₀ * period_matrix_bound τ / ((2 * N : ℕ) : ℝ) ^ 2) ≤ 1 / 2 * ‖theta_series_lattice_term τ 0 u‖ :=
        mul_le_mul_of_nonneg_left h_loc_5629 (by norm_num)
    _ ≤ ‖theta_derivative_term_1 0 N τ u fun j => (r j : ℂ)‖ := by linarith
    _ ≤ ‖theta_value_at_level (2 * N) τ (a b)‖ := hb


theorem theta_matrix_norm_lower_bound_1 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (M₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, M₀ ≤ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_bound_1 c τ →
        C * Real.exp (-K * period_matrix_bound τ / M ^ 2) ≤ ‖theta_matrix_value M τ‖ := by
  obtain ⟨K, hK, h⟩ := theta_matrix_norm_lower_bound g hc
  obtain ⟨M₀, h_loc_3537⟩ := eventually_matrix_finset_condition g hc
  exact ⟨max M₀ 1, K, hK, fun M hM =>
    h M (le_trans (le_max_right _ _) hM) (h_loc_3537 M (le_trans (le_max_left _ _) hM))⟩

theorem exists_compatible_rank_lower_bound (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (M₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, M₀ ≤ M → 2 ∣ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_bound_1 c τ → ∀ s : Der_100 g M,
        ∃ a, rank_data_compatible a s ∧ C * Real.exp (-K * period_matrix_bound τ / M ^ 2) ≤ ‖theta_value_at_level M τ a‖ := by
  obtain ⟨K, hK, h⟩ := exists_representative_exponential_bound g hc
  obtain ⟨M₀, h_loc_3537⟩ := eventually_matrix_finset_condition g hc
  exact ⟨2 * M₀ + 2, K, hK, fun M hM h2 => h M (by omega) (h_loc_3537 _ (by omega)) h2⟩

end w_arith.AbelianHeights_1
