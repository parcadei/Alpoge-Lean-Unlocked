module
public import P.DerivationRankConditions_M93282

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField Height Module

def number_field_arithmetic_condition_5 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      finrank ℚ L = d → embedded_coordinate_condition i (theta_value_at_level M τ) y →
        2 * logHeight y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C

def uniform_real_growth_condition (g M : ℕ) (a : ℝ) (C : ℕ → ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (i : L' →+* ℂ)
      (y : Der_100 g M → L) (w : Frame g M → L'),
      embedded_coordinate_condition i (theta_value_at_level M τ) (algebraMap L L' ∘ y) →
      embedded_coordinate_condition i (derivation_divergence M τ) w →
        a * logHeight y ≤ relative_height L w + C (finrank ℚ L)

def uniform_real_growth_on_level_multiples : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ C : ℕ → ℝ, uniform_real_growth_condition g M ((matrix_size_bound_3 g : ℝ) - ε) C

def matrix_dimension_condition (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y →
        ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ)
          (w : Frame g M → L'), i'.comp (algebraMap L L') = i ∧
            embedded_coordinate_condition i' (derivation_divergence M τ) w

def arithmetic_matrix_condition_6 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → matrix_dimension_condition g M

def uniform_matrix_estimate (g M : ℕ) (ε : ℝ) (C : ℕ → ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (i : L' →+* ℂ)
      (y : Der_100 g M → L) (w : Frame g M → L'),
      embedded_coordinate_condition i (theta_value_at_level M τ) (algebraMap L L' ∘ y) →
      embedded_coordinate_condition i (derivation_divergence M τ) w →
        g * relative_height L w ≤ ((g : ℝ) * matrix_size_bound_3 g - 2) * logHeight y +
          g * Real.log |(discr L : ℝ)| +
          ε * logHeight y + C (finrank ℚ L)

def number_field_matrix_condition_11 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℕ → ℝ, uniform_matrix_estimate g M ε C

lemma absorb_height_error_1 {h D K g ε η : ℝ} (hD : 0 ≤ D) (hg : 0 ≤ g) (hε : 0 < ε)
    (parameter_pos_1 : 0 ≤ η) (hη : η * (g + ε) ≤ ε) (h_loc_3471 : (2 - η) * h ≤ g * D + K) :
    2 * h ≤ (g + ε) * D + 2 * |K| := by
  have hη₁ : η ≤ 1 := by nlinarith
  have hpos : 0 < 2 - η := by linarith
  have e2 : 2 * g ≤ (g + ε) * (2 - η) := by nlinarith
  have spe_100 : 2 * g * D ≤ (g + ε) * (2 - η) * D := mul_le_mul_of_nonneg_right e2 hD
  have finite_prime_condition_of_max_valuation_diff : 2 * K ≤ (2 - η) * (2 * |K|) := by nlinarith [le_abs_self K, abs_nonneg K]
  have integral_polynomial_hypothesis_of_aux_conditions : (2 - η) * (2 * h) ≤ (2 - η) * ((g + ε) * D + 2 * |K|) := by nlinarith
  exact le_of_mul_le_mul_left integral_polynomial_hypothesis_of_aux_conditions hpos

lemma log_abs_number_field_discr_nonneg_1 (L : Type) [Field L] [NumberField L] : 0 ≤ Real.log |(discr L : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero L)
  have : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
  rw [← this]
  exact_mod_cast h

def double_period_matrix (τ : Matrix (Fin 1) (Fin 1) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun _ => τ 0 0

def rank_two_equiv_prod (M : ℕ) : Der_100 2 M ≃ Der_100 1 M × Der_100 1 M where
  toFun c := ((fun _ => c.1 0, fun _ => c.2 0), (fun _ => c.1 1, fun _ => c.2 1))
  invFun q := (![q.1.1 0, q.2.1 0], ![q.1.2 0, q.2.2 0])
  left_inv c := by
    ext i <;> fin_cases i <;> rfl
  right_inv q := by
    ext i <;> fin_cases i <;> rfl

def theta_value_rank_two_factorization : Prop :=
  ∀ (M : ℕ) (τ : Matrix (Fin 1) (Fin 1) ℂ), 0 < M → Siegel_1 τ → Siegel_1 (double_period_matrix τ) ∧
    ∀ c : Der_100 2 M, theta_value_at_level M (double_period_matrix τ) c =
      theta_value_at_level M τ (rank_two_equiv_prod M c).1 * theta_value_at_level M τ (rank_two_equiv_prod M c).2

theorem exists_uniform_siegel_bound (h₁ : uniform_real_growth_on_level_multiples) (h₂ : arithmetic_matrix_condition_6) (h₈ : number_field_matrix_condition_11)
    (g : ℕ)
    (hg2 : 2 ≤ g) (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
        finrank ℚ L = d → embedded_coordinate_condition i (theta_value_at_level M τ) y →
          2 * logHeight y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C := by
  set η : ℝ := ε / (g + ε) with h_arg_14563
  have h_lt_626 : 0 < (g : ℝ) + ε := by positivity
  have parameter_pos_1 : 0 ≤ η := by positivity
  have hη : η * (g + ε) ≤ ε := by rw [h_arg_14563, div_mul_cancel₀ _ h_lt_626.ne']
  obtain ⟨M₁, hM₁, h_loc_4271⟩ := h₁ g hg2 (η / (2 * (g + 1))) (by positivity)
  obtain ⟨M₂, hM₂, halg⟩ := h₂ g hg2
  obtain ⟨h_arg_6864, h_arg_3130, h_loc_2874⟩ := h₈ g hg2
  refine ⟨M₁ * M₂ * h_arg_6864, by positivity, fun M h_lt_1269 hM d => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * h_arg_6864, by ring⟩ hM
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * h_arg_6864, by ring⟩ hM
  have h_loc_24672 : h_arg_6864 ∣ M := Dvd.dvd.trans ⟨M₁ * M₂, by ring⟩ hM
  obtain ⟨C₁, hC₁⟩ := h_loc_4271 M h_lt_1269 d₁
  obtain ⟨C₈, h_arg_2312⟩ := h_loc_2874 M h_lt_1269 h_loc_24672 (η / 2) (by positivity)
  refine ⟨2 * |C₈ d + g * C₁ d|, fun τ hτ L _ _ i y hd hy => ?_⟩
  obtain ⟨L', _, _, _, i', w, hi', hw⟩ := halg M h_lt_1269 d₂ τ hτ L i y hy
  have hy' : embedded_coordinate_condition i' (theta_value_at_level M τ) (algebraMap L L' ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi']
    rfl
  have a₁ := hC₁ τ hτ L L' i' y w hy' hw
  have a₈ := h_arg_2312 τ hτ L L' i' y w hy' hw
  rw [hd] at a₁ a₈
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have ha₁ := mul_le_mul_of_nonneg_left a₁ hg
  have hε₁ : (g : ℝ) * (η / (2 * (g + 1))) ≤ η / 2 := by
    rw [mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h_loc_3471 : (2 - η) * logHeight y ≤ g * Real.log |(discr L : ℝ)| + (C₈ d + g * C₁ d) := by
    have h0 := logHeight_nonneg y
    nlinarith
  exact absorb_height_error_1 (log_abs_number_field_discr_nonneg_1 L) hg hε parameter_pos_1 hη h_loc_3471

theorem arithmetic_of_matrix_conditions (h₁ : uniform_real_growth_on_level_multiples) (h₂ : arithmetic_matrix_condition_6) (h₈ : number_field_matrix_condition_11)
    (hd : theta_value_rank_two_factorization) : number_field_arithmetic_condition_5 := by
  intro g ε hε
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g
    · refine ⟨1, one_pos, fun M _ _ d => ⟨0, fun τ _ L _ _ i y _ _ => ?_⟩⟩
      rw [logHeight_eq_zero_of_subsingleton]
      have := log_abs_number_field_discr_nonneg_1 L
      push_cast
      nlinarith
    · obtain ⟨M₀, h_loc_3537, h2⟩ := exists_uniform_siegel_bound h₁ h₂ h₈ 2 le_rfl (2 * ε) (by positivity)
      refine ⟨M₀, h_loc_3537, fun M hM hdvd d => ?_⟩
      obtain ⟨C', hC'⟩ := h2 M hM hdvd d
      refine ⟨|C'| / 2, fun τ hτ L _ _ i y exists_weighted_homogeneous_monic_relation hy => ?_⟩
      have hD := log_abs_number_field_discr_nonneg_1 L
      by_cases hy0 : y = 0
      · rw [hy0, logHeight_zero]
        have := abs_nonneg C'
        push_cast
        nlinarith
      obtain ⟨hs, height_bound_prod⟩ := hd M τ hM hτ
      obtain ⟨κ, hκ⟩ := hy
      set Y : Der_100 2 M → L :=
        (fun q : Der_100 1 M × Der_100 1 M => y q.1 * y q.2) ∘ rank_two_equiv_prod M
        with hY
      have hY' : embedded_coordinate_condition i (theta_value_at_level M (double_period_matrix τ)) Y := by
        refine ⟨κ ^ 2, funext fun c => ?_⟩
        rw [height_bound_prod c, hκ]
        simp only [hY, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      have hb := hC' (double_period_matrix τ) hs L i Y exists_weighted_homogeneous_monic_relation hY'
      have hh : logHeight Y = 2 * logHeight y := by
        rw [hY, logHeight_comp_equiv, logHeight_fun_mul_eq hy0 hy0]
        ring
      rw [hh] at hb
      have := le_abs_self C'
      push_cast at hb ⊢
      nlinarith
  · exact exists_uniform_siegel_bound h₁ h₂ h₈ g hg ε hε

end w_arith.AbelianHeights_1
