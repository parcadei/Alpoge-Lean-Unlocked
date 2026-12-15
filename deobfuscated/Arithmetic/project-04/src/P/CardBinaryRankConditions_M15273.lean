module
public import P.ExpLeNormDerivationDivergence_M61779
public import P.ExistsUniformThetaBound_M07486
public import P.PolynomialIdentityCondition_M73240

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

theorem card_binary_rank_conditions (g : ℕ) : Fintype.card (Der_100 g 2) = 4 ^ g := by
  simp only [Der_100, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

theorem theta_level_mul_pow_bound (g : ℕ) {c : ℝ} (hc : 0 < c) (T r : ℕ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_bound_1 c τ →
      ∀ σ : Der_100 g 2 → Der_100 g M, rank_transform_condition σ →
        ‖theta_level_value M τ σ‖ * ‖theta_value_at_level M τ‖ ^ r ≤ C * ‖derivation_divergence M τ‖ ^ T := by
  obtain ⟨M₁, K, hK, hei_109⟩ := derivation_divergence_lower_bound g hc
  obtain ⟨C₂, hθ⟩ := exists_uniform_theta_bound_1 g hc
  obtain ⟨C₁, c', hc', hχ⟩ := theta_level_exponential_decay g hc
  refine ⟨max M₁ ⌈K * T / c'⌉₊, fun M hM h_loc_3537 h4 => ?_⟩
  obtain ⟨C₃, h_loc_13037, hW⟩ := hei_109 M (le_trans (le_max_left _ _) h_loc_3537)
  have h_loc_7959 : K * T / (M : ℝ) ^ 2 ≤ c' := by
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h2 : K * T / c' ≤ M :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) h_loc_3537)
    have h3 : c' * (M : ℝ) ≤ c' * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hc'.le
    rw [div_le_iff₀ hc'] at h2
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T, fun τ hτ σ hσ => ?_⟩
  have ht : 0 ≤ period_matrix_bound τ := Finset.sum_nonneg fun j _ => hc.le.trans (hτ.2.2.1 j)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-c' * period_matrix_bound τ) ≤ Real.exp (-K * period_matrix_bound τ / M ^ 2) ^ T := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have : (T : ℝ) * (-K * period_matrix_bound τ / M ^ 2) = -(K * T / M ^ 2) * period_matrix_bound τ := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right h_loc_7959 ht]
  have hχ' : ‖theta_level_value M τ σ‖ ≤ max C₁ 0 * Real.exp (-c' * period_matrix_bound τ) :=
    (hχ M hM h4 τ hτ σ hσ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h_loc_10794 : ‖theta_value_at_level M τ‖ ^ r ≤ max C₂ 0 ^ r :=
    pow_le_pow_left₀ (norm_nonneg _) ((hθ M τ hτ).trans (le_max_left _ _)) r
  have hW' : (C₃ * Real.exp (-K * period_matrix_bound τ / M ^ 2)) ^ T ≤ ‖derivation_divergence M τ‖ ^ T :=
    pow_le_pow_left₀ (by positivity) (hW τ hτ) T
  have hC₁ : 0 ≤ max C₁ 0 := le_max_right _ _
  have hC₂ : 0 ≤ max C₂ 0 := le_max_right _ _
  have h_lt_277 : 0 < C₃ ^ T := pow_pos h_loc_13037 T
  calc ‖theta_level_value M τ σ‖ * ‖theta_value_at_level M τ‖ ^ r
      ≤ max C₁ 0 * Real.exp (-c' * period_matrix_bound τ) * max C₂ 0 ^ r :=
        mul_le_mul hχ' h_loc_10794 (by positivity) (mul_nonneg hC₁ (Real.exp_pos _).le)
    _ ≤ max C₁ 0 * Real.exp (-K * period_matrix_bound τ / M ^ 2) ^ T * max C₂ 0 ^ r := by gcongr
    _ = max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T * (C₃ * Real.exp (-K * period_matrix_bound τ / M ^ 2)) ^ T := by
        rw [mul_pow]; field_simp
    _ ≤ max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T * ‖derivation_divergence M τ‖ ^ T :=
        mul_le_mul_of_nonneg_left hW' (by positivity)

theorem rank_transform_condition.conj {M : ℕ} {σ : Der_100 g 2 → Der_100 g M} (hσ : rank_transform_condition σ)
    (e : Equiv.Perm (Der_100 g M)) (e' : Equiv.Perm (Der_100 g 2))
    (he : ∀ a s, characteristic_compatibility a s → characteristic_compatibility (e a) (e' s)) :
    rank_transform_condition fun s => e (σ (e'.symm s)) := fun s => by
  have h := he _ _ (hσ (e'.symm s))
  rwa [Equiv.apply_symm_apply] at h

theorem norm_theta_level_value {M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ} {μ : ℝ}
    (e : Equiv.Perm (Der_100 g M)) (e' : Equiv.Perm (Der_100 g 2))
    (hθ : ∀ a, ‖theta_value_at_level M τ a‖ = μ * ‖theta_value_at_level M τ' (e a)‖)
    (σ : Der_100 g 2 → Der_100 g M) :
    ‖theta_level_value M τ σ‖ = μ ^ 4 ^ g * ‖theta_level_value M τ' fun s => e (σ (e'.symm s))‖ := by
  rw [theta_level_value, theta_level_value, norm_prod, norm_prod, Finset.prod_congr rfl fun s _ => hθ (σ s),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_binary_rank_conditions]
  congr 1
  exact Fintype.prod_equiv e' _ _ fun s => by rw [Equiv.symm_apply_apply]

theorem norm_le_of_pointwise_scaled_norm {ι ι' : Type*} [Fintype ι] [Fintype ι'] {x : ι → ℂ} {y : ι' → ℂ} {μ : ℝ}
    (hμ : 0 ≤ μ) (e : ι → ι') (h : ∀ a, ‖x a‖ = μ * ‖y (e a)‖) : ‖x‖ ≤ μ * ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg hμ (norm_nonneg _))).2 fun a => by
    rw [h a]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) hμ

theorem derivation_divergence_comparison {M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ} {μ : ℝ} (hμ : 0 < μ)
    (e : Equiv.Perm (Der_100 g M))
    (hW : ∀ f : Frame g M, ‖derivation_divergence M τ f‖ = μ ^ matrix_size_bound_3 g * ‖derivation_divergence M τ' (e ∘ f)‖) :
    μ ^ matrix_size_bound_3 g * ‖derivation_divergence M τ'‖ ≤ ‖derivation_divergence M τ‖ := by
  have hk : 0 < μ ^ matrix_size_bound_3 g := pow_pos hμ _
  rw [← le_div_iff₀' hk]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hk.le)).2 fun f => ?_
  rw [le_div_iff₀' hk]
  have hf : e ∘ (e.symm ∘ f) = f := funext fun x => e.apply_symm_apply (f x)
  have h := hW (e.symm ∘ f)
  rw [hf] at h
  rw [← h]
  exact norm_le_pi_norm _ _
theorem theta_level_product_bound (h : polynomial_identity_condition_2) (g T r : ℕ) (hr : 4 ^ g + r = matrix_size_bound_3 g * T) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      ∀ σ : Der_100 g 2 → Der_100 g M, rank_transform_condition σ →
        ‖theta_level_value M τ σ‖ * ‖theta_value_at_level M τ‖ ^ r ≤ C * ‖derivation_divergence M τ‖ ^ T := by
  obtain ⟨c, hc, h_loc_10644⟩ := h g
  obtain ⟨M₀, h_loc_3537⟩ := theta_level_mul_pow_bound g hc T r
  refine ⟨M₀, fun M hM h_loc_10984 h4 => ?_⟩
  obtain ⟨C, hC⟩ := h_loc_3537 M hM h_loc_10984 h4
  refine ⟨max C 0, fun τ hτ σ hσ => ?_⟩
  obtain ⟨τ', μ, e, e', hτ', hμ, he, hθ, hW⟩ := h_loc_10644 M hM h4 τ hτ
  have hχ := norm_theta_level_value e e' hθ σ
  have h_le_2273 : ‖theta_value_at_level M τ‖ ^ r ≤ μ ^ r * ‖theta_value_at_level M τ'‖ ^ r := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_pointwise_scaled_norm hμ.le e hθ) r
  have h_le_8599 : (μ ^ matrix_size_bound_3 g * ‖derivation_divergence M τ'‖) ^ T ≤ ‖derivation_divergence M τ‖ ^ T :=
    pow_le_pow_left₀ (mul_nonneg (pow_pos hμ _).le (norm_nonneg _)) (derivation_divergence_comparison hμ e hW) T
  have analytic_geometry : 0 ≤ max C 0 := le_max_right _ _
  have h_loc_3471 := (hC τ' hτ' _ (hσ.conj e e' he)).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (norm_nonneg (derivation_divergence M τ')) T))
  have h_le_6139 : 0 ≤ μ ^ 4 ^ g := (pow_pos hμ _).le
  have h_le_7841 : 0 ≤ μ ^ (matrix_size_bound_3 g * T) := (pow_pos hμ _).le
  calc ‖theta_level_value M τ σ‖ * ‖theta_value_at_level M τ‖ ^ r
      ≤ μ ^ 4 ^ g * ‖theta_level_value M τ' fun s => e (σ (e'.symm s))‖ *
          (μ ^ r * ‖theta_value_at_level M τ'‖ ^ r) := by
        rw [hχ]; exact mul_le_mul_of_nonneg_left h_le_2273 (mul_nonneg h_le_6139 (norm_nonneg _))
    _ = μ ^ (matrix_size_bound_3 g * T) *
          (‖theta_level_value M τ' fun s => e (σ (e'.symm s))‖ * ‖theta_value_at_level M τ'‖ ^ r) := by
        rw [← hr, pow_add]; ring
    _ ≤ μ ^ (matrix_size_bound_3 g * T) * (max C 0 * ‖derivation_divergence M τ'‖ ^ T) :=
        mul_le_mul_of_nonneg_left h_loc_3471 h_le_7841
    _ = max C 0 * (μ ^ matrix_size_bound_3 g * ‖derivation_divergence M τ'‖) ^ T := by
        rw [pow_mul, mul_pow]; ring
    _ ≤ max C 0 * ‖derivation_divergence M τ‖ ^ T := mul_le_mul_of_nonneg_left h_le_8599 analytic_geometry

end w_arith.AbelianHeights_1
