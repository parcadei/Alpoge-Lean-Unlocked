module
public import P.ExistsUniformSiegelBound_M63948
public import P.CardBinaryRankConditions_M15273
public import P.ExistsNonzeroThetaLevelValue_M24340
public import P.AevalHomogeneousScale_M10065

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

def derivation_rank_polynomial_1 {M : ℕ} (σ : Der_100 g 2 → Der_100 g M) (r : ℕ) (a : Der_100 g M) :
    MvPolynomial (Der_100 g M) ℚ :=
  (∏ s, MvPolynomial.X (σ s)) * MvPolynomial.X a ^ r

theorem rank_polynomial_is_homogeneous {M : ℕ} (σ : Der_100 g 2 → Der_100 g M) (r : ℕ)
    (a : Der_100 g M) : (derivation_rank_polynomial_1 σ r a).IsHomogeneous (4 ^ g + r) := by
  have height_bound_prod : (∏ s, (MvPolynomial.X (σ s) : MvPolynomial (Der_100 g M) ℚ)).IsHomogeneous
      (∑ _s : Der_100 g 2, 1) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ fun s _ => MvPolynomial.isHomogeneous_X ℚ (σ s)
  have ten_101 := (MvPolynomial.isHomogeneous_X ℚ a).pow r
  rw [Finset.sum_const, Finset.card_univ, card_binary_rank_conditions, smul_eq_mul, mul_one] at height_bound_prod
  rw [one_mul] at ten_101
  exact height_bound_prod.mul ten_101

theorem aeval_product_mul_pow {M : ℕ} (σ : Der_100 g 2 → Der_100 g M) (r : ℕ)
    (a : Der_100 g M) (f : Der_100 g M → ℂ) :
    MvPolynomial.aeval f (derivation_rank_polynomial_1 σ r a) = (∏ s, f (σ s)) * f a ^ r := by
  simp [derivation_rank_polynomial_1, map_prod]

theorem theta_level_value_norm_bound {M T r : ℕ} (hi : framed_cone_condition g M) (hM : 0 < M) (h4 : 4 ∣ M) (hT : 0 < T)
    (hr : 4 ^ g + r = matrix_size_bound_3 g * T) {C : ℝ}
    (hC : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      ∀ σ : Der_100 g 2 → Der_100 g M, rank_transform_condition σ →
        ‖theta_level_value M τ σ‖ * ‖theta_value_at_level M τ‖ ^ r ≤ C * ‖derivation_divergence M τ‖ ^ T) :
    ∃ C' : ℕ → ℝ, uniform_real_growth_condition g M ((r : ℝ) / T) C' := by
  classical
  have key : ∀ σ : Der_100 g 2 → Der_100 g M, ∃ map_coefficient_eq : ℝ, 0 ≤ map_coefficient_eq ∧ (rank_transform_condition σ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ (L : Type) [Field L] [NumberField L] (φ : L →+* ℂ)
        (x : Der_100 g M → L) (w : Frame g M → L) (s t : ℂ), s ≠ 0 → t ≠ 0 → w ≠ 0 →
        (∀ a, s * φ (x a) = MvPolynomial.aeval (theta_value_at_level M τ) (derivation_rank_polynomial_1 σ r a)) →
        (fun k => t * φ (w k)) = derivation_divergence M τ →
        Height.logHeight x ≤ T * Height.logHeight w + map_coefficient_eq * Module.finrank ℚ L) := by
    intro σ
    by_cases hσ : rank_transform_condition σ
    · have hb : ∀ a : Der_100 g M, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Frame g M) ℚ),
          (∀ j, (Q j).IsHomogeneous (j * T)) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
            MvPolynomial.aeval (theta_value_at_level M τ) (derivation_rank_polynomial_1 σ r a) ^ m + ∑ j ∈ Finset.range m,
              MvPolynomial.aeval (derivation_divergence M τ) (Q (m - j)) *
                MvPolynomial.aeval (theta_value_at_level M τ) (derivation_rank_polynomial_1 σ r a) ^ j = 0 := by
        intro a
        refine hi T (derivation_rank_polynomial_1 σ r a) (hr ▸ rank_polynomial_is_homogeneous σ r a) ⟨C, fun τ hτ => ?_⟩
        rw [aeval_product_mul_pow, norm_mul, norm_pow]
        refine le_trans ?_ (hC τ hτ σ hσ)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ a) r)
          (norm_nonneg _)
      choose m Q hQ heq using hb
      obtain ⟨C₀, hC₀, h_loc_6785⟩ := w_arith.AnalyticHypotheses.exists_archimedean_homogeneous_bound T m Q hQ
      refine ⟨C₀, hC₀, fun _ τ hτ L _ _ φ x w s t hs ht hw hx hW => h_loc_6785 L φ x w s t hs ht hw fun a => ?_⟩
      rw [hx a, hW]
      exact heq a τ hτ
    · exact ⟨0, le_rfl, fun h => absurd h hσ⟩
  choose map_coefficient_eq h_arg_6786 h_loc_2895 using key
  refine ⟨fun d => (∑ σ, map_coefficient_eq σ) * d / T, ?_⟩
  intro τ hτ L L' _ _ _ _ _ i y w hy hw
  obtain ⟨σ, hσ, hχ⟩ := exists_nonzero_theta_level_value hM h4 hτ
  obtain ⟨κ, hκ⟩ := hy
  obtain ⟨κ', hκ'⟩ := hw
  have hθ : ∀ c, theta_value_at_level M τ c = κ * i (algebraMap L L' (y c)) := fun c => by
    rw [hκ]; rfl
  have hχ' : ∀ s, theta_value_at_level M τ (σ s) ≠ 0 := fun s =>
    Finset.prod_ne_zero_iff.mp hχ s (Finset.mem_univ s)
  have h_ne_zero_697 : κ ≠ 0 := by
    have h := hχ' default
    rw [hθ] at h
    exact left_ne_zero_of_mul h
  have h_ne_zero_35 : ∀ s, algebraMap L L' (y (σ s)) ≠ 0 := fun s h => hχ' s (by rw [hθ, h, map_zero, mul_zero])
  have hθ₀ : theta_value_at_level M τ ≠ 0 := fun h => hχ' default (by rw [h]; rfl)
  have hpos : 0 < ‖theta_level_value M τ σ‖ * ‖theta_value_at_level M τ‖ ^ r :=
    mul_pos (norm_pos_iff.mpr hχ) (pow_pos (norm_pos_iff.mpr hθ₀) r)
  have h_loc_19809 : derivation_divergence M τ ≠ 0 := by
    intro h
    have hb := hC τ hτ σ hσ
    rw [h, norm_zero, zero_pow hT.ne', mul_zero] at hb
    linarith
  have h_ne_zero_881 : κ' ≠ 0 := by
    rintro rfl
    exact h_loc_19809 (by rw [hκ', zero_smul])
  have hw₀ : w ≠ 0 := by
    rintro rfl
    apply h_loc_19809
    rw [hκ']
    ext k
    simp
  set χ : L' := ∏ s, algebraMap L L' (y (σ s)) with h_arg_2246
  have hχ₀ : χ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => h_ne_zero_35 s
  have h_loc_6785 := h_loc_2895 σ hσ τ hτ L' i (χ • (algebraMap L L' ∘ y) ^ r) w (κ ^ (4 ^ g + r)) κ'
    (pow_ne_zero _ h_ne_zero_697) h_ne_zero_881 hw₀ (fun a => ?_) (by rw [hκ']; rfl)
  · rw [Height.logHeight_smul_eq_logHeight _ hχ₀, Height.logHeight_pow, w_arith.AnalyticHypotheses.log_height_base_change_1] at h_loc_6785
    have hfr : Module.finrank ℚ L * Module.finrank L L' = Module.finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
    have hn : 0 < Module.finrank L L' := by
      refine Nat.pos_of_ne_zero fun h => ?_
      rw [h, mul_zero] at hfr
      exact (Module.finrank_pos (R := ℚ) (M := L')).ne' hfr.symm
    have h_loc_12983 : (Module.finrank ℚ L' : ℝ) = Module.finrank ℚ L * Module.finrank L L' := by
      rw [← hfr]; push_cast; ring
    rw [h_loc_12983] at h_loc_6785
    have hle : map_coefficient_eq σ ≤ ∑ σ, map_coefficient_eq σ := Finset.single_le_sum (fun σ _ => h_arg_6786 σ) (Finset.mem_univ σ)
    have hnR : (0 : ℝ) < Module.finrank L L' := by exact_mod_cast hn
    have hTR : (0 : ℝ) < T := by exact_mod_cast hT
    have hd : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
    have hle' : map_coefficient_eq σ * (Module.finrank ℚ L * Module.finrank L L') ≤
        (∑ σ, map_coefficient_eq σ) * (Module.finrank ℚ L * Module.finrank L L') :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    have h_loc_3471 : (r : ℝ) * (Module.finrank L L' * Height.logHeight y) ≤
        T * Height.logHeight w + (∑ σ, map_coefficient_eq σ) * (Module.finrank ℚ L * Module.finrank L L') := by linarith
    unfold relative_height
    rw [div_mul_eq_mul_div, div_add_div _ _ hnR.ne' hTR.ne', div_le_div_iff₀ hTR (by positivity)]
    nlinarith
  · rw [aeval_product_mul_pow]
    simp only [hθ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_binary_rank_conditions,
      Pi.smul_apply, Pi.pow_apply, Function.comp_apply, smul_eq_mul, map_mul, map_pow, map_prod, h_arg_2246]
    ring

theorem number_field_matrix_of_polynomial_conditions (hr : polynomial_identity_condition_2) (hi : eventual_framed_cone_at_multiples_of_four) : uniform_real_growth_on_level_multiples := by
  intro g _ ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈ε⁻¹⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨T, h_arg_14208⟩ : ∃ T : ℕ, T = 4 ^ g * N := ⟨_, rfl⟩
  have hk : 1 ≤ matrix_size_bound_3 g := by unfold matrix_size_bound_3; omega
  have h_le_1119 : 0 < N := by omega
  have hT : 0 < T := by rw [h_arg_14208]; positivity
  have h_le_1254 : 4 ^ g ≤ matrix_size_bound_3 g * T := by
    rw [h_arg_14208]
    calc 4 ^ g ≤ 4 ^ g * N := Nat.le_mul_of_pos_right _ h_le_1119
      _ ≤ matrix_size_bound_3 g * (4 ^ g * N) := Nat.le_mul_of_pos_left _ hk
  obtain ⟨r, hr'⟩ : ∃ r : ℕ, 4 ^ g + r = matrix_size_bound_3 g * T := ⟨_, Nat.add_sub_of_le h_le_1254⟩
  obtain ⟨M₀, h_loc_3537⟩ := theta_level_product_bound hr g T r hr'
  obtain ⟨M₁, hM₁⟩ := hi g
  refine ⟨4 * (M₀ + M₁ + 1), by positivity, fun M hM hdvd => ?_⟩
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 _) hdvd
  have hle : M₀ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  have hle₁ : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  obtain ⟨C, hC⟩ := h_loc_3537 M hM hle h4
  obtain ⟨C', hC'⟩ := theta_level_value_norm_bound (hM₁ M hM hle₁ h4) hM h4 hT hr' hC
  refine ⟨C', fun τ hτ L L' _ _ _ _ _ i y w hy hw => le_trans ?_ (hC' τ hτ L L' i y w hy hw)⟩
  refine mul_le_mul_of_nonneg_right ?_ (Height.logHeight_nonneg y)
  have hrR : (r : ℝ) = matrix_size_bound_3 g * T - 4 ^ g := by
    have : ((4 ^ g + r : ℕ) : ℝ) = ((matrix_size_bound_3 g * T : ℕ) : ℝ) := by rw [hr']
    push_cast at this
    linarith
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hceil : ε⁻¹ ≤ ⌈ε⁻¹⌉₊ := Nat.le_ceil _
  have h_loc_19003 : (N : ℝ) = ⌈ε⁻¹⌉₊ + 1 := by rw [hN]; push_cast; ring
  have h_lt_168 : 1 ≤ ε * N := by
    rw [h_loc_19003]
    have : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    nlinarith
  have h_loc_12208 : (T : ℝ) = 4 ^ g * N := by rw [h_arg_14208]; push_cast; ring
  rw [hrR, le_div_iff₀ hTR, h_loc_12208]
  have h_le_1744 : (0 : ℝ) < 4 ^ g := by positivity
  nlinarith

end w_arith.AbelianHeights_1
