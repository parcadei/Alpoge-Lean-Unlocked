module

public import P.ConfigurationMapNormalization_M98452

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.AdelicIntegration_5.valuation_sum_bound_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ}

theorem galois_weight_le_sq_div_four {m : ℕ} {a : galois_weight_type L} (ha : SublatticeShiftAndTailConditions w sc c B m a) (hS : sc.ω.S.Nonempty) :
    galois_weight_bound_2 m a ≤ sc.T ^ 2 / 4 := by
  obtain ⟨-, hmn, g, hR, -, h_mem_1067⟩ := ha
  obtain ⟨⟨-, ⟨-, parabolic_lie_automorphism_exp_of_nilpotent_ad, -⟩⟩, -, -, extension_size_le⟩ := hR
  have hβ := g.beta_condition
  have hη := g.inv_sq_pos
  have hT := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  set h_loc_6903 : ℝ := (g.K : ℝ) * g.η with h_loc_12435
  have h_le_7190 : 0 ≤ h_loc_6903 := mul_nonneg (Nat.cast_nonneg _) hη.le
  have hle : g.β ≤ g.β * Real.exp h_loc_6903 := le_mul_of_one_le_right hβ.le (Real.one_le_exp h_le_7190)
  have key : ∀ τ k, ∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) / μ ≤ h_loc_6903 := by
    intro τ k
    have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp h_loc_6903)).indicator fun μ => μ⁻¹)
        (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
      exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc g.β (g.β * Real.exp h_loc_6903)) =>
        (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    calc ∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β (g.β * Real.exp h_loc_6903)).indicator (fun μ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (a τ k μ).2 (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : a τ k μ = 0
            · simp only [h, NNReal.coe_zero, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (hβ.trans hx.1).le) μ
            · have hmem : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i := by
                by_contra hno
                simp only [not_exists, not_and] at hno
                exact h ((h_mem_1067 τ).2.1.2 k μ hno)
              obtain ⟨i, h_loc_21171, hi⟩ := hmem
              have combine_arithmetic_bounds : μ ∈ Set.Ioc g.β (g.β * Real.exp h_loc_6903) := by
                refine ⟨lt_of_le_of_lt ?_ hi.1, hi.2.trans ?_⟩
                · exact le_mul_of_one_le_right hβ.le
                    (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
                · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
                  have : ((i : ℝ) + 1) ≤ g.K := by exact_mod_cast h_loc_21171
                  exact mul_le_mul_of_nonneg_right this hη.le
              rw [Set.indicator_of_mem combine_arithmetic_bounds]
              have hμ0 : (0 : ℝ) < μ := hμ
              have harnack_imaginary_part : (a τ k μ : ℝ) ≤ 1 := by exact_mod_cast (h_mem_1067 τ).2.2 k μ
              dsimp only
              rw [div_eq_mul_inv]
              calc (a τ k μ : ℝ) * μ⁻¹ ≤ 1 * μ⁻¹ := by gcongr
                _ = μ⁻¹ := one_mul _
      _ = h_loc_6903 := by
          rw [setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.2 (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hβ.le)),
            ← intervalIntegral.integral_of_le hle,
            integral_inv_of_pos hβ (mul_pos hβ (Real.exp_pos _)),
            mul_div_cancel_left₀ _ hβ.ne', Real.log_exp]
  have h_le_8038 : h_loc_6903 ≤ Real.log sc.T := by
    calc h_loc_6903 = Real.log (Real.exp h_loc_6903) := (Real.log_exp _).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos _) parabolic_lie_automorphism_exp_of_nilpotent_ad
  have h_le_5037 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have h_le_4108 : (m : ℝ) ≤ sc.T := by
    obtain ⟨P, hP⟩ := hS
    have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.seven_le_mem P hP
    have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
    have h_loc_3706 : 1 ≤ Real.log sc.Y := by
      have he : Real.exp 1 ≤ sc.Y := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log sc.Y := Real.log_le_log (Real.exp_pos _) he
    have hmn' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
    have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    calc (m : ℝ) ≤ sc.n := hmn'
      _ ≤ sc.n * Real.log sc.Y := le_mul_of_one_le_right form_nonneg_of_mem h_loc_3706
      _ ≤ sc.T := sc.log_bound_eq
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.card_eq_finrank_1, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have h_le_83 : 64 * (Fintype.card w.D : ℝ) ^ 2 ≤ sc.T := by
    set d : ℝ := (Fintype.card w.D : ℝ) with hd
    have h_le_860 : d ^ 10 ≤ sc.T := (pow_le_pow_left₀ (by linarith) hdc 10).trans extension_size_le
    rcases Nat.lt_or_ge (Fintype.card w.D) 2 with h2 | h2
    · have : Fintype.card w.D = 1 := by have := w.one_le_card_domain; omega
      rw [hd, this]
      norm_num
      linarith
    · have h2' : (2 : ℝ) ≤ d := by rw [hd]; exact_mod_cast h2
      have h_loc_9582 : (256 : ℝ) ≤ d ^ 8 := by
        calc (256 : ℝ) = 2 ^ 8 := by norm_num
          _ ≤ d ^ 8 := pow_le_pow_left₀ (by norm_num) h2' 8
      have : 64 * d ^ 2 ≤ d ^ 10 := by
        have has_deriv_at_linear_mul_difference : 0 ≤ d ^ 2 := sq_nonneg d
        calc 64 * d ^ 2 ≤ d ^ 8 * d ^ 2 := by nlinarith
          _ = d ^ 10 := by ring
      linarith
  have h_loc_2831 : 4 * (Fintype.card w.D : ℝ) * Real.log sc.T ≤ sc.T := by
    set d : ℝ := (Fintype.card w.D : ℝ) with hd
    have hs0 : 0 < Real.sqrt sc.T := Real.sqrt_pos.2 adj_101
    have exh_100 : Real.log sc.T ≤ 2 * Real.sqrt sc.T := by
      have h1 := Real.log_le_sub_one_of_pos hs0
      rw [Real.log_sqrt adj_101.le] at h1
      linarith
    have h_loc_9582 : 8 * d ≤ Real.sqrt sc.T := by
      have := Real.sqrt_le_sqrt h_le_83
      rwa [show 64 * d ^ 2 = (8 * d) ^ 2 by ring, Real.sqrt_sq (by linarith)] at this
    have hss : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt adj_101.le
    calc 4 * d * Real.log sc.T ≤ 4 * d * (2 * Real.sqrt sc.T) :=
          mul_le_mul_of_nonneg_left exh_100 (by linarith)
      _ = (8 * d) * Real.sqrt sc.T := by ring
      _ ≤ Real.sqrt sc.T * Real.sqrt sc.T := mul_le_mul_of_nonneg_right h_loc_9582 hs0.le
      _ = sc.T := hss
  have h_loc_13532 : ∀ τ, weight_family_integral m (a τ) ≤ sc.T * Real.log sc.T := by
    intro τ
    unfold weight_family_integral
    calc ∑ k ∈ Finset.range m, ∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) / μ
        ≤ ∑ _k ∈ Finset.range m, Real.log sc.T :=
          Finset.sum_le_sum fun k _ => (key τ k).trans h_le_8038
      _ = m * Real.log sc.T := by simp
      _ ≤ sc.T * Real.log sc.T := mul_le_mul_of_nonneg_right h_le_4108 h_le_5037
  unfold galois_weight_bound_2
  calc ∑ τ, weight_family_integral m (a τ) ≤ ∑ h_arg_5252 : L ≃ₐ[ℚ] L, sc.T * Real.log sc.T :=
        Finset.sum_le_sum fun τ _ => h_loc_13532 τ
    _ = (Fintype.card w.D : ℝ) * (sc.T * Real.log sc.T) := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    _ ≤ sc.T ^ 2 / 4 := by nlinarith

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.AdelicIntegration_5.valuation_sum_bound_1
