module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.ProfileComparisonSelfLe_M45505

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_sq_le_scale (E : BlowupSequenceOpenCover L) : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
  have h5 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
    have := E.five_le_of_matrix_bound
    exact_mod_cast (by omega : 2 ≤ (E.p.1.P : ℕ))
  have h1 : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by exact_mod_cast Nat.lt_two_pow_self
  have h2 := pow_le_pow_left₀ (by norm_num) h5 (Fintype.card E.w.D)
  linarith [E.pow_le]

theorem card_automorphisms_le_weight (E : BlowupSequenceOpenCover L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
  have h1 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, ← NumberField.RingOfIntegers.rank,
      Module.finrank_eq_card_basis (E.w.is_transcendence_basis_sum_elim 1)]
  rw [h1]
  exact card_sq_le_scale E

theorem galois_self_pairing_le_cube : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m : ℕ) (a : galois_weight_type L), galois_weight_type.power_series_evaluation_condition E.g m a → (m : ℝ) ≤ E.Z → galois_weight_pairing_2 m a a ≤ E.Z ^ 3 := by
  refine ⟨0, fun E _ m a ha hm => ?_⟩
  have h_loc_12435 : (E.g.K : ℝ) * E.g.η ≤ E.Z := by
    have := Real.add_one_le_exp ((E.g.K : ℝ) * E.g.η)
    linarith [E.exp_le_pow_mul_exp]
  have h_le_7190 : 0 ≤ (E.g.K : ℝ) * E.g.η := mul_nonneg (Nat.cast_nonneg _) E.g.inv_sq_pos.le
  have int_109 : 0 ≤ E.Z := by linarith [E.number_field_measure_eq]
  calc galois_weight_pairing_2 m a a = ∑ τ, profile_comparison m (a τ) (a τ) := rfl
    _ ≤ ∑ h_arg_5252 : L ≃ₐ[ℚ] L, (m : ℝ) * (E.g.K * E.g.η) :=
        Finset.sum_le_sum fun τ _ => profile_comparison_self_le_2 (ha τ).2.1 (ha τ).2.2 (ha τ).1.1
    _ = Fintype.card (L ≃ₐ[ℚ] L) * ((m : ℝ) * (E.g.K * E.g.η)) := by simp
    _ ≤ E.Z * (E.Z * E.Z) :=
        mul_le_mul (card_automorphisms_le_weight E) (mul_le_mul hm h_loc_12435 h_le_7190 int_109) (mul_nonneg (Nat.cast_nonneg _) h_le_7190) int_109
    _ = E.Z ^ 3 := by ring

theorem abs_le_exp_sqrt_of_log {x Z : ℝ} (h : Real.log x ≤ Real.sqrt Z) : |x| ≤ Real.exp (Real.sqrt Z) := by
  rcases eq_or_ne x 0 with hx | hx
  · rw [hx, abs_zero]
    exact (Real.exp_pos _).le
  · rw [← Real.exp_log (abs_pos.2 hx), Real.log_abs]
    exact Real.exp_le_exp.2 h

theorem exists_uniform_encoding_bounds : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m : ℕ) (a : galois_weight_type L), 1 ≤ m → m ≤ E.sc.n → (m : ℝ) ≤ E.Z → galois_weight_type.power_series_evaluation_condition E.g m a → E.EncodingSizeBounds m a E.top := by
  refine ⟨8, fun E hE m a h1 h2 h3 ha => ⟨h1, h2, h3, ha, ?_, ?_⟩⟩
  · have int_109 : 100 ≤ E.Z := E.number_field_measure_eq
    have hY := abs_le_exp_sqrt_of_log E.parameter_eq
    have hlo := abs_le_exp_sqrt_of_log E.parameter_eq_2
    have hs : Real.sqrt E.Z ≤ E.Z := by
      calc Real.sqrt E.Z ≤ Real.sqrt (E.Z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = E.Z := Real.sqrt_sq (by linarith)
    have hle : E.sc.Y ^ m * E.sc.lo ≤ Real.exp ((m + 1) * Real.sqrt E.Z) := by
      calc E.sc.Y ^ m * E.sc.lo ≤ |E.sc.Y ^ m * E.sc.lo| := le_abs_self _
        _ = |E.sc.Y| ^ m * |E.sc.lo| := by rw [abs_mul, abs_pow]
        _ ≤ Real.exp (Real.sqrt E.Z) ^ m * Real.exp (Real.sqrt E.Z) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hY m) hlo (abs_nonneg _) (by positivity)
        _ = Real.exp ((m + 1) * Real.sqrt E.Z) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            ring_nf
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : (m + 1) * Real.sqrt E.Z ≤ ⌈2 * E.Z ^ 2⌉₊ := by
      have := Real.sqrt_nonneg E.Z
      calc (m + 1) * Real.sqrt E.Z ≤ (E.Z + E.Z) * E.Z := mul_le_mul (by linarith) hs this (by linarith)
        _ = 2 * E.Z ^ 2 := by ring
        _ ≤ ⌈2 * E.Z ^ 2⌉₊ := Nat.le_ceil _
    have hN : ⌈2 * E.Z ^ 2⌉₊ ≤ ⌈E.Z ^ 5⌉₊ := by
      apply Nat.ceil_mono
      have h_loc_24669 : E.Z ^ 2 * 2 ≤ E.Z ^ 2 * E.Z ^ 3 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      nlinarith
    have hP : (3 : ℝ) ≤ (E.P : ℝ) := by
      have h5 : 5 ≤ E.P := E.five_le_of_matrix_bound
      exact_mod_cast (by omega : 3 ≤ E.P)
    calc E.sc.Y ^ m * E.sc.lo ≤ Real.exp ((m + 1) * Real.sqrt E.Z) := hle
      _ ≤ Real.exp (⌈2 * E.Z ^ 2⌉₊ : ℕ) := Real.exp_le_exp.2 parabolic_lie_automorphism_exp_of_nilpotent_ad
      _ = Real.exp 1 ^ ⌈2 * E.Z ^ 2⌉₊ := (Real.exp_one_pow _).symm
      _ ≤ 3 ^ ⌈2 * E.Z ^ 2⌉₊ := pow_le_pow_left₀ (Real.exp_pos _).le
          (Real.exp_one_lt_d9.le.trans (by norm_num)) _
      _ ≤ (E.P : ℝ) ^ ⌈2 * E.Z ^ 2⌉₊ := pow_le_pow_left₀ (by norm_num) hP _
      _ ≤ (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := pow_le_pow_right₀ (by linarith) hN
      _ = (E.top : ℝ) := by rw [BlowupSequenceOpenCover.top, Nat.cast_pow]
  · have int_109 : 100 ≤ E.Z := E.number_field_measure_eq
    have hT : E.Z ^ 8 ≤ E.sc.T := hE.2.1
    have h5 : 5 ≤ E.P := E.five_le_of_matrix_bound
    have hP0 : (0 : ℝ) < E.P := by exact_mod_cast (by omega : 0 < E.P)
    have hP1 : (1 : ℝ) ≤ E.P := by exact_mod_cast (by omega : 1 ≤ E.P)
    have h_loc_24871 : Real.log E.Z ≤ E.Z := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < E.Z)
      linarith
    have h_le_5478 : 0 ≤ Real.log E.Z := Real.log_nonneg (by linarith)
    have hD : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos hP0 _) E.pow_le
    have hc : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
      rw [BlowupSequenceOpenCover.top, Nat.cast_pow, Real.log_pow]
    rw [htop]
    calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z :=
          mul_le_mul hc (hD.trans h_loc_24871) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1))
            (by positivity)
      _ ≤ E.Z ^ 8 := by
          have e1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
          have e0 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
          have e2 : E.Z ^ 2 * E.Z ^ 6 = E.Z ^ 8 := by ring
          have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_right e0 (by positivity : (0 : ℝ) ≤ E.Z ^ 6)
          have spe_100 : (E.Z ^ 5 + 1) * E.Z = E.Z ^ 6 + E.Z := by ring
          linarith
      _ ≤ E.sc.T := hT

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_1

end
