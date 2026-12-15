module

public import P.RecursiveDegreeScaleEstimate_M80571
public import P.ExistsResidueSpecialization_M80458

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.GaloisMeasure_9
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2
open com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2.PlaceIntegration_1 ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : BlowupSequenceOpenCover L)

theorem card_sq_le_scale : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
  have h2 : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast (E.p.1.P).2.two_le
  have h₁ : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by exact_mod_cast Nat.lt_two_pow_self
  have h₂ : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
    pow_le_pow_left₀ (by norm_num) h2 _
  linarith [E.pow_le]

theorem scale_y_nonneg_1 : 0 ≤ E.sc.Y := by
  obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (f := E.sc.ω.w) (by rw [E.sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
  exact (Nat.cast_nonneg _).trans (E.sc.exists_computable_growth_exponent P hP).2

theorem modulus_le_top_1 {m Q : ℕ} (hQ : E.RelativeDifferentialPointData m 0 Q) : Q ≤ E.top := by
  rcases hQ.2.2 with h | h
  · have h_le_468 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact (Nat.le_mul_of_pos_right Q h_le_468).trans h
  · exact h.le

theorem mul_log_le_pow_of_le {m Q : ℕ} [NeZero Q] (hQ : E.RelativeDifferentialPointData m 0 Q) :
    (Fintype.card E.w.D : ℝ) * Real.log Q ≤ 2 * E.Z ^ 6 := by
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hP : (1 : ℝ) ≤ E.P := by exact_mod_cast (E.p.1.P).2.one_lt.le
  have h_ne_zero_368 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_loc_18107 : (Q : ℝ) ≤ (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    have := modulus_le_top_1 E hQ
    unfold BlowupSequenceOpenCover.top at this
    exact_mod_cast this
  have h_loc_2990 : Real.log Q ≤ ⌈E.Z ^ 5⌉₊ * Real.log E.P := by
    rw [← Real.log_pow]; exact Real.log_le_log h_ne_zero_368 h_loc_18107
  have h_loc_24871 : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have h_loc_17006 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_loc_11775 : 0 ≤ Real.log E.P := Real.log_nonneg hP
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have hc : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hc0 : (0 : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := Nat.cast_nonneg _
  calc (Fintype.card E.w.D : ℝ) * Real.log Q ≤ Fintype.card E.w.D * (⌈E.Z ^ 5⌉₊ * Real.log E.P) :=
        mul_le_mul_of_nonneg_left h_loc_2990 has_matrix_derivative_at_ratio
    _ = ⌈E.Z ^ 5⌉₊ * (Fintype.card E.w.D * Real.log E.P) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hc (h_loc_24871.trans h_loc_17006) (by positivity) (by positivity)
    _ ≤ 2 * E.Z ^ 6 := by
        have h5 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ (by linarith)
        nlinarith [show E.Z ^ 6 = E.Z ^ 5 * E.Z by ring]

theorem single_exception_card_bound {ι : Type} [Fintype ι] [DecidableEq ι] {κ m Q : ℕ} {q : ι → ℕ} [∀ z, NeZero (q z)]
    {x y : ι} (hQ : E.RelativeDifferentialPointData m 0 Q) (hq : ∀ z, z ≠ x → q z = Q) (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ)
    (hZT : E.Z ^ (κ + 7) ≤ E.sc.T) :
    (Fintype.card (ultrafilter_pair_space E.w q x y) : ℝ) ≤ Real.exp E.sc.T := by
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have hfac : ∀ γ : FiniteSystemHypotheses x y, (Fintype.card (mem_of_coordinate_extension E.w.D (q γ.1)) : ℝ) ≤ Real.exp (2 * E.Z ^ 6) := by
    intro γ
    have hQ' : NeZero Q := ⟨by rw [← hq γ.1 γ.2.1]; exact NeZero.ne _⟩
    have he : q γ.1 = Q := hq γ.1 γ.2.1
    refine card_coordinate_extension_le_exp ?_
    rw [he]
    exact mul_log_le_pow_of_le E hQ
  have h_mem_588 : (Fintype.card (FiniteSystemHypotheses x y) : ℝ) ≤ E.Z ^ κ :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hι
  rw [Fintype.card_pi]
  push_cast
  calc (∏ γ : FiniteSystemHypotheses x y, (Fintype.card (mem_of_coordinate_extension E.w.D (q γ.1)) : ℝ)) ≤ ∏ h_arg_7046 : FiniteSystemHypotheses x y, Real.exp (2 * E.Z ^ 6) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun γ _ => hfac γ)
    _ = Real.exp (Fintype.card (FiniteSystemHypotheses x y) * (2 * E.Z ^ 6)) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
    _ ≤ Real.exp E.sc.T := by
        refine Real.exp_le_exp.mpr ?_
        calc (Fintype.card (FiniteSystemHypotheses x y) : ℝ) * (2 * E.Z ^ 6) ≤ E.Z ^ κ * (E.Z * E.Z ^ 6) :=
              mul_le_mul h_mem_588 (by nlinarith [pow_pos (by linarith : (0:ℝ) < E.Z) 6]) (by positivity) (by positivity)
          _ = E.Z ^ (κ + 7) := by ring
          _ ≤ E.sc.T := hZT

theorem beta_le_measure_scale_1 (j : ℕ) : E.g.β ≤ E.measure_scale_2 j := by
  have h_ne_zero_1056 : 0 < E.g.β := E.g.beta_condition
  unfold BlowupSequenceOpenCover.measure_scale_2
  exact le_mul_of_one_le_right h_ne_zero_1056.le (Real.one_le_exp (mul_nonneg (by positivity) E.g.inv_sq_pos.le))

theorem arithmetic_measure_constant_bounds : 0 < E.arithmetic_measure_constant ∧ E.arithmetic_measure_constant ≤ 1 / 50 := by
  have hη := E.g.inv_sq_pos
  have hN1 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.two_le_threshold
  have h_le_4474 := E.mul_eta_le
  unfold BlowupSequenceOpenCover.arithmetic_measure_constant
  constructor
  · exact mul_pos (by linarith) hη
  · have : ((E.N₁ : ℝ) - 1) * E.g.η ≤ E.N₁ * E.g.η := mul_le_mul_of_nonneg_right (by linarith) hη.le
    linarith

theorem exp_factor_le_scale_sq {j₁ : ℕ} (hj : j₁ < E.preserves_product_and_polynomial) (hZT : E.Z ≤ E.sc.T) :
    E.measure_scale_2 j₁ * Real.exp E.arithmetic_measure_constant ≤ E.g.β * E.sc.T ^ 2 := by
  have hη := E.g.inv_sq_pos
  have h_ne_zero_1056 : 0 < E.g.β := E.g.beta_condition
  have pol_110 : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.hundred_le_thirtieth_power]
  have hK : (E.g.K : ℝ) = E.N₁ * E.preserves_product_and_polynomial := by exact_mod_cast E.canonical_order_change_frame
  have h_loc_17870 : (j₁ : ℝ) + 1 ≤ E.preserves_product_and_polynomial := by exact_mod_cast hj
  have lie_103 : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have coefficient_linear_map_3 : (j₁ : ℝ) * E.N₁ + (E.N₁ - 1) ≤ E.N₁ * E.preserves_product_and_polynomial := by nlinarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (j₁ : ℝ) * E.N₁ * E.g.η + E.arithmetic_measure_constant ≤ E.g.K * E.g.η := by
    unfold BlowupSequenceOpenCover.arithmetic_measure_constant
    rw [hK]
    have := mul_le_mul_of_nonneg_right coefficient_linear_map_3 hη.le
    linarith
  have h_le_363 : Real.exp (E.g.K * E.g.η) ≤ E.sc.T := E.exp_le_pow_mul_exp.trans hZT
  calc E.measure_scale_2 j₁ * Real.exp E.arithmetic_measure_constant = E.g.β * Real.exp ((j₁ : ℝ) * E.N₁ * E.g.η + E.arithmetic_measure_constant) := by
        rw [BlowupSequenceOpenCover.measure_scale_2, Real.exp_add]; ring
    _ ≤ E.g.β * Real.exp (E.g.K * E.g.η) := by gcongr
    _ ≤ E.g.β * E.sc.T := by gcongr
    _ ≤ E.g.β * E.sc.T ^ 2 := by
        gcongr
        calc E.sc.T = E.sc.T * 1 := (mul_one _).symm
          _ ≤ E.sc.T * E.sc.T := by gcongr
          _ = E.sc.T ^ 2 := (sq _).symm

theorem exp_measure_constant_le {k : ℝ} (hk : 2 ≤ k) : Real.exp E.arithmetic_measure_constant ≤ k * (1 - 1 / E.sc.T) := by
  obtain ⟨hlo_200, level_ne_one⟩ := arithmetic_measure_constant_bounds E
  have hT := E.sc.hundred_le_thirtieth_power
  have he := Real.add_one_le_exp (-E.arithmetic_measure_constant)
  have hep := Real.exp_pos E.arithmetic_measure_constant
  have hmul : Real.exp E.arithmetic_measure_constant * Real.exp (-E.arithmetic_measure_constant) = 1 := by rw [← Real.exp_add]; simp
  have h1 : Real.exp E.arithmetic_measure_constant ≤ 50 / 49 := by nlinarith
  have hTi : 1 / E.sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
  have h3 : 2 * (1 - 1 / E.sc.T) ≤ k * (1 - 1 / E.sc.T) := mul_le_mul_of_nonneg_right hk (by linarith)
  linarith

end ExtendedRiemannHypothesis_1.GaloisMeasure_9

end
