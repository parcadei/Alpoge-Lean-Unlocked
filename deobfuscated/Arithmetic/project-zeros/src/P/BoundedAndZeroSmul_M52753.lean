module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.ResidueReindexOfCoordinateAgreement_M27845
public import P.BilinearFormLowerBound_M42036
public import P.PolarFamilyComparison_M02951
public import P.ProfileComparisonSelfLe_M45505

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisLogMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem valuation_square_log_bound {K : Type} [Field K] (W : NormalizedMeasureAction K) {Γ Δ : Type} [Fintype Γ] {V : characteristic_locus → Γ} (hV : siegel_uniformization_1 V)
    {Z : characteristic_locus → Δ} (int_109 : observable_relation Z V) : isi_100 (witt_lift_matrix_condition W Z) ^ 2 ≤ Real.log (Fintype.card Γ) := by
  rw [local_value_sq_eq (hV.1.smooth_curve_pair_function int_109)]
  exact (entropy_le_of_observable hV.1 int_109).trans_eq hV.H

theorem uniform_polar_family_estimate (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : ι → Type}
    [∀ i, Fintype (Γ i)] {X : ∀ i, characteristic_locus → Γ i} (hX : siegel_uniformization_1 (fun o i => X i o)) (y : ι → w.W.M.F)
    (hy : ∀ i, mem_polar_cone_1 (y i)) (hf : ∀ i, bou_100 (X i) (y i)) :
    isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ y) ^ 2 = ∑ i, isi_100 (y i) ^ 2 := by
  have h := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.polar_family_comparison_1 hX y y hy hy hf hf
  simpa only [pairing_self_eq_norm_sq] using h

theorem bounded_and_zero_smul (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) {Δ : Type} {Z : characteristic_locus → Δ} {x : w.W.M.F} (hx : bou_100 Z x) (c : ℝ≥0) :
    bou_100 Z (c • x) := by
  intro g hg
  rw [smul_comm, hx g hg]

theorem diagonal_profile_bound {g : FiniteSetWithZeroAndFinset} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ht : g.is_ball_bound a) (hm : ∀ k, Measurable (a k))
    (c : ℝ≥0) (h1 : ∀ k μ, c * a k μ ≤ 1) : (c : ℝ) ^ 2 * profile_comparison n a a ≤ n * (g.K * g.η) := by
  have hb : g.is_ball_bound (fun k μ => c * a k μ) :=
    ⟨fun k i hi μ hμ μ' hμ' => by simp only [ht.1 k i hi μ hμ μ' hμ'], fun k μ hμ => by simp [ht.2 k μ hμ]⟩
  have h := profile_comparison_self_le_2 (n := n) hb h1 (fun k => (hm k).const_mul c)
  have he : profile_comparison n (fun k μ => c * a k μ) (fun k μ => c * a k μ) = (c : ℝ) ^ 2 * profile_comparison n a a := by
    unfold profile_comparison
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_const_mul]
    congr 1
    funext μ
    push_cast
    ring
  linarith

theorem frame_evaluation_bound (E : BlowupSequenceOpenCover L) (hc : 4 ≤ E.nat_matrix_to_real) (hZT : E.Z ≤ E.sc.T) {m q : ℕ} [NeZero q] {s : ℝ}
    (hs : 0 < s) {v : BlowupSequenceOpenCover.PrimeSumParameters_1 L} (hon : galois_weight_type.power_series_evaluation_condition E.g m (E.frame_vanishing_and_independence v)) (hm1 : 1 ≤ m) (hmn : m ≤ E.sc.n)
    (hAv : ∀ τ j k, (E.A : ℝ) * v τ j k ≤ s) (h_loc_19268 : E.g.β ≤ s) (hq : SmallRangeSequence E.w E.sc m q)
    {X : characteristic_locus → mem_of_coordinate_extension E.w.D q} (hX : siegel_uniformization_1 X) :
    isi_100 (E.A • E.ℛ.pow_100 (E.frame_vanishing_and_independence v) q X) ^ 2 ≤
      s ^ 2 * (Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log E.Z + 1) := by
  have global_bound_of_local_estimates : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (E.frame_vanishing_and_independence v) := ⟨hm1, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, hon⟩
  have h1 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.siegel_coordinate_bound E.ℛ (by omega) (by omega) global_bound_of_local_estimates global_bound_of_local_estimates hq hX
  rw [pairing_self_eq_norm_sq] at h1
  have h_loc_21736 := (abs_le.mp h1).2
  have h_diff : (0 : ℝ) < E.Z := by linarith [E.number_field_measure_eq]
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have h_ne_zero_861 : (0 : ℝ) ≤ E.A := (E.A).2
  have h_loc_12435 : (E.g.K : ℝ) * E.g.η ≤ Real.log E.Z := (Real.le_log_iff_exp_le h_diff).2 E.exp_le_pow_mul_exp
  have h_loc_3952 : (E.A : ℝ) ^ 2 * galois_weight_pairing_2 m (E.frame_vanishing_and_independence v) (E.frame_vanishing_and_independence v) ≤
      s ^ 2 * (Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log E.Z) := by
    unfold galois_weight_pairing_2
    rw [Finset.mul_sum]
    have hτ : ∀ τ : L ≃ₐ[ℚ] L, (E.A : ℝ) ^ 2 * profile_comparison m (E.frame_vanishing_and_independence v τ) (E.frame_vanishing_and_independence v τ) ≤
        s ^ 2 * (m * Real.log E.Z) := by
      intro τ
      set c : ℝ≥0 := E.A / s.toNNReal with h_arg_12545
      have h_loc_16502 : (c : ℝ) = E.A / s := by
        rw [h_arg_12545, NNReal.coe_div, Real.coe_toNNReal _ hs.le]
      have hle : ∀ k μ, c * E.frame_vanishing_and_independence v τ k μ ≤ 1 := by
        intro k μ
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, h_loc_16502, NNReal.coe_one, div_mul_eq_mul_div,
          div_le_one hs]
        by_cases hμ : ∃ j < E.preserves_product_and_polynomial, μ ∈ E.real_slice j
        · obtain ⟨j, hj, h_loc_6509⟩ := hμ
          rw [BlowupSequenceOpenCover.NumberFieldMeasure_3.frame_evaluation_eq E v hj h_loc_6509]
          exact hAv τ j k
        · push_neg at hμ
          rw [BlowupSequenceOpenCover.NumberFieldMeasure_3.frame_zero_outside_slices E v hμ]
          simp [hs.le]
      have hg := diagonal_profile_bound (n := m) (hon τ).2.1 (hon τ).1.1 c hle
      rw [h_loc_16502, div_pow] at hg
      have det_eq_weight_two_minor : (0 : ℝ) < s ^ 2 := by positivity
      have h_loc_22619 : (m : ℝ) * (E.g.K * E.g.η) ≤ m * Real.log E.Z :=
        mul_le_mul_of_nonneg_left h_loc_12435 (Nat.cast_nonneg _)
      have : (E.A : ℝ) ^ 2 * profile_comparison m (E.frame_vanishing_and_independence v τ) (E.frame_vanishing_and_independence v τ) ≤ s ^ 2 * (m * (E.g.K * E.g.η)) := by
        have := mul_le_mul_of_nonneg_left hg det_eq_weight_two_minor.le
        rw [div_mul_eq_mul_div, mul_div_assoc', mul_div_cancel_left₀ _ det_eq_weight_two_minor.ne'] at this
        linarith
      linarith [mul_le_mul_of_nonneg_left h_loc_22619 det_eq_weight_two_minor.le]
    calc ∑ τ, (E.A : ℝ) ^ 2 * profile_comparison m (E.frame_vanishing_and_independence v τ) (E.frame_vanishing_and_independence v τ)
        ≤ ∑ h_arg_5252 : L ≃ₐ[ℚ] L, s ^ 2 * (m * Real.log E.Z) := Finset.sum_le_sum fun τ _ => hτ τ
      _ = s ^ 2 * (Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log E.Z) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hlo_101 : (E.A : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2) ≤ s ^ 2 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
    have h_ne_zero_1056 : 0 ≤ E.g.β := E.g.beta_condition.le
    have hA : (E.A : ℝ) ≤ E.g.β * E.sc.T := by
      have : (E.A : ℝ) = max (E.g.β * E.Z) 0 := rfl
      rw [this]
      exact max_le (mul_le_mul_of_nonneg_left hZT h_ne_zero_1056) (by positivity)
    have integral_base_eq : E.sc.T ^ 4 ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ pol_110 hc
    have h_mem_894 : (0 : ℝ) < E.sc.T ^ E.nat_matrix_to_real := by positivity
    have lie_bracket_eq_zero_of_ne : E.sc.e * E.sc.T ^ 4 ≤ 1 := by
      calc E.sc.e * E.sc.T ^ 4 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ E.nat_matrix_to_real :=
            mul_le_mul he integral_base_eq (by positivity) (inv_nonneg.mpr h_mem_894.le)
        _ = 1 := inv_mul_cancel₀ h_mem_894.ne'
    have he0 : 0 ≤ E.sc.e := E.sc.ramification_index_pos.le
    calc (E.A : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2) ≤ (E.g.β * E.sc.T) ^ 2 * (E.sc.e * E.sc.T ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_ne_zero_861 hA 2) (by positivity)
      _ = E.g.β ^ 2 * (E.sc.e * E.sc.T ^ 4) := by ring
      _ ≤ E.g.β ^ 2 * 1 := mul_le_mul_of_nonneg_left lie_bracket_eq_zero_of_ne (by positivity)
      _ ≤ s ^ 2 := by rw [mul_one]; exact pow_le_pow_left₀ h_ne_zero_1056 h_loc_19268 2
  rw [gauss_valuation_smul, mul_pow]
  have hA2 : (0 : ℝ) ≤ (E.A : ℝ) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left h_loc_21736 hA2
  nlinarith [this, h_loc_3952, hlo_101]

theorem uniformization_weighted_bound {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] (x y : X) :
    isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  have h := norm_add_sq_1 x y
  have hi := (abs_le.mp (abs_bilinear_form_le_1 x y)).2
  nlinarith [matrix_norm_nonneg (x ⊞₂ y), matrix_norm_nonneg x, matrix_norm_nonneg y]

end ExtendedRiemannHypothesis_1.GaloisLogMeasure

end
