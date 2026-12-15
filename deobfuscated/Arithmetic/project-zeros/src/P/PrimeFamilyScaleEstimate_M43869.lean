module

public import P.PolynomialLocusNormSumBound_M98809
public import P.ScaledEntropyErrorLeInvPow_M44968
public import P.MatrixBoundsOfEntrywiseApprox_M59184

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ResiduePermutation

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {Dg : CommonMeasureFamily W}

theorem prime_family_scale_estimate (OrthogonalMatrixSplitting : DerivationEmbeddingInvariance Dg) {n : ℕ} {σ Δ : Type} [Fintype σ] [DecidableEq σ]
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, com_125.nonnegative_function_family_bound n (A α)) {ϱ : ℝ≥0} (h_loc_1054 : ∀ α, ∀ μ ∈ ima_100 p, A α 0 μ ≤ ϱ)
    {S : ℝ} (hS : 100 ≤ S) (h_le_309 : (ϱ : ℝ) ≤ S) {F f : characteristic_locus → σ → ZMod (p ^ n)} (hF : siegel_uniformization_1 F) {V : characteristic_locus → Δ}
    (hV : Loc V) (hf : observable_relation f V) (exh_100 : Real.log (Fintype.card (σ → ZMod (p ^ n))) ≤ S ^ 2)
    (hpr : thi_100 (fun ω => F ω ≠ f ω) ≤ S ^ (-77 : ℝ)) :
    ∃ y₀ : W.M.F, bou_100 V y₀ ∧ dist (com_125.Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n A F) y₀ ≤ S ^ (-13 : ℝ) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  set J : ℝ := S ^ 25 with h_loc_2352
  have h_loc_16021 : 0 < J := by positivity
  have blo_104 : 2 ≤ (⟨J, 0⟩ : Sc).J := by
    show (2 : ℝ) ≤ S ^ 25
    have : S ≤ S ^ 25 := by
      calc S = S ^ 1 := (pow_one S).symm
        _ ≤ S ^ 25 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have hl : Real.log (Fintype.card (σ → ZMod (p ^ n))) ≤ (⟨J, 0⟩ : Sc).J := by
    show _ ≤ S ^ 25
    exact exh_100.trans (pow_le_pow_right₀ hS1 (by norm_num))
  have h_loc_16413 : observable_family_close 0 (com_125.Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n A) fun E => ϱ • witt_lift_matrix_condition W E :=
    Ari_102.PrimeLocalAnalysis.valuation_le_iff_inv_mul_mem_comap.1 (com_125.Cone.family_le_scaled_matrix OrthogonalMatrixSplitting hA h_loc_1054)
  have h_loc_14839 : S ^ (-77 : ℝ) = (S ^ 77)⁻¹ := by
    rw [Real.rpow_neg hS0.le, ← Real.rpow_natCast]
    norm_num
  have hτ : S ^ (-77 : ℝ) + S ^ (-77 : ℝ) ≤ (⟨J, 0⟩ : Sc).J⁻¹ ^ 3 := by
    show _ ≤ (S ^ 25)⁻¹ ^ 3
    rw [h_loc_14839, inv_pow, ← pow_mul]
    have h2 : (2 : ℝ) ≤ S ^ 2 := by nlinarith
    have hp : (0 : ℝ) < S ^ 75 := by positivity
    have e : (S ^ 77 : ℝ) = S ^ 75 * S ^ 2 := by rw [← pow_add]
    rw [e, ← two_mul, mul_inv, show (25 * 3 : ℕ) = 75 by norm_num]
    have : (S ^ 2)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2
    have hi : 0 < (S ^ 75)⁻¹ := by positivity
    nlinarith
  have h_loc_19040 := ModularMeasure_3.filtration_distance_bound (s := ⟨J, 0⟩) blo_104 hl (com_125.Cone.equivariant_of_nonnegative_bounds OrthogonalMatrixSplitting hA).eqv h_loc_16413 hF hV hf hpr hτ
  refine ⟨filtration_level_condition_bounded_filtration_map V (com_125.Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n A F), ModularMeasure_3.bounded_filtration_map_mem V _, h_loc_19040.trans ?_⟩
  have ha0 : (0 : ℝ) ≤ J⁻¹ ^ 3 := by positivity
  have harnack_imaginary_part : J⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have h_loc_10850 := com_125.bin_entropy_le_three_mul_rpow ha0 harnack_imaginary_part
  have hr : (J⁻¹ ^ 3) ^ ((3 : ℝ) / 4) ≤ (J⁻¹ ^ 3) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) harnack_imaginary_part (by norm_num)
  have h23 : (J⁻¹ ^ 3) ^ ((2 : ℝ) / 3) = J⁻¹ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h_le_2654 : J⁻¹ ^ 3 * J = J⁻¹ ^ 2 := by
    field_simp
  have h_le_4696 : ModularMeasure_3.exists_integral_lift_of_integer ⟨J, 0⟩ ≤ 2 * J⁻¹ := by
    unfold ModularMeasure_3.exists_integral_lift_of_integer
    show √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * J) ≤ 2 * J⁻¹
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h13 : S ^ (-13 : ℝ) = (S ^ 13)⁻¹ := by
    rw [Real.rpow_neg hS0.le, ← Real.rpow_natCast]
    norm_num
  rw [h13]
  have h_loc_18401 : (0 : ℝ) ≤ ϱ := ϱ.2
  have exists_square_parameter_configuration : 2 * 0 + 4 * (ϱ : ℝ) * ModularMeasure_3.exists_integral_lift_of_integer ⟨J, 0⟩ ≤ 8 * S * J⁻¹ := by
    have := mul_le_mul h_le_309 h_le_4696 (ModularMeasure_3.integral_lift_nonneg _) hS0.le
    nlinarith
  refine exists_square_parameter_configuration.trans ?_
  rw [h_loc_2352, show (S ^ 25 : ℝ) = S ^ 13 * S ^ 12 by rw [← pow_add], mul_inv]
  have h12 : 8 * S ≤ S ^ 12 := by
    have : S ^ 2 ≤ S ^ 12 := pow_le_pow_right₀ hS1 (by norm_num)
    nlinarith
  have hi : 0 < (S ^ 13)⁻¹ := by positivity
  have h_loc_21295 : 0 < S ^ 12 := by positivity
  calc 8 * S * ((S ^ 13)⁻¹ * (S ^ 12)⁻¹) = (S ^ 13)⁻¹ * (8 * S / S ^ 12) := by ring
    _ ≤ (S ^ 13)⁻¹ * 1 := by
        gcongr
        rw [div_le_one h_loc_21295]
        exact h12
    _ = (S ^ 13)⁻¹ := mul_one _

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ResiduePermutation
