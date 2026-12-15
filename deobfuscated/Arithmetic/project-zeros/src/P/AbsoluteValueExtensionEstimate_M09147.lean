module

public import P.FiniteMeasureScaleBounds_M03453
public import P.ExistsChartForParameterFiber_M97304
public import P.NegMulErrorBound_M48366
public import P.FiltrationEstimateOfIndep_M23301
public import P.ProfileComparisonNonneg_M16642
public import P.LocalSizeAddLe_M30703
public import P.UniformizationProjectiveTransform_M83414
public import P.InvariantPairEstimate_M07945

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

def finite_scale_integral_condition : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_arg_10194 US zc : ℝ} {h_loc_22155 Q₂ Q q₁ measure_index_size : ℕ} [NeZero h_loc_22155] [NeZero Q₂] [NeZero Q] [NeZero q₁] [NeZero measure_index_size],
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q₂ ≤ h_loc_22155 → h_arg_10194 ≤ Real.log h_loc_22155 → Real.log h_loc_22155 + 10 * Real.log sc.T ≤ US →
    Real.log Q ≤ US → zc ≤ Real.log q₁ → Real.log q₁ ≤ z →
    ∀ J₂ : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc h_loc_22155 ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η),
      ∀ ζ : ∀ x : AdmissibleScale Φ β r, ResidueCellEstimate w sc q₁ ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η), (∀ x, prime_power_residue_family_condition.ResidueMomentBounds (ζ x)) →
        ∀ (v : Fin 3) (A : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂) (B' : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q)
          (Z : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size), siegel_uniformization_1 (fun o => (A o, (B' o, Z o))) →
          isi_100 ((change_box_modulus (some (projective_residue_finset v)) Q₂ (Inv_100.wei_100 fun x => (J₂ x).toEquivariantApproximation.toInv_100)).Y A) ^ 2 ≤ C * sc.T ^ (1 / 1000 : ℝ) * (Fintype.card (AdmissibleScale Φ β r) : ℝ) ∧
            isi_100 ((change_box_modulus (some (projective_residue_finset v)) measure_index_size (Inv_100.wei_100 fun x => (ζ x).toInv_100)).Y Z) ^ 2 ≤ C * sc.T ^ (1 / 1000 : ℝ) * (Fintype.card (AdmissibleScale Φ β r) : ℝ) ∧
            isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ^ 2 ≤ C * sc.T ^ (1 / 1000 : ℝ) * (Fintype.card (AdmissibleScale Φ β r) : ℝ)

namespace LogarithmicIntegral

theorem integral_bound_of_scale_bounds {c : ℕ} {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer : ℕ} [NeZero RationalGradedStabilizer]
    (hR : FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0)
    (J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)) :
    (∑ x : AdmissibleScale Φ β r, profile_comparison sc.n ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)) ≤
      Θ * (Fintype.card (AdmissibleScale Φ β r) : ℝ) := by
  obtain ⟨X, Y, hXY, -⟩ := com_125.PrimeDistribution_10.exists_uniform_local_pair RationalGradedStabilizer RationalGradedStabilizer
  have hX : siegel_uniformization_1 X := Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.exists_level_three_translate hXY
  calc (∑ x : AdmissibleScale Φ β r, profile_comparison sc.n ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η))
        ≤ ∑ _x : AdmissibleScale Φ β r, Θ :=
        Finset.sum_le_sum fun x _ => (ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.IntegrableFunctions_9.profile_comparison_self_le_1 (J x) hX).trans hR.env.log_scale_1
    _ = Θ * (Fintype.card (AdmissibleScale Φ β r) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl


theorem specialized_height_smul {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] (c : ℝ≥0) (y : Inv_100 w Γ) :
    specialized_height_data (Inv_100.smul c y) = c * specialized_height_data y := by
  unfold specialized_height_data
  split_ifs with h
  · exact gauss_valuation_smul _ _
  · simp

theorem specialized_height_nonneg_1 {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] (y : Inv_100 w Γ) : 0 ≤ specialized_height_data y := by
  unfold specialized_height_data
  split_ifs
  · exact matrix_norm_nonneg _
  · exact le_refl _

theorem height_change_box_modulus {w : com_125.FlatUltrafilterModel} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {q measure_index_size : ℕ} [NeZero q]
    [NeZero measure_index_size] (v : Fin 3) (P : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => q)) :
    specialized_height_data (change_box_modulus (β := β) (some (projective_residue_finset v)) measure_index_size P) ≤ specialized_height_data P := by
  unfold change_box_modulus
  rw [specialized_height_smul]
  have h1 := complex_period_condition.height_coordinate_factor_le (q' := fun _ : AdmissibleScale Φ β r => measure_index_size) (some (projective_residue_finset v)) (2 * r : ℝ≥0)
    (Inv_100.smul (scale_threshold β r : ℝ≥0) P)
  rw [specialized_height_smul] at h1
  by_cases hρ : (scale_threshold β r : ℝ≥0) = 0
  · rw [hρ, inv_zero, NNReal.coe_zero, zero_mul]
    exact specialized_height_nonneg_1 _
  · calc ((scale_threshold β r : ℝ≥0)⁻¹ : ℝ≥0) * specialized_height_data _ ≤ ((scale_threshold β r : ℝ≥0)⁻¹ : ℝ≥0) * ((scale_threshold β r : ℝ≥0) * specialized_height_data P) :=
          mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
      _ = specialized_height_data P := by
          rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]

theorem uniform_integral_comparison {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ x, NeZero (q x)]
    (F : ∀ x, Inv_100 w (ZMod (q x))) (b : σ → ℝ) (analytic_polynomial_condition_of_special_linear : ∀ x, 0 ≤ b x)
    (hb : ∀ x (X : characteristic_locus → ZMod (q x)), siegel_uniformization_1 X → isi_100 ((F x).Y X) ^ 2 ≤ b x) :
    specialized_height_data (Inv_100.wei_100 F) ^ 2 ≤ ∑ x, b x := by
  have hlo_118 : 0 ≤ ∑ x, b x := Finset.sum_nonneg fun x _ => analytic_polynomial_condition_of_special_linear x
  unfold specialized_height_data
  split_ifs with h
  · obtain ⟨hU, hI⟩ := (joint_iff_marginals_and_independence (E := fun x o => h.choose o x)).mp h.choose_spec
    have hx : ∀ x, ((F x).Y fun o => h.choose o x).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 (fun o => h.choose o x) ((F x).Y fun o => h.choose o x) :=
      fun x => ⟨(F x).mean _ (hU x), (F x).fix _ (hU x)⟩
    obtain ⟨-, hn, -⟩ := filtration_estimate_of_indep hI hx hx
    show isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun x => (F x).Y fun o => h.choose o x) ^ 2 ≤ _
    rw [hn]
    exact Finset.sum_le_sum fun x _ => hb x _ (hU x)
  · simpa using hlo_118

theorem le_rpow_of_large_power {Θ T : ℝ} {c : ℕ} (hT : 1 ≤ T) (hc : 1000 ≤ c) (hΘ : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 1000 : ℝ) := by
  rcases le_or_gt Θ 1 with h1 | h1
  · exact h1.trans (Real.one_le_rpow hT (by norm_num))
  · have h_loc_21473 : Θ ^ (1000 : ℕ) ≤ T := (pow_le_pow_right₀ h1.le hc).trans hΘ
    have h_le_3767 : 0 ≤ Θ := by linarith
    calc Θ = (Θ ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_3767]
          norm_num
      _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h_loc_21473 (by norm_num)

theorem profile_comparison_nonneg_2 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ profile_comparison n a b := by
  unfold profile_comparison
  exact Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
    div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)

end LogarithmicIntegral

open LogarithmicIntegral in
theorem absolute_value_extension_estimate : finite_scale_integral_condition := by
  refine ⟨1000, 101, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc h_loc_22155 Q₂ Q q₁ measure_index_size _ _ _ _ _ hN hR h_le_4957 level_ne_one exc_100 h_loc_12444 h_lt_43 h_mem_945
    J₂ ζ hζ v A B' Z hU
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hΘ : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := le_rpow_of_large_power pol_110 (le_refl _) hR.env.power_le_tensor_height
  have hu1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow pol_110 (by norm_num)
  set M : ℝ := (Fintype.card (AdmissibleScale Φ β r) : ℝ) with h_arg_11533
  have first_period_eq : 0 ≤ M := Nat.cast_nonneg _
  have h_loc_3952 := integral_bound_of_scale_bounds hR J₂
  obtain ⟨hA, h_mem_481, -⟩ := uniform_pair_iff.1 hU
  obtain ⟨hB', int_109, -⟩ := uniform_pair_iff.1 h_mem_481
  have h_loc_6344 : sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ 1000)⁻¹ := hR.env.linear_count_le_log_cube
    have h2 : (sc.T ^ 1000)⁻¹ ≤ sc.T⁻¹ :=
      inv_anti₀ adj_101 (le_self_pow₀ pol_110 (by norm_num))
    have h3 : sc.e * sc.T ≤ sc.T⁻¹ * sc.T := mul_le_mul_of_nonneg_right (h1.trans h2) adj_101.le
    rwa [inv_mul_cancel₀ adj_101.ne'] at h3
  have he0 : 0 ≤ sc.e := sc.ramification_index_pos.le
  set G := ∑ x : AdmissibleScale Φ β r, profile_comparison sc.n ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)
    ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) with h_arg_5670
  have h_le_6154 : ∀ t : ℝ, ∑ x : AdmissibleScale Φ β r, (profile_comparison sc.n ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)
      ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) + t) = G + M * t := by
    intro t
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_le_7902 : Θ * M ≤ sc.T ^ (1 / 1000 : ℝ) * M := mul_le_mul_of_nonneg_right hΘ first_period_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [← siegel_value_eq_of_uniformization _ A hA]
    refine le_trans (pow_le_pow_left₀ (specialized_height_nonneg_1 _) (height_change_box_modulus v _) 2) ?_
    refine le_trans (uniform_integral_comparison (fun x => (J₂ x).toEquivariantApproximation.toInv_100)
      (fun x => profile_comparison sc.n ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) +
        100 * sc.e * sc.T) (fun x => add_nonneg (profile_comparison_nonneg_2 _ _ _) (by positivity))
      (fun x X hX => sub_le_iff_le_add'.1 (abs_le.1 ((J₂ x).abs_sq_sub_profile_le w hX)).2)) ?_
    rw [h_le_6154]
    nlinarith
  · rw [← siegel_value_eq_of_uniformization _ Z int_109]
    refine le_trans (pow_le_pow_left₀ (specialized_height_nonneg_1 _) (height_change_box_modulus v _) 2) ?_
    refine le_trans (uniform_integral_comparison (fun x => (ζ x).toInv_100)
      (fun x => profile_comparison sc.n ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) +
        1 / sc.T) (fun x => add_nonneg (profile_comparison_nonneg_2 _ _ _) (by positivity))
      (fun x X hX => sub_le_iff_le_add'.1 (abs_le.1 ((hζ x).norm_sq_eq_step_sum _ hX)).2)) ?_
    rw [h_le_6154]
    have h_loc_24037 : 1 / sc.T ≤ 1 := by rw [div_le_one adj_101]; exact pol_110
    nlinarith
  · have h1 := local_value_sq_eq (W := w.A.toNormalizedMeasureAction) hB'.1
    rw [siegel_uniformization_1.H hB', Fintype.card_pi] at h1
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ] at h1
    rw [Nat.cast_pow, Real.log_pow] at h1
    rw [h1]
    have hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_loc_12444.trans hR.small_scale_le
    have h2 : (Fintype.card (AdmissibleScale Φ β r) : ℝ) * Real.log Q ≤ M * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left hQ first_period_eq
    nlinarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures
