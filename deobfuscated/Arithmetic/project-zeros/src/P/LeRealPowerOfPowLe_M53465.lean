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

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.PrimeMeasure_11

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

private theorem specialized_height_smul_1 {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] (c : ℝ≥0) (y : Inv_100 w Γ) :
    specialized_height_data (Inv_100.smul c y) = c * specialized_height_data y := by
  unfold specialized_height_data
  split_ifs with h
  · exact gauss_valuation_smul _ _
  · simp

private theorem specialized_height_nonneg {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] (y : Inv_100 w Γ) : 0 ≤ specialized_height_data y := by
  unfold specialized_height_data
  split_ifs
  · exact matrix_norm_nonneg _
  · exact le_refl _

private theorem coordinate_product_estimate_1 {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ}
    [NeZero q] {a : σ → ℕ → ℝ → ℝ≥0} (ζ : ∀ x, ResidueCellEstimate w sc q (a x)) (hζ : ∀ x, prime_power_residue_family_condition.ResidueMomentBounds (ζ x)) :
    specialized_height_data (Inv_100.wei_100 fun x => (ζ x).toInv_100) ^ 2 ≤
      ∑ x, profile_comparison sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T := by
  have hT : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hlo_118 : 0 ≤ ∑ x, profile_comparison sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T :=
    add_nonneg (Finset.sum_nonneg fun x _ => profile_comparison_nonneg _ _ _) (div_nonneg (Nat.cast_nonneg _) hT.le)
  unfold specialized_height_data
  split_ifs with h
  · obtain ⟨hU, hI⟩ := (joint_iff_marginals_and_independence (E := fun x o => h.choose o x)).mp h.choose_spec
    have hx : ∀ x, ((ζ x).toInv_100.Y fun o => h.choose o x).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
        bou_100 (fun o => h.choose o x) ((ζ x).toInv_100.Y fun o => h.choose o x) :=
      fun x => ⟨(ζ x).toInv_100.mean _ (hU x), (ζ x).toInv_100.fix _ (hU x)⟩
    obtain ⟨-, hn, -⟩ := filtration_estimate_of_indep hI hx hx
    have hper : ∀ x, isi_100 ((ζ x).toInv_100.Y fun o => h.choose o x) ^ 2 ≤ profile_comparison sc.n (a x) (a x) + 1 / sc.T :=
      fun x => by
        have := (hζ x).norm_sq_eq_step_sum _ (hU x)
        linarith [(abs_le.mp this).2]
    show isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun x => (ζ x).toInv_100.Y fun o => h.choose o x) ^ 2 ≤ _
    rw [hn]
    calc ∑ x, isi_100 ((ζ x).toInv_100.Y fun o => h.choose o x) ^ 2
        ≤ ∑ x, (profile_comparison sc.n (a x) (a x) + 1 / sc.T) := Finset.sum_le_sum fun x _ => hper x
      _ = ∑ x, profile_comparison sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  · simpa using hlo_118

theorem residue_cell_family_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {q₁ measure_index_size : ℕ} [NeZero q₁] [NeZero measure_index_size]
    (ζ : ∀ x : AdmissibleScale Φ β r, ResidueCellEstimate w sc q₁ ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)) (hζ : ∀ x, prime_power_residue_family_condition.ResidueMomentBounds (ζ x))
    (v : Fin 3) (Z : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size) (int_109 : siegel_uniformization_1 Z) :
    isi_100 ((change_box_modulus (some (projective_residue_finset v)) measure_index_size (Inv_100.wei_100 fun x => (ζ x).toInv_100)).Y Z) ^ 2 ≤
      ∑ x : AdmissibleScale Φ β r, profile_comparison sc.n ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) +
        (Fintype.card (AdmissibleScale Φ β r) : ℝ) / sc.T := by
  rw [← siegel_value_eq_of_uniformization _ Z int_109]
  set P := Inv_100.wei_100 fun x => (ζ x).toInv_100 with hP
  have hle : specialized_height_data (change_box_modulus (β := β) (some (projective_residue_finset v)) measure_index_size P) ≤ specialized_height_data P := by
    unfold change_box_modulus
    rw [specialized_height_smul_1]
    have h1 := complex_period_condition.height_coordinate_factor_le (q' := fun _ : AdmissibleScale Φ β r => measure_index_size) (some (projective_residue_finset v)) (2 * r : ℝ≥0)
      (Inv_100.smul (scale_threshold β r : ℝ≥0) P)
    rw [specialized_height_smul_1] at h1
    by_cases hρ : (scale_threshold β r : ℝ≥0) = 0
    · rw [hρ, inv_zero, NNReal.coe_zero, zero_mul]
      exact specialized_height_nonneg _
    · calc ((scale_threshold β r : ℝ≥0)⁻¹ : ℝ≥0) * specialized_height_data _ ≤ ((scale_threshold β r : ℝ≥0)⁻¹ : ℝ≥0) * ((scale_threshold β r : ℝ≥0) * specialized_height_data P) :=
            mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
        _ = specialized_height_data P := by
            rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]
  have h0 := specialized_height_nonneg (change_box_modulus (β := β) (some (projective_residue_finset v)) measure_index_size P)
  calc specialized_height_data (change_box_modulus (some (projective_residue_finset v)) measure_index_size P) ^ 2 ≤ specialized_height_data P ^ 2 := pow_le_pow_left₀ h0 hle 2
    _ ≤ _ := coordinate_product_estimate_1 ζ hζ

def integral_transform_condition_1 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q q₁ measure_index_size : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q] [NeZero q₁] [NeZero measure_index_size],
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q ≤ RationalGradedStabilizer → 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * measure_index_size ≤ q₁ →
    sc.T ^ C * measure_index_size ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_arg_10194 ≤ Real.log RationalGradedStabilizer → Real.log RationalGradedStabilizer ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log measure_index_size → h_arg_10194 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η),
        ∀ (v : Fin 3) (B' : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q) (Z : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size),
          siegel_uniformization_1 (fun o => (B' o, Z o)) →
            Real.sqrt (∑ x : AdmissibleScale Φ β r, profile_comparison sc.n ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)) - C * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ isi_100 ((change_box_modulus (some (projective_residue_finset v)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y (fun o => combine_residue_families_1 (B' o) (Z o)))

theorem profile_comparison_nonneg_1 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ profile_comparison n a b := by
  unfold profile_comparison
  exact Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
    div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)

theorem sq_sub_twice_mul_le_sq {s e x : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e) (h : s - e ≤ x) :
    s ^ 2 - 2 * s * e ≤ x ^ 2 := by
  rcases le_or_gt e s with uniform_points_of_dehomogenization | uniform_points_of_dehomogenization
  · have h0 : 0 ≤ s - e := by linarith
    have h1 : (s - e) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0 h 2
    nlinarith
  · nlinarith

theorem le_real_power_of_pow_le {Θ T : ℝ} {c : ℕ} (hT : 1 ≤ T) (hc : 729 ≤ c) (hΘ : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 729 : ℝ) := by
  rcases le_or_gt Θ 1 with h1 | h1
  · exact h1.trans (Real.one_le_rpow hT (by norm_num))
  · have h_loc_10254 : Θ ^ (729 : ℕ) ≤ T := (pow_le_pow_right₀ h1.le hc).trans hΘ
    have h_le_3767 : 0 ≤ Θ := by linarith
    calc Θ = (Θ ^ (729 : ℕ)) ^ (1 / 729 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_3767]; norm_num
      _ ≤ T ^ (1 / 729 : ℝ) := Real.rpow_le_rpow (by positivity) h_loc_10254 (by norm_num)

theorem neg_mul_error_le_sq {Θ : ℝ} {sc : RationalUltrascale} {c : ℕ} (hc : 729 ≤ c) (hΘ : Θ ^ c ≤ sc.T) :
    Θ * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h1 := le_real_power_of_pow_le hT hc hΘ
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  have e : (sc.T ^ (-((1 / 3 : ℝ) ^ 6))) ^ 2 = sc.T ^ ((1 / 729 : ℝ) + -((1 / 3 : ℝ) ^ 5)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
  rw [e, Real.rpow_add adj_101]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg adj_101.le _)

def integral_profile_condition : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q q₁ measure_index_size : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q] [NeZero q₁] [NeZero measure_index_size],
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q ≤ RationalGradedStabilizer → 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * measure_index_size ≤ q₁ →
    sc.T ^ C * measure_index_size ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_arg_10194 ≤ Real.log RationalGradedStabilizer → Real.log RationalGradedStabilizer ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log measure_index_size → h_arg_10194 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η),
        ∀ (v : Fin 3) (B' : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q) (Z : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size),
          siegel_uniformization_1 (fun o => (B' o, Z o)) →
            (∑ x : AdmissibleScale Φ β r, profile_comparison sc.n ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)) - C * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ isi_100 ((change_box_modulus (some (projective_residue_finset v)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y (fun o => combine_residue_families_1 (B' o) (Z o))) ^ 2

theorem finite_measure_scale_consequence {c : ℕ} {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer : ℕ} [NeZero RationalGradedStabilizer]
    (hR : FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0)
    (J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)) :
    (∑ x : AdmissibleScale Φ β r, profile_comparison sc.n ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)) ≤ Θ * (Fintype.card (AdmissibleScale Φ β r) : ℝ) := by
  obtain ⟨X, Y, hXY, -⟩ := com_125.PrimeDistribution_10.exists_uniform_local_pair RationalGradedStabilizer RationalGradedStabilizer
  have hX : siegel_uniformization_1 X := Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.exists_level_three_translate hXY
  calc (∑ x : AdmissibleScale Φ β r, profile_comparison sc.n ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)) ≤ ∑ _x : AdmissibleScale Φ β r, Θ :=
        Finset.sum_le_sum fun x _ => (ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.IntegrableFunctions_9.profile_comparison_self_le_1 (J x) hX).trans hR.env.log_scale_1
    _ = Θ * (Fintype.card (AdmissibleScale Φ β r) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl

theorem log_bound_of_prime_measure_bound (h₁ : integral_transform_condition_1) : integral_profile_condition := by
  obtain ⟨c₁, C₁, h₁⟩ := h₁
  set K : ℝ := 4 * |C₁| with hK
  refine ⟨max c₁ 729, max C₁ K, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q q₁ measure_index_size _ _ _ _ hN hR h_le_4957 hq₁ hQ hY hl₁ hl₂ h_arg_239 h_arg_13924 h_arg_56 h_arg_2746
    J v B' Z hU
  have hR₁ := hR.mono (le_max_left c₁ 729)
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hQ₁ : sc.T ^ C₁ * (measure_index_size : ℝ) ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le pol_110 (le_max_left _ _))
      (Nat.cast_nonneg _)) hQ
  have hA := h₁ hN hR₁ h_le_4957 hq₁ hQ₁ hY hl₁ hl₂ h_arg_239 h_arg_13924 h_arg_56 h_arg_2746 J v B' Z hU
  have hB := finite_measure_scale_consequence hR J
  set N : ℝ := (∑ x : AdmissibleScale Φ β r, profile_comparison sc.n ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)) with h_loc_22791
  set x : ℝ := isi_100 ((change_box_modulus (some (projective_residue_finset v)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y (fun o => combine_residue_families_1 (B' o) (Z o))) with h_arg_1444
  set M : ℝ := (Fintype.card (AdmissibleScale Φ β r) : ℝ) with hM
  have first_period_eq : 0 ≤ M := Nat.cast_nonneg _
  have h_le_3767 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.weight_coordinate_le_theta
  have h_le_2983 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_nonneg (by linarith) _
  have h_le_3914 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 := sq_nonneg _
  have h_loc_6977 : Θ * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 :=
    neg_mul_error_le_sq (le_max_right _ _) hR.env.power_le_tensor_height
  have h_le_210 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 := by
    have := neg_mul_error_le_sq (Θ := 1) (sc := sc) (c := 729) le_rfl (by rw [one_pow]; exact pol_110)
    simpa using this
  have lie_103 : 0 ≤ N := by
    rw [h_loc_22791]; exact Finset.sum_nonneg fun _ _ => profile_comparison_nonneg_1 _ _ _
  have hs := sq_sub_twice_mul_le_sq (Real.sqrt_nonneg N) (mul_nonneg (abs_nonneg C₁) h_le_2983)
    (le_trans (by nlinarith [le_abs_self C₁, Real.sqrt_nonneg N]) hA)
  rw [Real.sq_sqrt lie_103] at hs
  have hsN : Real.sqrt N ≤ (1 + Θ) * M := by
    rw [Real.sqrt_le_left (by positivity)]
    rcases Nat.eq_zero_or_pos (Fintype.card (AdmissibleScale Φ β r)) with h0 | h0
    · have : M = 0 := by rw [hM, h0]; simp
      rw [this] at hB ⊢; nlinarith
    · have h1 : (1 : ℝ) ≤ M := by rw [hM]; exact_mod_cast h0
      nlinarith
  have hlo_102 : 2 * Real.sqrt N * (|C₁| * prime_power_residue_family_condition.neg_mul_error_bound sc 5) ≤ K * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M := by
    have h3 : 2 * Real.sqrt N * (|C₁| * prime_power_residue_family_condition.neg_mul_error_bound sc 5) ≤ 2 * ((1 + Θ) * M) * (|C₁| * prime_power_residue_family_condition.neg_mul_error_bound sc 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (abs_nonneg _) h_le_2983)
    have h4 : 2 * ((1 + Θ) * M) * (|C₁| * prime_power_residue_family_condition.neg_mul_error_bound sc 5) =
        2 * |C₁| * M * (prime_power_residue_family_condition.neg_mul_error_bound sc 5 + Θ * prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by ring
    have h5 : 2 * |C₁| * M * (prime_power_residue_family_condition.neg_mul_error_bound sc 5 + Θ * prime_power_residue_family_condition.neg_mul_error_bound sc 5) ≤ 2 * |C₁| * M * (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have abv_100 : 2 * |C₁| * M * (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2) = K * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M := by rw [hK]; ring
    linarith
  have hfin : K * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M ≤ max C₁ K * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) h_le_3914) first_period_eq
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.PrimeMeasure_11
