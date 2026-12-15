module

public import P.PrimeMeasureEstimateOfLargePrime_M69444
public import P.NegMulErrorBound_M48366
public import P.NormalizedWeightCoordinates_M68843
public import P.WeightedPrimeComponentEq_M13231
public import P.UniformizationIntSmul_M00099
public import P.DenMulMatrixEqOne_M29024
public import P.HomogeneousIdealVanishesSmul_M26364
public import P.BinEntropyLeThreeSqrt_M59847
public import P.ExistsBoundedIndexSpanningFamily_M22129
public import P.InvFunApplyProjectiveLift_M51185
public import P.EntropyLeOfObservable_M67268
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ModularDistribution

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

namespace PrimeMeasure_6

theorem distance_sum_bound {X σ : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (u v : σ → X) (l : List σ) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun k => dist (u k) (v k)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

theorem bounded_family_comparison {X σ : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (s : Finset σ) (u v : σ → X) :
    dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  exact distance_sum_bound u v s.toList

theorem frame_matrix_mul_apply_mono_1 {A B : characteristic_locus → Prop} (h : ∀ o, A o → B o) : Ari_102.PrimeLocalAnalysis.thi_100 A ≤ Ari_102.PrimeLocalAnalysis.thi_100 B := by
  unfold Ari_102.PrimeLocalAnalysis.thi_100
  exact measureReal_mono (fun o ho => h o ho)

theorem frame_matrix_apply_add (A B : characteristic_locus → Prop) :
    Ari_102.PrimeLocalAnalysis.thi_100 (fun o => A o ∨ B o) ≤ Ari_102.PrimeLocalAnalysis.thi_100 A + Ari_102.PrimeLocalAnalysis.thi_100 B := by
  unfold Ari_102.PrimeLocalAnalysis.thi_100
  rw [Set.ofPred_or]
  exact measureReal_union_le _ _

theorem sign_order_smul_indicator_1 {r n : ℕ} {𝒥 : Set ℝ} (h_arg_1708 : MeasurableSet 𝒥) (hrn : r ≤ n) (t : ℝ≥0) :
    sign_order_condition_1 n (t • sign_order_data r r (𝒥.indicator fun _ => (1 : ℝ≥0))) := fun i => by
  rw [ExtendedRiemannHypothesis_1.PrimeIntegrals_3.weighted_prime_component_eq]
  refine com_125.PrimeMeasure_15.family_bound_smul_of_le (com_125.Cone.projection_bound_of_measurable (measurable_const.indicator h_arg_1708) ⟨1, fun μ => ?_⟩ hrn) _
  by_cases h : μ ∈ 𝒥
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem entropy_sub_le {l N : ℕ} [NeZero N] {Z₁ Z₂ : characteristic_locus → Fin l → ZMod N} (h₁ : Loc Z₁) (h₂ : Loc Z₂) {q : ℝ}
    (hq : Ari_102.PrimeLocalAnalysis.thi_100 (fun o => Z₁ o ≠ Z₂ o) ≤ q) (rat_norm_inv_two_le_one : q ≤ 1 / 2) :
    Ari_102.PrimeLocalAnalysis.H (fun o => Z₁ o - Z₂ o) ≤ 3 * √q + q * ((l : ℝ) * Real.log N) := by
  have hL : Loc (fun o => Z₁ o - Z₂ o) :=
    (h₁.exi_114 h₂).comp (fun x : (Fin l → ZMod N) × (Fin l → ZMod N) => x.1 - x.2)
  have hF := Ari_102.PrimeLocalAnalysis.entropy_le_bin_entropy_add_mul_log hL 0
  have hp : Ari_102.PrimeLocalAnalysis.thi_100 (fun o => Z₁ o - Z₂ o ≠ 0) = Ari_102.PrimeLocalAnalysis.thi_100 (fun o => Z₁ o ≠ Z₂ o) :=
    Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.frame_matrix_congr fun o => by rw [Ne, sub_eq_zero]
  have hp0 : 0 ≤ Ari_102.PrimeLocalAnalysis.thi_100 (fun o => Z₁ o ≠ Z₂ o) := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.frame_weight_nonneg _
  have hcard : Real.log (Fintype.card (Fin l → ZMod N)) = (l : ℝ) * Real.log N := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have exh_100 : 0 ≤ (l : ℝ) * Real.log N := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg N)
  have h_loc_10850 : Real.binEntropy (Ari_102.PrimeLocalAnalysis.thi_100 (fun o => Z₁ o ≠ Z₂ o)) ≤ 3 * √q :=
    (com_125.bin_entropy_le_three_sqrt hp0 (hq.trans rat_norm_inv_two_le_one)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) (by norm_num))
  rw [hp, hcard] at hF
  exact hF.trans (add_le_add h_loc_10850 (mul_le_mul_of_nonneg_right hq exh_100))

theorem coordinate_error_comparison {κ m N : ℕ} {τ₁ τ₂ : ℝ} {R E₁ E₂ : NormalizedWeightCoordinates κ m → characteristic_locus → ZMod N}
    (h₁ : ∀ α, Ari_102.PrimeLocalAnalysis.thi_100 (fun o => E₁ α o ≠ R α o) ≤ τ₁)
    (h₂ : ∀ α, Ari_102.PrimeLocalAnalysis.thi_100 (fun o => E₂ α o ≠ R α o) ≤ τ₂) (k : Fin κ) :
    Ari_102.PrimeLocalAnalysis.thi_100 (fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) ≠ fun l => E₂ (k, l) o) ≤
      ((m : ℝ) + 1) * (τ₁ + τ₂) := by
  have himp : ∀ o, ((fun l : Fin (m + 1) => E₁ (k, l) o) ≠ fun l => E₂ (k, l) o) →
      ∃ l ∈ (Finset.univ : Finset (Fin (m + 1))), (E₁ (k, l) o ≠ R (k, l) o ∨ E₂ (k, l) o ≠ R (k, l) o) := by
    intro o h
    by_contra hc
    push Not at hc
    exact h (funext fun l => (hc l (Finset.mem_univ l)).1.trans (hc l (Finset.mem_univ l)).2.symm)
  calc _ ≤ _ := frame_matrix_mul_apply_mono_1 himp
    _ ≤ ∑ l ∈ (Finset.univ : Finset (Fin (m + 1))),
          Ari_102.PrimeLocalAnalysis.thi_100 (fun o => E₁ (k, l) o ≠ R (k, l) o ∨ E₂ (k, l) o ≠ R (k, l) o) :=
      com_125.measure_finset_union_le_sum _ _
    _ ≤ ∑ _l ∈ (Finset.univ : Finset (Fin (m + 1))), (τ₁ + τ₂) :=
      Finset.sum_le_sum fun l _ => (frame_matrix_apply_add _ _).trans (add_le_add (h₁ (k, l)) (h₂ (k, l)))
    _ = ((m : ℝ) + 1) * (τ₁ + τ₂) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

end PrimeMeasure_6

theorem exists_prime_log_threshold : ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)), (m : ℝ) * Real.log (P : ℕ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ϖ : ℝ≥0), 0 < ϖ → ∀ 𝒥 : Set ℝ, MeasurableSet 𝒥 →
    ∀ (τ₁ τ₂ : ℝ), τ₁ ≤ sc.T⁻¹ ^ 80 → τ₂ ≤ sc.T⁻¹ ^ 80 →
    ∀ (V : NormalizedWeightCoordinates κ m → characteristic_locus → ℤ) (E₁ E₂ : NormalizedWeightCoordinates κ m → characteristic_locus → ZMod ((P : ℕ) ^ m)), prime_power_residue_condition_1 τ₁ E₁ V → prime_power_residue_condition_1 τ₂ E₂ V →
      dist (ϖ⁻¹ • residue_array_element (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₁ (k, i) o))
        (ϖ⁻¹ • residue_array_element (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₂ (k, i) o)) ≤
          prime_power_residue_family_condition.neg_mul_error_bound sc 4 / 2 := by
  refine ⟨1, ?_⟩
  intro w sc Θ h_arg_11101 theta_pow_le_scale_1 aev_102 κ m _hm h_loc_10017 h_loc_6687 P h7 h_loc_19757 ϖ hϖ 𝒥 h_arg_1708 τ₁ τ₂ hτ₁ hτ₂ V E₁ E₂ h_loc_9427 h_loc_11752
  obtain ⟨h_loc_434, -, -⟩ := aev_102
  have h_loc_22210 : (100 : ℝ) ≤ sc.T :=
    le_trans ((show (100 : ℝ) ≤ 10 ^ 2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_loc_434
  clear h_loc_434
  have adj_101 : 0 < sc.T := by linarith
  have h_le_4596 : Θ ≤ sc.T := by simpa using theta_pow_le_scale_1
  have h_le_4108 : (m : ℝ) ≤ sc.T := h_loc_10017.trans h_le_4596
  have h_le_4833 : (κ : ℝ) ≤ sc.T := h_loc_6687.trans h_le_4596
  have hrp : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_le_110 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have h_le_3717 : (m : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := h_loc_19757.trans hrp
  have hlo_101 : sc.T⁻¹ ≤ ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by
    unfold ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.neg_mul_error_bound
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  set u : ℝ := sc.T⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr adj_101
  have h_loc_23 : sc.T * u = 1 := mul_inv_cancel₀ adj_101.ne'
  have hu1 : u ≤ 1 / 100 := by nlinarith
  have hq : ∀ k : Fin κ, Ari_102.PrimeLocalAnalysis.thi_100 (fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) ≠ fun l => E₂ (k, l) o) ≤
      4 * u ^ 79 := by
    intro k
    refine (PrimeMeasure_6.coordinate_error_comparison h_loc_9427.2 h_loc_11752.2 k).trans ?_
    calc ((m : ℝ) + 1) * (τ₁ + τ₂) ≤ ((m : ℝ) + 1) * (2 * u ^ 80) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (2 * sc.T) * (2 * u ^ 80) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 4 * u ^ 79 := by linear_combination (4 * u ^ 79) * h_loc_23
  have hH : ∀ k : Fin κ,
      √(Ari_102.PrimeLocalAnalysis.H fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) - fun l => E₂ (k, l) o) ≤ u ^ 19 := by
    intro k
    have hU₁ := ExtendedRiemannHypothesis_1.PrimeMeasureFilter.siegel_uniformization_section P m h_loc_9427.1 k
    have hU₂ := ExtendedRiemannHypothesis_1.PrimeMeasureFilter.siegel_uniformization_section P m h_loc_11752.1 k
    have h_le_6609 : u ^ 79 ≤ u := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
    have h1 := PrimeMeasure_6.entropy_sub_le hU₁.1 hU₂.1 (hq k) (by linarith)
    have s1 : √(4 * u ^ 79) ≤ 2 * u ^ 39 := by
      rw [show (2 : ℝ) * u ^ 39 = √((2 * u ^ 39) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      apply Real.sqrt_le_sqrt
      have : u ^ 79 ≤ u ^ 78 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
      calc 4 * u ^ 79 ≤ 4 * u ^ 78 := by linarith
        _ = (2 * u ^ 39) ^ 2 := by ring
    have h2 : 4 * u ^ 79 * (((m + 1 : ℕ) : ℝ) * Real.log (((P : ℕ) ^ m : ℕ) : ℝ)) ≤ 8 * u ^ 77 := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      calc 4 * u ^ 79 * (((m : ℝ) + 1) * ((m : ℝ) * Real.log ((P : ℕ) : ℝ)))
          ≤ 4 * u ^ 79 * ((2 * sc.T) * sc.T) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) h_le_3717 (mul_nonneg (Nat.cast_nonneg _) h_le_110)
              (by linarith)) (by positivity)
        _ = 8 * u ^ 77 := by linear_combination (8 * u ^ 77 * (sc.T * u + 1)) * h_loc_23
    have h_le_7596 : u ^ 39 ≤ u ^ 38 / 100 := by
      have : u ^ 39 = u ^ 38 * u := pow_succ u 38
      rw [this]
      nlinarith [pow_pos hu0 38]
    have h_le_5305 : u ^ 77 ≤ u ^ 39 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have h_loc_2998 := h1.trans (add_le_add le_rfl h2)
    have h_loc_19297 : Ari_102.PrimeLocalAnalysis.H (fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) - fun l => E₂ (k, l) o) ≤
        (u ^ 19) ^ 2 := by
      have : (u ^ 19) ^ 2 = u ^ 38 := by ring
      rw [this]
      refine h_loc_2998.trans ?_
      linarith [s1, h_le_7596, h_le_5305, pow_pos hu0 38]
    calc _ ≤ √((u ^ 19) ^ 2) := Real.sqrt_le_sqrt h_loc_19297
      _ = u ^ 19 := Real.sqrt_sq (by positivity)
  have dependent_of_height_axioms : ∀ v : Fin 3, ExtendedRiemannHypothesis_1.Filter.exists_bounded_projective_scaling v ≤ 1 := by
    intro v
    fin_cases v <;> norm_num [ExtendedRiemannHypothesis_1.Filter.exists_bounded_projective_scaling, ExtendedRiemannHypothesis_1.Filter.A]
  have ht : ∀ v : Fin 3, 5 * ϖ * (ExtendedRiemannHypothesis_1.Filter.exists_bounded_projective_scaling v).toNNReal ≤ 5 * ϖ := fun v =>
    mul_le_of_le_one_right (by positivity) (Real.toNNReal_le_one.mpr (dependent_of_height_axioms v))
  have h_loc_1054 : ∀ t : ℝ≥0, t ≤ 5 * ϖ → ∀ (i : Fin (m + 1)) (μ : ℝ),
      (t • sign_order_data m m (𝒥.indicator fun _ => (1 : ℝ≥0))) i 0 μ ≤ 5 * ϖ * m := by
    intro t ht' i μ
    have hγ : 𝒥.indicator (fun _ => (1 : ℝ≥0)) μ ≤ 1 := by
      by_cases h : μ ∈ 𝒥
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
    have hmi : ((m - (i : ℕ) : ℕ) : ℝ≥0) ≤ m := by exact_mod_cast Nat.sub_le _ _
    have hb : com_125.Cone.pri_103 m (𝒥.indicator fun _ => (1 : ℝ≥0)) 0 μ ≤ 1 := by
      simp only [com_125.Cone.pri_103]
      split_ifs
      · exact hγ
      · simp
    rw [ExtendedRiemannHypothesis_1.PrimeIntegrals_3.weighted_prime_component_eq]
    calc ((t * ((m - (i : ℕ) : ℕ) : ℝ≥0)) • com_125.Cone.pri_103 m (𝒥.indicator fun _ => (1 : ℝ≥0))) 0 μ
        = (t * ((m - (i : ℕ) : ℕ) : ℝ≥0)) * com_125.Cone.pri_103 m (𝒥.indicator fun _ => (1 : ℝ≥0)) 0 μ := rfl
      _ ≤ (5 * ϖ) * m * 1 := by gcongr
      _ = 5 * ϖ * m := mul_one _
  have size_le_theta_pow : ((ExtendedRiemannHypothesis_1.Filter.projective_residues_1 (P : ℕ)).card : ℝ) ≤ 3 := by
    have : (ExtendedRiemannHypothesis_1.Filter.projective_residues_1 (P : ℕ)).card ≤ 3 := by
      classical
      unfold ExtendedRiemannHypothesis_1.Filter.projective_residues_1
      calc _ ≤ (Finset.univ : Finset (Fin 3)).card := by convert Finset.card_image_le
        _ = 3 := by simp
    exact_mod_cast this
  have key : dist (residue_array_element (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₁ (k, i) o))
      (residue_array_element (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₂ (k, i) o)) ≤
        3 * ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19)) := by
    have hc : 0 ≤ (κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19) := by positivity
    unfold residue_array_element
    refine (PrimeMeasureEstimates_1.dist_real_place_factor_le_sum _ _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19))
      fun x _ => ?_).trans ?_
    · refine (PrimeMeasure_6.bounded_family_comparison _ _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19) fun k _ => ?_).trans ?_
      · refine (ExtendedRiemannHypothesis_1.PrimeMeasureFilter.residue_weight_dist_bound_1 P h7 m (PrimeMeasure_6.sign_order_smul_indicator_1 h_arg_1708 le_rfl _)
          (fun i μ _ => h_loc_1054 _ (ht _) i μ) _ (ExtendedRiemannHypothesis_1.PrimeMeasureFilter.siegel_uniformization_section P m h_loc_9427.1 k)
          (ExtendedRiemannHypothesis_1.PrimeMeasureFilter.siegel_uniformization_section P m h_loc_11752.1 k)).trans ?_
        exact mul_le_mul_of_nonneg_left (hH k) (by positivity)
      · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right size_le_theta_pow hc
  have h_ne_zero_1094 : (ϖ : ℝ) ≠ 0 := by exact_mod_cast hϖ.ne'
  have com_102 : ((ϖ⁻¹ : ℝ≥0) : ℝ) * (3 * ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19))) =
      60 * (κ : ℝ) * m * u ^ 19 := by
    push_cast
    rw [show (ϖ : ℝ)⁻¹ * (3 * ((κ : ℝ) * (4 * (5 * (ϖ : ℝ) * m) * u ^ 19))) =
      ((ϖ : ℝ)⁻¹ * ϖ) * (60 * (κ : ℝ) * m * u ^ 19) by ring, inv_mul_cancel₀ h_ne_zero_1094, one_mul]
  have h_loc_4573 : 60 * (κ : ℝ) * m * u ^ 19 ≤ 60 * u ^ 17 := by
    have global_bound_of_local_estimates_1 : (κ : ℝ) * m ≤ sc.T * sc.T := mul_le_mul h_le_4833 h_le_4108 (by positivity) (by linarith)
    calc 60 * (κ : ℝ) * m * u ^ 19 = 60 * ((κ : ℝ) * m) * u ^ 19 := by ring
      _ ≤ 60 * (sc.T * sc.T) * u ^ 19 := by gcongr
      _ = 60 * u ^ 17 := by linear_combination (60 * u ^ 17 * (sc.T * u + 1)) * h_loc_23
  have h_loc_16987 : 60 * u ^ 17 ≤ u / 2 := by
    have h_lt_382 : u ^ 16 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have h2 : u ^ 2 ≤ 1 / 10000 := by nlinarith
    calc 60 * u ^ 17 = 60 * (u * u ^ 16) := by ring
      _ ≤ 60 * (u * u ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_lt_382 hu0.le) (by norm_num)
      _ ≤ 60 * (u * (1 / 10000)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hu0.le) (by norm_num)
      _ ≤ u / 2 := by linarith
  rw [Ari_102.MetricCone.dist_smul_smul]
  calc ((ϖ⁻¹ : ℝ≥0) : ℝ) * dist _ _ ≤ ((ϖ⁻¹ : ℝ≥0) : ℝ) * (3 * ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19))) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 60 * (κ : ℝ) * m * u ^ 19 := com_102
    _ ≤ 60 * u ^ 17 := h_loc_4573
    _ ≤ u / 2 := h_loc_16987
    _ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 / 2 := by linarith

end ExtendedRiemannHypothesis_1.Filter.ModularDistribution
