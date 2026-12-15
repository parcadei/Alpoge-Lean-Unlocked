module
public import P.BilinearOperationBound_M26065
public import P.ResidueMeasureOfGalois_M86618
public import P.LocalExponentSumSubCorrection_M52190
public import P.AdmissibleScaleOfLe_M44134
public import P.BoundedFiltrationMapSmul_M71626
public import P.NonnegativeFamilyBoundMono_M72692
public import P.FiniteBallEstimate_M23012
public import P.ExistsScaleErrorExponent_M19046
public import P.ProfileComparisonComm_M38105
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.UltrascaleProfileEstimate_M07908

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.LocalPlaceEstimates
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Full_1

theorem pair_approximation_preserves_data {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (h : a = b)
    (J : w.InvariantPairApproximation sc q a) : (cast (congrArg (fun c => w.InvariantPairApproximation sc q c) h) J).toEquivariantApproximation.toInv_100 = J.toEquivariantApproximation.toInv_100 := by
  subst h
  rfl

theorem admissible_finset_scale_bound (hTS : SignedPairingIdentities.residue_class_measure_condition) (h_mem_412 : com_125.galois_field_measure_condition) (h_loc_12449 : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c₀ sc g →
    AdmissibleScale c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendsto_centered_value_log i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.InvariantPairApproximation sc q (ball_weight_sequence g f)) (J' : ∀ l : Fin (r + 1), w.InvariantPairApproximation sc q' (finite_ball_weight_2 g f r l)),
      FiniteIndexData.SquareCornerBounds (modular_invariant_family r 0 J q' ϖ R)
        (Inv_100.smul (10 * r : ℝ≥0) (Inv_100.wei_100 fun α : Unit × Fin (r + 1) => (J' α.2).toEquivariantApproximation.toInv_100))
        (Θ ^ (-(A : ℝ)))) :
    ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c₀ sc g →
    AdmissibleScale c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ (U : Finset ℕ) (n' : ℕ), r ≤ n' → n' ≤ sc.n →
      (∀ i ∈ U, i < g.K ∧ g.tendsto_centered_value_log i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (∃ e' : ℕ, q' = 2 ^ e') → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.InvariantPairApproximation sc q (ball_weight_sequence g fun i => if i ∈ U then n' else 0))
      (J' : ∀ l : Fin (r + 1), w.InvariantPairApproximation sc q' (finite_ball_weight_1 g U r l)),
      FiniteIndexData.SquareCornerBounds (FiniteIndexData.global_bound_of_projective_image (5 * r : ℝ≥0) (modular_invariant_family r 0 J q' ϖ R))
        (Inv_100.smul (r : ℝ≥0) (Inv_100.wei_100 fun α : Unit × Fin (r + 1) => (J' α.2).toEquivariantApproximation.toInv_100))
        (Θ ^ (-(A : ℝ))) := by
  obtain ⟨h_arg_3529, hF⟩ := h_loc_12449
  obtain ⟨h_arg_3430, hR⟩ := AdmissibleScales.modular_scale_error_eq h_mem_412
  refine ⟨max (max h_arg_3529 h_arg_3430) 2, ?_⟩
  intro ce hce A
  obtain ⟨C₁, c₁, h1⟩ := hF ce (by omega) (A + 1)
  obtain ⟨nat_matrix_to_real, h_le_7125⟩ := hR ce (by omega)
  obtain ⟨cF, h_loc_23296⟩ := ScaledFiltrationCompatibility.FinitePartition_3.ultrascale_profile_estimate h_mem_412 ce
  obtain ⟨block_matrix_complexity_bound, hE⟩ := AdmissibleScales.exists_scale_error_exponent A
  refine ⟨max C₁ 1, max (max (max c₁ nat_matrix_to_real) (max cF block_matrix_complexity_bound)) 11, ?_⟩
  intro w sc g h_loc_2028 h_le_1680 hG h_loc_22471 h_le_4697 he Θ r hr1 hrn h_loc_3961 hΘ theta_pow_le_scale_1 h_loc_24771 h_arg_9368 hη ϖ i₀ hi₀ hK hϖ U n' h_loc_19079 h_arg_6825 hU
    R hR1 h_le_389 q q' _ _ rat_norm_inv_two_le_one hlo_172 exh_100 hq' J J'
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := pol_110.trans sc.cubic_splitting_bound
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_loc_22088 : sc.T ≤ g.β := le_trans (le_self_pow₀ pol_110 (by omega)) h_le_1680.2.2.1
  have h_mem_2083 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hY : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg (by linarith [AdmissibleScales.rational_ultrascale_bounds sc]) _
  have h_le_6887 : ∀ k, k ≤ max (max (max c₁ nat_matrix_to_real) (max cF block_matrix_complexity_bound)) 11 →
      (g.β * sc.T) ^ k ≤ (g.β * sc.T) ^ max (max (max c₁ nat_matrix_to_real) (max cF block_matrix_complexity_bound)) 11 :=
    fun k hk => pow_le_pow_right₀ h_mem_2083 hk
  have h_loc_1261 : (1 : ℝ) ≤ ((max C₁ 1 : ℕ) : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast le_max_right C₁ 1)
  have h_le_6392 : ∀ k, k ≤ max (max (max c₁ nat_matrix_to_real) (max cF block_matrix_complexity_bound)) 11 → sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤ q' := by
    intro k hk
    have h_loc_21736 : sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤
        sc.Y ^ sc.n * (g.β * sc.T) ^ max (max (max c₁ nat_matrix_to_real) (max cF block_matrix_complexity_bound)) 11 :=
      mul_le_mul_of_nonneg_left (h_le_6887 k hk) hY
    have h2' := le_mul_of_one_le_left
      (mul_nonneg hY (pow_nonneg (by linarith : (0 : ℝ) ≤ g.β * sc.T) (max (max (max c₁ nat_matrix_to_real) (max cF block_matrix_complexity_bound)) 11))) h_loc_1261
    rw [mul_assoc] at hq'
    linarith
  have h_loc_3603 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have h_loc_22993 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have h_le_4584 : Real.log q' ≤ sc.T := by linarith
  have h_loc_14944 : (q' : ℝ) * sc.T ^ 10 ≤ q := by
    have h3 : (1 : ℝ) ≤ 3 ^ r * (r + 1) := by
      have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := r)
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith
    have h_ne_zero_1227 : (0 : ℝ) ≤ q' * sc.T ^ 10 := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg adj_101.le _)
    calc (q' : ℝ) * sc.T ^ 10 = (q' * sc.T ^ 10) * 1 := by ring
      _ ≤ (q' * sc.T ^ 10) * (3 ^ r * (r + 1)) := mul_le_mul_of_nonneg_left h3 h_ne_zero_1227
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := hlo_172
  have hf_le : ∀ i, (fun i => if i ∈ U then n' else 0) i ≤ sc.n := by
    intro i
    dsimp only
    split_ifs <;> omega
  have h_loc_7689 : ∀ i, (fun i => if i ∈ U then n' else 0) i ≠ 0 →
      i < g.K ∧ g.tendsto_centered_value_log i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) := by
    intro i hi
    dsimp only at hi
    by_cases h : i ∈ U
    · exact hU i h
    · simp [h] at hi
  have hst : ∀ l : ℕ, nonnegative_function_family_bound sc.n (finite_ball_weight_2 g (fun i => if i ∈ U then n' else 0) r l) :=
    fun l => AdmissibleScales.nonnegative_family_bound_mono (AdmissibleScales.finite_ball_weight_bound_3 g U n' r l) h_arg_6825
  have hle : ∀ l : ℕ, ∀ j μ, finite_ball_weight_2 g (fun i => if i ∈ U then n' else 0) r l j μ ≤ 1 :=
    fun l => AdmissibleScales.finite_ball_weight_le_one_1 g _ hr1 l
  have hon : ∀ l : ℕ, g.is_ball_bound (finite_ball_weight_2 g (fun i => if i ∈ U then n' else 0) r l) :=
    fun l => AdmissibleScales.finite_ball_weight_bound_1 g _ r l
  have h_mem_1684 : g.β⁻¹ ≤ sc.τ := h_loc_2028.1.2
  have h_loc_15996 : AdmissibleScale cF sc g sc.T := AdmissibleScales.admissible_scale_of_le (by omega) h_le_1680
  have h_loc_23403 : (g.β * sc.T) ^ cF ≤ sc.G := (h_le_6887 cF (by omega)).trans hG
  have invariant_pair_approx : ∀ l : Fin (r + 1), w.InvariantPairApproximation sc q' (finite_ball_weight_2 g (fun i => if i ∈ U then n' else 0) r l) := fun l =>
    (h_loc_23296 w sc g h_loc_15996 h_loc_23403 he h_mem_1684 _ q' (hst l) (hon l) (hle l) (h_le_6392 cF (by omega)) h_le_4584).some
  have h_loc_21943 : ∀ l : Fin (r + 1),
      w.InvariantPairApproximation sc q' (fun j μ => finite_ball_weight_2 g (fun i => if i ∈ U then n' else 0) r l j μ - 1 / 2) := fun l =>
    (h_loc_23296 w sc g h_loc_15996 h_loc_23403 he h_mem_1684 _ q' (AdmissibleScales.nonnegative_family_bound_sub _ (hst l)) (AdmissibleScales.ball_bound_sub_const _ (hon l))
      (fun j μ => tsub_le_self.trans (hle l j μ)) (h_le_6392 cF (by omega)) h_le_4584).some
  have hi₀' : ⌈(C₁ : ℝ) * Real.log Θ / g.η⌉₊ ≤ i₀ := by
    refine le_trans (Nat.ceil_mono ?_) hi₀
    have hl : 0 ≤ Real.log Θ := Real.log_nonneg h_le_5806
    have hC : (C₁ : ℝ) ≤ ((max C₁ 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left C₁ 1
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hl) g.inv_sq_pos.le
  have h_loc_11315 : (C₁ : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c₁ ≤ q' := by
    have hC : (C₁ : ℝ) ^ r ≤ ((max C₁ 1 : ℕ) : ℝ) ^ r :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le_max_left C₁ 1) r
    have hb : 0 ≤ (g.β * sc.T) ^ c₁ := pow_nonneg (by linarith) _
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hC hY) (h_le_6887 c₁ (by omega)) hb
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hY)).trans hq'
  have hA := h1 w sc g (AdmissibleScales.finite_measure_scale_bounds_mono (by omega) h_loc_2028) (AdmissibleScales.admissible_scale_of_le (by omega) h_le_1680)
    ((h_le_6887 c₁ (by omega)).trans hG) h_loc_22471 ((pow_le_pow_right₀ continuous_matrix_eq (by omega)).trans h_le_4697) he Θ r hr1 hrn h_loc_3961 hΘ
    ((pow_le_pow_right₀ h_le_5806 (by omega)).trans theta_pow_le_scale_1) h_loc_24771 h_arg_9368 hη ϖ i₀ hi₀' hK hϖ
    (fun i => if i ∈ U then n' else 0) hf_le h_loc_7689 R hR1 h_le_389 q q' hlo_172 exh_100 h_loc_11315 J invariant_pair_approx
  have h_loc_10263 := FiniteIndexData.SquareCornerBounds.global_bound_of_projective_image (5 * r : ℝ≥0) hA
  have hB := AdmissibleScales.invariant_smul_global_bound (w := w) (10 * r : ℝ≥0) (1 / 2)
    (Inv_100.wei_100 fun α : Unit × Fin (r + 1) => (invariant_pair_approx α.2).toEquivariantApproximation.toInv_100)
  rw [show (10 * r : ℝ≥0) * (1 / 2) = 5 * r by apply NNReal.eq; push_cast; ring] at hB
  have h_loc_19177 : FiniteMeasureScaleBounds h_arg_3430 sc g := AdmissibleScales.finite_measure_scale_bounds_mono (by omega) h_loc_2028
  have h_loc_11357 : AdmissibleScale nat_matrix_to_real sc g sc.T := AdmissibleScales.admissible_scale_of_le (by omega) h_le_1680
  have h_loc_24413 : (g.β * sc.T) ^ nat_matrix_to_real ≤ sc.G := (h_le_6887 nat_matrix_to_real (by omega)).trans hG
  have height_bihomogeneous_le : ∀ l : Fin (r + 1),
      FiniteIndexData.SquareCornerBounds (FiniteIndexData.global_bound_of_projective_image (1 / 2) (invariant_pair_approx l).toEquivariantApproximation.toInv_100) (h_loc_21943 l).toEquivariantApproximation.toInv_100 (prime_power_residue_family_condition.neg_mul_error_bound sc 4) := fun l =>
    h_le_7125 w sc g h_loc_19177 h_loc_11357 h_loc_24413 h_loc_22471 he _ n' h_arg_6825 (AdmissibleScales.finite_ball_weight_bound_3 g U n' r l) (hle l) (hon l) i₀ _
      (AdmissibleScales.log_ceiling_estimate g hK) (AdmissibleScales.exp_ceil_log_le g sc.hundred_le_thirtieth_power) (AdmissibleScales.indicator_ball_weight_bound g U n' r l i₀ ϖ hϖ hU)
      q q' rat_norm_inv_two_le_one h_loc_14944 exh_100 (h_le_6392 nat_matrix_to_real (by omega)) (invariant_pair_approx l) (h_loc_21943 l)
  have h_loc_20242 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := Real.rpow_nonneg adj_101.le _
  have hC := IntegralEstimates_1.square_corner_family_bound_1 (θ := 1 / 2) h_loc_20242 (fun α : Unit × Fin (r + 1) => invariant_pair_approx α.2)
    (fun α => h_loc_21943 α.2) (fun α => height_bihomogeneous_le α.2)
  have hC' := FiniteIndexData.SquareCornerBounds.smul (10 * r : ℝ≥0) hC
  have stable_subspace_of_commuting_span : ∀ l : Fin (r + 1), finite_ball_weight_1 g U r l =
      (10 : ℝ≥0) • (fun j μ => finite_ball_weight_2 g (fun i => if i ∈ U then n' else 0) r l j μ - 1 / 2) := by
    intro l
    rw [AdmissibleScales.indicator_ball_weight_sub_half g U hr1 h_loc_19079 l, smul_smul]
    norm_num
  have hD := IntegralEstimates_1.weighted_product_comparison (10 : ℝ≥0) (fun α : Unit × Fin (r + 1) => h_loc_21943 α.2)
    (fun α => cast (congrArg (fun b => w.InvariantPairApproximation sc q' b) (stable_subspace_of_commuting_span α.2)) (J' α.2))
  have hD' := FiniteIndexData.SquareCornerBounds.smul (r : ℝ≥0) hD
  have h_loc_19903 : (Inv_100.wei_100 fun α : Unit × Fin (r + 1) =>
      (cast (congrArg (fun b => w.InvariantPairApproximation sc q' b) (stable_subspace_of_commuting_span α.2)) (J' α.2)).toEquivariantApproximation.toInv_100) =
      Inv_100.wei_100 fun α : Unit × Fin (r + 1) => (J' α.2).toEquivariantApproximation.toInv_100 := by
    congr 1
    funext α
    exact pair_approximation_preserves_data (stable_subspace_of_commuting_span α.2) (J' α.2)
  intro X hX
  have e1 := h_loc_10263 X hX
  have e2 := hB X hX
  have spe_100 := hC' X hX
  have finite_prime_condition_of_max_valuation_diff := hD' X hX
  rw [h_loc_19903] at finite_prime_condition_of_max_valuation_diff
  have hd : (Inv_100.smul (10 * r : ℝ≥0) (Inv_100.wei_100 fun α : Unit × Fin (r + 1) => (h_loc_21943 α.2).toEquivariantApproximation.toInv_100)).Y X =
      (Inv_100.smul (r : ℝ≥0) (Inv_100.smul 10 (Inv_100.wei_100 fun α : Unit × Fin (r + 1) => (h_loc_21943 α.2).toEquivariantApproximation.toInv_100))).Y X := by
    show (10 * r : ℝ≥0) • _ = (r : ℝ≥0) • (10 : ℝ≥0) • _
    rw [smul_smul, mul_comm]
  rw [← hd] at finite_prime_condition_of_max_valuation_diff
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) = ((r + 1 : ℕ) : ℝ) := by simp
  rw [hcard] at spe_100 finite_prime_condition_of_max_valuation_diff
  have hle_121 := hE sc ce (by omega) he Θ r h_loc_3961 hΘ ((pow_le_pow_right₀ h_le_5806 (by omega)).trans theta_pow_le_scale_1)
  have h_loc_16003 := dist_triangle4 ((FiniteIndexData.global_bound_of_projective_image (5 * r : ℝ≥0) (modular_invariant_family r 0 J q' ϖ R)).Y X)
    ((FiniteIndexData.global_bound_of_projective_image (5 * r : ℝ≥0) (Inv_100.smul (10 * r : ℝ≥0)
      (Inv_100.wei_100 fun α : Unit × Fin (r + 1) => (invariant_pair_approx α.2).toEquivariantApproximation.toInv_100))).Y X)
    ((Inv_100.smul (10 * r : ℝ≥0) (FiniteIndexData.global_bound_of_projective_image (1 / 2)
      (Inv_100.wei_100 fun α : Unit × Fin (r + 1) => (invariant_pair_approx α.2).toEquivariantApproximation.toInv_100))).Y X)
    ((Inv_100.smul (10 * r : ℝ≥0) (Inv_100.wei_100 fun α : Unit × Fin (r + 1) => (h_loc_21943 α.2).toEquivariantApproximation.toInv_100)).Y X)
  have h_loc_4331 := dist_triangle ((FiniteIndexData.global_bound_of_projective_image (5 * r : ℝ≥0) (modular_invariant_family r 0 J q' ϖ R)).Y X)
    ((Inv_100.smul (10 * r : ℝ≥0) (Inv_100.wei_100 fun α : Unit × Fin (r + 1) => (h_loc_21943 α.2).toEquivariantApproximation.toInv_100)).Y X)
    ((Inv_100.smul (r : ℝ≥0) (Inv_100.wei_100 fun α : Unit × Fin (r + 1) => (J' α.2).toEquivariantApproximation.toInv_100)).Y X)
  linarith

end ExtendedRiemannHypothesis_1.Full_1.LocalPlaceEstimates
