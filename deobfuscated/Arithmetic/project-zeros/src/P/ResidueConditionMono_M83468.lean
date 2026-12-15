module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.CubicSplittingHeightData_M71756
public import P.SquareCornerBoundsMap_M16091
public import P.SiegelUniformizationFstOfProd_M67785
public import P.RescaledIntervalsEqMin_M75229

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2.FiniteWeightedSums

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

theorem affine_relation_system_map {P : RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AffineRelationSystem m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : Monotone f)
    (eq_zero_of_rat_mul_integral : f 0 = 0) (hf1 : ∀ z, z ≤ 1 → f z ≤ 1) : RootEnumerationCertificate.AffineRelationSystem (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨hanti, hle, house_zero_2, hsupp⟩ := hP
  refine ⟨fun k i j hij => hf (hanti k hij), fun j k => hf1 _ (hle j k),
    fun j k hj => by simp only [house_zero_2 j k hj, eq_zero_of_rat_mul_integral], fun j k eva_108 => hsupp j k ?_⟩
  intro h0
  apply eva_108
  simp only [h0, eq_zero_of_rat_mul_integral]

theorem concatenate_intervals_map (P : RootEnumerationCertificate) (f : ℝ≥0 → ℝ≥0) (eq_zero_of_rat_mul_integral : f 0 = 0) (h η : ℝ) :
    RootEnumerationCertificate.concatenate_intervals (fun j k => f (P j k)) h η = fun j μ => f (P.concatenate_intervals h η j μ) := by
  funext j μ
  unfold RootEnumerationCertificate.concatenate_intervals
  split_ifs <;> simp [eq_zero_of_rat_mul_integral]

theorem residue_condition_mono {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ]
    {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : Inv_100 w (∀ α, ZMod (q α))}
    {lo U U' δ δ' : ℝ} (h : prime_power_residue_family_condition.siegel_scale_bounds sc p y lo U δ) (hU : U' ≤ U) (hδ : δ ≤ δ') :
    prime_power_residue_family_condition.siegel_scale_bounds sc p y lo U' δ' := by
  unfold prime_power_residue_family_condition.siegel_scale_bounds at h ⊢
  intro Q _ hQ h_le_4437 J
  exact FiniteIndexData.family_le_mono (h Q hQ (fun α => ⟨(h_le_4437 α).1, (h_le_4437 α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

theorem million_mul_log_le_1 {S : ℝ} (hS : (10 : ℝ) ^ 20 ≤ S) : 1000000 * Real.log S ≤ S := by
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have ht := Real.sqrt_nonneg S
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have h_loc_3078 : (10000000000 : ℝ) ≤ Real.sqrt S := by
    have := Real.sqrt_le_sqrt hS
    rwa [show ((10 : ℝ) ^ 20) = (10000000000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have exh_100 : Real.log S = 2 * Real.log (Real.sqrt S) := by
    rw [Real.log_sqrt hS0.le]; ring
  have hl := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) h_loc_3078)
  have hm : (10000000000 : ℝ) * Real.sqrt S ≤ Real.sqrt S * Real.sqrt S :=
    mul_le_mul_of_nonneg_right h_loc_3078 ht
  linarith

theorem half_mul_le_one_1 {z : ℝ≥0} (hz : z ≤ 2) : (1 / 2 : ℝ≥0) * z ≤ 1 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  linarith

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2.FiniteWeightedSums

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

theorem exists_uniform_weight_constants (hH : galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → RootEnumerationCertificate)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ),
    CubicSplittingHeightData ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em →
    ∀ Y : RationalBoxApproximation_1 w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em,
    prime_power_residue_family_condition.siegel_scale_bounds sc (Sum.elim (fun α => (rescale_root_certificate (a α) (1 / 2)).concatenate_intervals h η) fun α => (root_certificate_sub_const (a α) (1 / 2)).concatenate_intervals h η)
      (exi_108 (Equiv.sumPiEquivProdPi fun s : σ ⊕ σ => ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s))
        (PrimeLocalAnalysis.uniform_fibers_of_equiv _) (prime_power_residue_family_condition.square_corner_bounds_map_1 (1 / 2) (fun _ : σ => q₂) Y.y))
      (3 * sc.n * Real.log sc.Y) (U - c * Real.log sc.T) (δ + prime_power_residue_family_condition.neg_mul_error_bound sc 9) := by
  obtain ⟨tot_100, hC⟩ := FiniteWeightedSums.entropy_of_power_bounds hH
  refine ⟨max tot_100 20, fun ce hce => ?_⟩
  have h_le_6270 : tot_100 ≤ ce := le_trans (le_max_left _ _) hce
  have h_le_1902 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  obtain ⟨c₁, hc₁⟩ := hC ce h_le_6270
  refine ⟨c₁ + 10000, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H Y
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_lt_325 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_loc_18456 : Θ ^ 10000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_5806 (by omega)) H.step.pow_le
  have h_le_1820 : Θ ^ 10 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e1 : ((Θ ^ 10) ^ 1000) ^ ((1000 : ℕ) : ℝ)⁻¹ = Θ ^ 10 :=
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have e2 : (Θ ^ 10) ^ 1000 = Θ ^ 10000 := by rw [← pow_mul]
    rw [e2] at e1
    rw [← e1, show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_le_rpow (by positivity) h_loc_18456 (by positivity)
  have h_loc_6700 : (10 : ℝ) ^ 20 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (100 : ℝ) ^ 10 ≤ Θ ^ 10 := pow_le_pow_left₀ (by norm_num) hΘ 10
    have e : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have h_le_6265 := FiniteWeightedSums.million_mul_log_le_1 h_loc_6700
  have h_loc_3903 : Real.log sc.T = 1000 * Real.log (sc.T ^ (1 / 1000 : ℝ)) := by
    rw [Real.log_rpow adj_101]; ring
  have h_le_2591 : (100 : ℝ) ≤ Θ ^ 9 := le_trans hΘ (le_self_pow₀ h_le_5806 (by norm_num))
  have h_loc_13636 : 100 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e : Θ ^ 10 = Θ ^ 9 * Θ := by ring
    have := mul_le_mul_of_nonneg_right h_le_2591 (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hST : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_loc_22471 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := by
    refine ⟨?_, by linarith [H.step.log_growth_bound_1], ?_⟩
    · have h1 : (100 : ℝ) ^ c ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hΘ c
      have h2 : (100 : ℝ) ^ 2500 ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (10 : ℝ) ^ 5000 = 100 ^ 2500 := by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      calc (10 : ℝ) ^ 5000 = 100 ^ 2500 := h3
        _ ≤ 100 ^ c := h2
        _ ≤ Θ ^ c := h1
        _ ≤ sc.T := H.step.pow_le
    · rw [H.exists_normal_closure_valuations.eval_fderiv_eq_sum, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg adj_101.le, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 h_le_1902)
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.step.names]
  have hU' : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.root_submonoid_le]
  have hθ : (1 / 2 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have h_ne_zero_1249 : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_loc_22210
    have e : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by push_cast; ring
    rw [e]; linarith
  have hp : ∀ α j μ, (a α).concatenate_intervals h η j μ ≤ 1 := fun α j μ => by
    unfold RootEnumerationCertificate.concatenate_intervals
    split_ifs
    exacts [(H.box_parametrization_affine_relations α).2.1 _ _, zero_le_one]
  have hq4 : (q₂ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) (Nat.cast_nonneg _)) H.second_modulus_mul_time_pow_le
  have h_mem_2319 : Real.log q + 30 * Real.log sc.T ≤ U := by linarith [H.measure_eq_1, H.hundred_le_u_of_scale_separation]
  have h_le_4108 : ∀ z : ℝ, 0 ≤ z → z ≤ z * sc.T ^ 10 := fun z hz => le_mul_of_one_le_right hz (one_le_pow₀ pol_110)
  have curve_point_vanishing_of_fiber_hypotheses : (q₃ : ℝ) ≤ q₁' := (h_le_4108 _ (Nat.cast_nonneg _)).trans H.mul_tenth_pow_le
  have c2 : (q₁' : ℝ) ≤ q₂ := (h_le_4108 _ (Nat.cast_nonneg _)).trans H.scaled_modulus_le
  have c1 : (q₂ : ℝ) ≤ q := (h_le_4108 _ (Nat.cast_nonneg _)).trans H.second_modulus_mul_time_pow_le
  have hh : 0 < h := lt_of_lt_of_le (pow_pos adj_101 c) H.exists_normal_closure_valuations.scale_pow_le_2
  have hη : 0 < η := H.step.coeff_gap_sub_one
  have complex_coordinates : η ≤ 1 / 50 := by linarith [H.step.error_le_inv_two_pow]
  have h_loc_17807 : η⁻¹ ≤ sc.T - 1 := by linarith [H.step.eta]
  have hmn : m ≤ sc.n := by exact_mod_cast H.nat_abs_le_level_bound
  have valuation_matrix_extension_bound : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ z, z ≤ 1 → f z ≤ 1) →
      ∀ (g : ℕ → ℝ → ℝ≥0) (α : σ), (∀ j μ, g j μ = f ((a α).concatenate_intervals h η j μ)) →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ U + 30 * Real.log sc.T →
      Nonempty (w.InvariantPairApproximation sc Q g) := by
    intro f hf eq_zero_of_rat_mul_integral hf1 g α hg Q _ hQ h_le_4437
    have has_independent_restrictions : g = fun j μ => f ((a α).concatenate_intervals h η j μ) := funext fun j => funext fun μ => hg j μ
    subst has_independent_restrictions
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => f (a α j k)) H.exists_normal_closure_valuations hη complex_coordinates h_loc_17807 hmn
      (FiniteWeightedSums.affine_relation_system_map (H.box_parametrization_affine_relations α) f hf eq_zero_of_rat_mul_integral hf1)).1 Q ?_ (by linarith)
    · rwa [FiniteWeightedSums.concatenate_intervals_map _ _ eq_zero_of_rat_mul_integral] at key
    · calc sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃ := H.scale_product_le_third_modulus
        _ ≤ q₁' := curve_point_vanishing_of_fiber_hypotheses
        _ ≤ q₂ := c2
        _ ≤ q := c1
        _ ≤ q * sc.T ^ 10 := h_le_4108 _ (Nat.cast_nonneg _)
        _ ≤ Q := hQ
  have hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) ((a α).concatenate_intervals h η)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) (fun j μ => min ((a α).concatenate_intervals h η j μ) (1 / 2))) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) (fun j μ => (a α).concatenate_intervals h η j μ - 1 / 2)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • (a α).concatenate_intervals h η)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) •
          ((a α).concatenate_intervals h η + fun j μ => min ((a α).concatenate_intervals h η j μ) (1 / 2)))) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) •
          ((a α).concatenate_intervals h η + fun j μ => (a α).concatenate_intervals h η j μ - 1 / 2))) := by
    intro Q _ hQ h_le_4437 α
    have h_loc_7882 := hQ α
    have h_loc_14275 := (h_le_4437 α).2
    refine ⟨valuation_matrix_extension_bound (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α) h_loc_7882 h_loc_14275,
      valuation_matrix_extension_bound (fun z => min z (1 / 2)) (fun _ _ h_loc_20426 => min_le_min_right _ h_loc_20426) (by simp)
        (fun z hz => (min_le_left _ _).trans hz) _ α (fun _ _ => rfl) (Q α) h_loc_7882 h_loc_14275,
      valuation_matrix_extension_bound (fun z => z - 1 / 2) (fun _ _ h_loc_20426 => tsub_le_tsub_right h_loc_20426 _) (zero_tsub _)
        (fun z hz => tsub_le_self.trans hz) _ α (fun _ _ => rfl) (Q α) h_loc_7882 h_loc_14275,
      valuation_matrix_extension_bound (fun z => (1 / 2 : ℝ≥0) * z) (fun _ _ h_loc_20426 => mul_le_mul_of_nonneg_left h_loc_20426 (by positivity)) (mul_zero _)
        (fun z hz => FiniteWeightedSums.half_mul_le_one_1 (hz.trans one_le_two)) _ α (fun _ _ => rfl) (Q α) h_loc_7882 h_loc_14275,
      valuation_matrix_extension_bound (fun z => (1 / 2 : ℝ≥0) * (z + min z (1 / 2)))
        (fun _ _ h_loc_20426 => mul_le_mul_of_nonneg_left (add_le_add h_loc_20426 (min_le_min_right _ h_loc_20426)) (by positivity)) (by simp)
        (fun z hz => FiniteWeightedSums.half_mul_le_one_1 ((add_le_add hz ((min_le_left _ _).trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) h_loc_7882 h_loc_14275,
      valuation_matrix_extension_bound (fun z => (1 / 2 : ℝ≥0) * (z + (z - 1 / 2)))
        (fun _ _ h_loc_20426 => mul_le_mul_of_nonneg_left (add_le_add h_loc_20426 (tsub_le_tsub_right h_loc_20426 _)) (by positivity)) (by simp)
        (fun z hz => FiniteWeightedSums.half_mul_le_one_1 ((add_le_add hz (tsub_le_self.trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) h_loc_7882 h_loc_14275⟩
  have h_le_6472 : sc.lo ≤ sc.Y := by
    obtain ⟨IntegralFieldRealization, h_le_7967⟩ :=
      Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
    exact ((sc.exists_computable_growth_exponent IntegralFieldRealization h_le_7967).1).trans (sc.exists_computable_growth_exponent IntegralFieldRealization h_le_7967).2
  have h_le_3732 : 1 ≤ h := le_trans (one_le_pow₀ pol_110) H.exists_normal_closure_valuations.scale_pow_le_2
  have h_loc_16353 : sc.T ≤ h * sc.T := le_mul_of_one_le_left adj_101.le h_le_3732
  have h_loc_9766 : (5 : ℝ) ≤ sc.Y := by
    have : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
    linarith [H.exists_normal_closure_valuations.lower_scale_ge]
  have hcell : ∀ α, ∃ ζ : ResidueCellEstimate w sc q₂ (fun j μ => (a α).concatenate_intervals h η j μ - 1 / 2), prime_power_residue_family_condition.ResidueMomentBounds ζ := by
    intro α
    have key := (hc₁ c (by omega) B x w sc h η m (root_certificate_sub_const (a α) (1 / 2)) H.exists_normal_closure_valuations hη complex_coordinates h_loc_17807 hmn
      (FiniteWeightedSums.affine_relation_scale_root (H.box_parametrization_affine_relations α) _)).2 q₂ ?_ ?_
    · rwa [FiniteWeightedSums.concatenate_intervals_scale] at key
    · calc (5 : ℝ) ^ m * sc.T ^ c ≤ sc.Y ^ sc.n * (h * sc.T) ^ c := by
            refine mul_le_mul ?_ (pow_le_pow_left₀ adj_101.le h_loc_16353 c) (pow_nonneg adj_101.le _)
              (pow_nonneg (by linarith) _)
            exact (pow_le_pow_right₀ (by norm_num) hmn).trans (pow_le_pow_left₀ (by norm_num) h_loc_9766 _)
        _ ≤ q₃ := H.scale_product_le_third_modulus
        _ ≤ q₁' := curve_point_vanishing_of_fiber_hypotheses
        _ ≤ q₂ := c2
    · have h_loc_9079 : (0 : ℝ) < q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₂)
      have := Real.log_le_log h_loc_9079 c1
      linarith [H.measure_eq_1]
  have key := prime_power_residue_family_condition.ultrascale_weight_estimate (p := fun α => (a α).concatenate_intervals h η) (θ := (1 / 2 : ℝ≥0)) (q' := fun _ : σ => q₂)
    h_loc_22471 hσ hU' hθ h_ne_zero_1249 hp (fun _ => hq4) (fun _ => h_mem_2319) Y.y hex hcell Y.abv
  simp only [FiniteWeightedSums.rescaled_intervals_eq_min, FiniteWeightedSums.concatenate_intervals_scale]
  refine FiniteWeightedSums.residue_condition_mono key ?_ ?_
  · have hlo_156 : (10 : ℝ) ≤ c := by exact_mod_cast (show 10 ≤ c by omega)
    have := mul_le_mul_of_nonneg_right hlo_156 h_lt_325
    linarith
  · have : prime_power_residue_family_condition.neg_mul_error_bound sc 4 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
      unfold prime_power_residue_family_condition.neg_mul_error_bound
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    linarith

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2
