module

public import P.CubicSplittingHeightData_M17872
public import P.LocalExponentSumSubCorrection_M52190
public import P.SeparatedScaleBounds_M23067
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.RationalMatrixAlgebraConditions_M91135
public import P.ResidueConditionMono_M52460
public import P.CubicHeightEstimate_M12678
public import P.ExistsUniformEndpointScaleExponent_M64863
public import P.DistAddRightLe_M32730
public import P.ExistsPrimeEndpointExponent_M23011
public import P.ExistsGaloisWeightThreshold_M55906
public import P.CombinedErrorLeInv_M86273
public import P.BoxTransformInjective_M08062
public import P.IndexedSiegelFamilyEstimate_M27824
public import P.SumMeasureApply_M49890
public import P.ExistsSiegelUniformizationExtension_M85948
public import P.DistZeroEqLocalTestNorm_M42848
public import P.FlatConditionTranspose_M03472

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FiniteMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem root_window_weight_support {σ : Type} {P : σ → RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hk₀ : 0 ≤ k₀) (hr : Real.exp (k₁ * η) ≤ 1.9) (hP : ∀ α, (P α).AffineRelationSystem m k₀ k₁) :
    ∀ α j μ, root_window_weight h η P α j μ ≠ 0 → h ≤ μ ∧ μ ≤ 19 / 10 * h := by
  intro α j μ eva_108
  simp only [root_window_weight, RootEnumerationCertificate.concatenate_intervals] at eva_108
  split_ifs at eva_108 with hμ
  · obtain ⟨hlo, hhi⟩ := (hP α).2.2.2 j _ eva_108
    have h_loc_12434 : 0 < μ / h := div_pos hμ hh
    constructor
    · have h1 : 0 < ⌈Real.log (μ / h) / η⌉ := by omega
      have h2 : 0 < Real.log (μ / h) / η := Int.ceil_pos.1 h1
      have h3 : 0 < Real.log (μ / h) := by
        rw [← div_mul_cancel₀ (Real.log (μ / h)) hη.ne']; exact mul_pos h2 hη
      have h4 : 1 < μ / h := by
        by_contra hc
        push_neg at hc
        have := Real.log_nonpos h_loc_12434.le hc
        linarith
      exact ((one_lt_div hh).1 h4).le
    · have h1 : ⌈Real.log (μ / h) / η⌉ ≤ k₁ := by omega
      have h2 : Real.log (μ / h) / η ≤ k₁ := Int.ceil_le.1 h1
      have h3 : Real.log (μ / h) ≤ k₁ * η := (div_le_iff₀ hη).1 h2
      have h4 : μ / h ≤ Real.exp (k₁ * η) := (Real.log_le_iff_le_exp h_loc_12434).1 h3
      norm_num at hr
      have h5 : μ / h ≤ 19 / 10 := by linarith
      exact (div_le_iff₀ hh).1 h5
  · exact absurd rfl eva_108

theorem endpoint_order_one {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : endpoint_order_condition Pl h_arg_11590 σ) (Q : σ → ℕ) (α : σ) : e.skew_adjoint_of_hermitian_contraction 1 Q α = Q α := by
  unfold endpoint_order_condition.skew_adjoint_of_hermitian_contraction
  split <;> simp

theorem endpoint_root_weight_inr {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : endpoint_order_condition Pl h_arg_11590 σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (i : h_arg_11590) :
    root_window_weight h η (endpoint_root_certificate e h η lam A f) (e (Sum.inr i)) = root_window_weight h η (root_certificate_family A f) (e (Sum.inr i)) := by
  funext j μ
  simp [root_window_weight, endpoint_root_certificate, endpoint_order_condition.weighted_root_certificates, RootEnumerationCertificate.concatenate_intervals]

theorem local_test_le_add_of_dist_le {w : com_125.FlatUltrafilterModel} {x x' : w.A.M.F} {d : ℝ} (h : dist x x' ≤ d) : isi_100 x ≤ d + isi_100 x' := by
  rw [← prime_power_residue_family_condition.NumberFieldIntegration_1.dist_zero_eq_local_test_norm x, ← prime_power_residue_family_condition.NumberFieldIntegration_1.dist_zero_eq_local_test_norm x']
  linarith [dist_triangle x x' 0]

theorem two_div_le_error {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {t : ℝ} (ht : sc.T ≤ t) : 2 / t ≤ o₁ sc := by
  have pol_110 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have integral_base_eq : (4 : ℝ) ≤ sc.T :=
    le_trans ((by norm_num : (4 : ℝ) ≤ 10).trans (le_self_pow₀ (by norm_num) (by norm_num))) pol_110
  clear pol_110
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) integral_base_eq
  have ho : o₁ sc = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := rfl
  have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    have : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := this
      _ ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) integral_base_eq (by norm_num)
  have h3 : sc.T ^ (1 / 2 : ℝ) ≤ sc.T ^ (1 - (1 / 3 : ℝ) ^ 5) :=
    Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) integral_base_eq) (by norm_num)
  have h4 : sc.T ^ (1 - (1 / 3 : ℝ) ^ 5) * sc.T⁻¹ = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add adj_101]; ring_nf
  have exc_101 : 0 < t := lt_of_lt_of_le adj_101 ht
  rw [ho, ← h4]
  calc 2 / t ≤ 2 / sc.T := div_le_div_of_nonneg_left (by norm_num) adj_101 ht
    _ = 2 * sc.T⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ sc.T ^ (1 - (1 / 3 : ℝ) ^ 5) * sc.T⁻¹ :=
        mul_le_mul_of_nonneg_right (h2.trans h3) (inv_nonneg.2 adj_101.le)

theorem fourth_error_le_tolerance {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) : prime_power_residue_family_condition.neg_mul_error_bound sc 4 ≤ o₁ sc := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound
  exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)

theorem sqrt_mul_error_le_tolerance {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {M : ℝ} (hM1 : 1 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Real.sqrt M * prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ o₁ sc := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have hS : Real.sqrt M ≤ M :=
    calc Real.sqrt M ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = M := Real.sqrt_sq (by linarith)
  unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound
  calc Real.sqrt M * sc.T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-((1 / 3 : ℝ) ^ 1)) :=
        mul_le_mul_of_nonneg_right (hS.trans hM) (Real.rpow_nonneg adj_101.le _)
    _ = sc.T ^ ((1 / 1000 : ℝ) + -((1 / 3 : ℝ) ^ 1)) := (Real.rpow_add adj_101 _ _).symm
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)

theorem ratio_le_tolerance {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {M t : ℝ} (first_period_eq : 0 ≤ M) (hM : M ≤ sc.T)
    (ht : sc.T ^ 3 ≤ t) : 30 * M / t ≤ o₁ sc := by
  have h_loc_7889 : (15 : ℝ) ≤ sc.T :=
    le_trans ((by norm_num : (15 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have exc_101 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h1 : 30 * M / t ≤ 2 / sc.T := by
    rw [div_le_div_iff₀ exc_101 adj_101]
    have h2 : 30 * M * sc.T ≤ 30 * sc.T * sc.T := by nlinarith
    have h3 : 30 * sc.T * sc.T ≤ 2 * sc.T ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left h_loc_7889 (sq_nonneg sc.T)]
    linarith
  exact h1.trans (two_div_le_error hT le_rfl)

theorem exists_endpoint_measure_constant (hS : com_125.galois_field_measure_condition) : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : endpoint_order_condition Pl h_arg_11590 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R'' : ℕ}
    (hH : CubicSplittingHeightData sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    RationalMatrixAlgebraConditions c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → ParametricSpecializationBounds a ν Hn wi →
    (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' → (R'' : ℝ) ≤ sc.G ^ 7 →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (q α) ∧ zc + c * Real.log sc.T ≤ Real.log (e.skew_adjoint_of_hermitian_contraction a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.skew_adjoint_of_hermitian_contraction a q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.skew_adjoint_of_hermitian_contraction a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ Fintype.card σ →
    ∀ (ζ : ∀ α, ResidueCellEstimate w sc (q α) (root_window_weight h η (root_certificate_family A f) α)), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
      ∀ X : characteristic_locus → Box (e.skew_adjoint_of_hermitian_contraction a q), siegel_uniformization_1 X →
        isi_100 ((e.inv_100 hH.inj wi t R'' hH.val_111 (Inv_100.wei_100 fun α => (ζ α).toInv_100)).Y X) ≤
          Real.sqrt (∑ α, profile_comparison sc.n (root_window_weight h η (endpoint_root_certificate e h η lam A f) α)
            (root_window_weight h η (endpoint_root_certificate e h η lam A f) α)) +
          Θ ^ c * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ) := by
  obtain ⟨bounded_projection_weight, hW⟩ := FiniteFiltrationBounds.exists_galois_weight_threshold hS
  obtain ⟨coordinate_transform, hB⟩ := FiniteIndex_2.exists_endpoint_scale_threshold_1 hS
  obtain ⟨cF, hF⟩ := ResidueFiltration_1.exists_endpoint_modulus_exponent
  obtain ⟨coordinate_field_const, h_le_7967⟩ := PrimeFiltration.exists_prime_endpoint_exponent
  obtain ⟨cS, h_loc_24702⟩ := linear_form_valuation_bound.exists_uniform_endpoint_scale_exponent (bounded_projection_weight + coordinate_transform + 4)
  refine ⟨cS + 2 * (bounded_projection_weight + coordinate_transform + 4) + 2 * cF + coordinate_field_const + 4, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_arg_11590 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R'' hH hE htT h_loc_10017
    hSup hP hR1 h_le_389 _ _ _ _ h_le_491 h_loc_1238 h_le_6445 hUT hσ1 ζ hζ X hX
  classical
  set C := cS + 2 * (bounded_projection_weight + coordinate_transform + 4) + 2 * cF + coordinate_field_const + 4 with hC
  letI : Fintype h_arg_11590 := Fintype.ofInjective (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)
  haveI : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  have h_loc_22471 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := hH.exists_small_power_specialization
  have h_loc_7889 : (15 : ℝ) ≤ sc.T :=
    le_trans ((by norm_num : (15 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_loc_22471.1
  have h_le_4605 : 5000 * Real.log 10 ≤ Real.log sc.T := by
    have h5 := Real.log_le_log (by positivity) h_loc_22471.1
    rw [Real.log_pow] at h5
    push_cast at h5
    exact h5
  have h_loc_9212 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos h_loc_9212
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg h_loc_9212
  have analytic_geometry : C ≠ 0 := by omega
  have nonvanishing_on_closed_ball_of_frequently : ∀ n : ℕ, n ≤ C → (n : ℝ) * Real.log sc.T ≤ (C : ℝ) * Real.log sc.T :=
    fun n hn => mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_loc_3903
  have h_loc_7910 : ∀ n : ℕ, n ≤ C → sc.T ^ n ≤ (t : ℝ) := fun n hn => (pow_le_pow_right₀ h_loc_9212 hn).trans htT
  have h_loc_10696 : sc.T ≤ (t : ℝ) := (le_self_pow₀ h_loc_9212 analytic_geometry).trans htT
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := h_loc_9212.trans h_loc_10696
  have h_le_3732 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ h_loc_9212) hE.cubic_splitting_bound
  have h_loc_7722 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 h_loc_9212
  have h_le_3000 : h * sc.T ≤ sc.G := (le_self_pow₀ h_loc_7722 analytic_geometry).trans hE.bound_eq_trans
  have hle_120 : sc.T ≤ sc.G := le_trans (le_mul_of_one_le_left adj_101.le h_le_3732) h_le_3000
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := h_loc_9212.trans hle_120
  have hne_106 : (0 : ℝ) ≤ sc.G := by linarith
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hσ1
  have h_loc_11725 : (Fintype.card σ : ℝ) ≤ sc.T := hE.step_bound.trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le h_loc_9212 (by norm_num : (1 / 1000 : ℝ) ≤ 1))
  have matrix_comparison_of_local_data : 0 < k := by have := hH.scale_pow_le_current_index_1; omega
  have h_loc_5617 : (1 : ℝ) ≤ Hn := by
    have h1 := hH.nodes ⟨0, matrix_comparison_of_local_data⟩
    have h2 : (1 : ℝ) ≤ (ν ⟨0, matrix_comparison_of_local_data⟩ : ℝ) := by exact_mod_cast h1.1
    linarith [h1.2]
  have h_loc_9334 : (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    hH.jet_submodule_le.trans (Real.rpow_le_rpow_of_exponent_le h_loc_9212 (by norm_num))
  obtain ⟨wi', h_arg_9122⟩ : ∃ wi' : ℤ, wi' = ⌊Hn⌋ := ⟨_, rfl⟩
  have h_loc_11341 : ∀ v, ν v ≤ wi' := fun v => by rw [h_arg_9122]; exact Int.le_floor.2 (hH.nodes v).2
  have h_le_5796 : 1 ≤ wi' := le_trans (hH.nodes ⟨0, matrix_comparison_of_local_data⟩).1 (h_loc_11341 _)
  have h_loc_1355 : (wi' : ℝ) ≤ Hn := by rw [h_arg_9122]; exact Int.floor_le Hn
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = wi' + 1 := ⟨_, rfl⟩
  have h_le_8393 : (s : ℝ) ≤ Hn + 1 := by rw [hs]; push_cast; linarith
  have hs0 : (0 : ℝ) ≤ s := by
    have : (1 : ℝ) ≤ wi' := by exact_mod_cast h_le_5796
    rw [hs]; push_cast; linarith
  have h_loc_24812 : lattice_point_condition ν (s, 1) := ⟨by simp, fun v => by have := h_loc_11341 v; show s - ν v * 1 ≠ 0; omega⟩
  have h_loc_3379 : (1 : ℝ) ≤ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := by
    have : (1 : ℕ) ≤ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ :=
      Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow h_loc_9212 (by norm_num))
    exact_mod_cast this
  have h_loc_19780 : Hn ≤ Hn + ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := le_add_of_nonneg_right (Nat.cast_nonneg _)
  obtain ⟨g, Q, h_ne_zero_368, h_lt_389, -, h_loc_2635, h_mem_1191, hCS, h_le_6758, h_arg_9400⟩ :=
    h_loc_24702 (w := w) hH (hE.mono (by omega)) hSup
      (fun α => by have := (h_le_491 α).1; have := nonvanishing_on_closed_ball_of_frequently cS (by omega); linarith) h_loc_1238
      (fun α => by have := h_le_6445 α; have := nonvanishing_on_closed_ball_of_frequently cS (by omega); linarith) hUT h_loc_5617
  haveI := h_ne_zero_368
  have h_loc_9413 : ∀ α, w.InvariantPairApproximation sc (Q α) (root_window_weight h η (root_certificate_family A f) α) := fun α => Classical.choice (h_arg_9400 α)
  have h_loc_12664 : ∀ n : ℕ, 2 * n ≤ C → ((t : ℝ) * sc.G * sc.T) ^ n ≤ sc.ω.Λ := fun n hn => by
    have h1 : (t : ℝ) * sc.T ≤ sc.G := (mul_le_mul_of_nonneg_right hH.le_of_maximal_lie_bound adj_101.le).trans h_le_3000
    have h2 : (t : ℝ) * sc.G * sc.T ≤ sc.G ^ 2 :=
      calc (t : ℝ) * sc.G * sc.T = sc.G * ((t : ℝ) * sc.T) := by ring
        _ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left h1 hne_106
        _ = sc.G ^ 2 := by ring
    calc ((t : ℝ) * sc.G * sc.T) ^ n ≤ (sc.G ^ 2) ^ n :=
          pow_le_pow_left₀ (mul_nonneg (mul_nonneg (NNReal.coe_nonneg t) hne_106) adj_101.le) h2 n
      _ = sc.G ^ (2 * n) := by rw [← pow_mul]
      _ ≤ sc.G ^ C := pow_le_pow_right₀ continuous_matrix_eq hn
      _ ≤ sc.ω.Λ := hE.power_bound
  have int_109 : siegel_uniformization_1 fun o => e.ex a wi (X o) := uniformization_comp_1 (e.extended_padic_condition hH.val_111 wi) X hX
  have c1 := ResidueIndex.auxiliary_size_estimate_2 (w := w) hH.val_111 hH.truncated_coefficient_le hP.1 hP.2.1 h_loc_5617 hH.scale_power_mul_succ_le hH.field_tower_derivation_property_of_uniformity hH.varpi_sq_eq
    hH.varpi_nonneg hH.inj t R'' (Inv_100.wei_100 fun α => (ζ α).toInv_100) X hX
  have h_loc_12544 : lattice_point_condition ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
    refine ⟨Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -wi, by ring⟩, fun v => ?_⟩
    have h1 := hP.2.2 v
    show (a : ℤ) * wi + 1 - ν v * a ≠ 0
    intro h0
    exact h1 (by linear_combination h0)
  have c2 := ScaledIndexMaps.indexed_siegel_family_estimate hH.inj h_loc_12544 h_loc_24812 t R''
    (fun v => e.int_100 (ν v) (Inv_100.wei_100 fun α => (ζ α).toInv_100)) (fun o => e.ex a wi (X o)) int_109
  have h_loc_19040 : ∀ v, SquareCornerBounds (e.int_100 (ν v) (Inv_100.wei_100 fun α => (ζ α).toInv_100))
      (BlockNormalForm.box_siegel_family_1 e (fun α => (h_loc_9413 α).toEquivariantApproximation.toInv_100) (ν v) q)
      (9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T) := fun v =>
    hW (bounded_projection_weight + coordinate_transform + 4) (by omega) w sc g h_loc_2635 h_mem_1191 e _ m 0 k₁.toNat 5 q Q _ hCS h_loc_9413 ζ hζ
      (by have := (hH.nodes v).1; omega) (hH.nodes v).2 h_loc_19780 hH.scale_power_mul_succ_le hH.field_tower_derivation_property_of_uniformity hH.varpi_sq_eq hH.varpi_nonneg
  have curve_point_vanishing_of_fiber_hypotheses := FiniteMeasure_1.local_test_le_add_of_dist_le (FiniteIndexData.SquareCornerBounds.has_100 hH.inj h_loc_24812 matrix_comparison_of_local_data hH.prime_measure_estimate_pos R'' h_loc_19040 _ int_109)
  haveI : Nonempty (Box Q) := ⟨fun _ => 0⟩
  obtain ⟨B', hB'⟩ := BlowupSequenceOpenCover.LocalMeasures.exists_siegel_uniformization_extension (Θ := Box Q) (fun o => e.ex a wi (X o)) int_109
  have h_mem_481 : siegel_uniformization_1 (exi_114 B' fun o => e.ex a wi (X o)) := ResidueLinearAlgebra.finite_group_coordinate_comparison hB'
  have integer_ring_criterion_of_saturation := hB (bounded_projection_weight + coordinate_transform + 4) (by omega) w sc g h_loc_2635 h_mem_1191 e _ m 0 k₁.toNat 5 q Q _ hCS h (19 / 10 * h)
    (root_window_weight_support (by linarith) hH.inv_sq_pos hH.zero_le_zero_eq hH.ratio hH.ok) le_rfl (by linarith) h_loc_9413 ν hH.inj hH.scale_pow_le_current_index_1 h_loc_9334
    (fun v => by
      have h1 : (1 : ℝ) ≤ ν v := by exact_mod_cast (hH.nodes v).1
      have h2 := (hH.nodes v).2
      rw [abs_le]; constructor <;> linarith)
    t (h_loc_7910 _ (by omega)) hH.le_of_maximal_lie_bound (by rw [← hH.log_node_product_eq_sum]; linarith [hH.scale_product_le_lambda]) (h_loc_12664 _ (by omega)) R'' hR1 h_le_389
    s h_loc_24812 (by rw [abs_le]; constructor <;> linarith) B' _ h_mem_481
  have h_loc_8809 : e.AuxiliarySizeBounds 1 Q := ⟨le_rfl, fun _ => one_dvd _⟩
  haveI : ∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction 1 Q α) := fun α => ⟨by rw [endpoint_order_one]; exact NeZero.ne _⟩
  haveI : Nonempty (Box (e.skew_adjoint_of_hermitian_contraction 1 Q)) := ⟨fun _ => 0⟩
  obtain ⟨V, hV⟩ := BlowupSequenceOpenCover.LocalMeasures.exists_siegel_uniformization_extension (Θ := Box (e.skew_adjoint_of_hermitian_contraction 1 Q)) X hX
  have hX' : siegel_uniformization_1 V := uniformization_comp_1 FiniteIndexData.snd_projection_condition (fun o => (X o, V o)) hV
  have J' : ∀ α, w.InvariantPairApproximation sc (e.skew_adjoint_of_hermitian_contraction 1 Q α) (root_window_weight h η (endpoint_root_certificate e h η lam A f) α) := fun α =>
    Classical.choice ((hSup _ (cubic_height_estimate hH α)).1 (e.skew_adjoint_of_hermitian_contraction 1 Q α) (by rw [endpoint_order_one]; exact (h_le_6758 α).1)
      (by rw [endpoint_order_one]; linarith [(h_le_6758 α).2.1]))
  have h_loc_19163 : ∀ π, w.InvariantPairApproximation sc (Q (e.lo π)) (root_window_weight h η (endpoint_root_certificate e h η lam A f) (e.lo π)) := fun π =>
    Classical.choice ((hSup _ (cubic_height_estimate hH (e.lo π))).1 (Q (e.lo π)) (h_le_6758 _).1
      (by linarith [(h_le_6758 (e.lo π)).2.1]))
  have hle_101 : CubicSplittingHeightData sc h η m k₀ k₁ e f A q 1 ν Hn J ϖ lam t :=
    { hH with val_111 := ⟨le_rfl, fun _ => one_dvd _⟩, truncated_coefficient_le := by norm_num }
  have hP1 : ParametricSpecializationBounds 1 ν Hn wi' := ⟨by omega, h_loc_1355, fun v => by have := h_loc_11341 v; push_cast; omega⟩
  have hprime := h_le_7967 (w := w) hle_101 (hE.mono (by omega)) h_loc_10017 (h_loc_7910 coordinate_field_const (by omega)) hP1
  have h_mem_2083 : sc.T ^ 4 ≤ (g.β * sc.T) ^ (bounded_projection_weight + coordinate_transform + 4) := by
    rw [h_lt_389]
    exact (pow_le_pow_right₀ h_loc_9212 (by omega)).trans
      (pow_le_pow_left₀ adj_101.le (le_mul_of_one_le_left adj_101.le h_le_3732) _)
  have h_loc_12039 : ∀ π, Hn * sc.T ^ 4 * (Q (e.lo π) : ℝ) ≤ Q (e.up π) := fun π => by
    have h1 := hCS.mul_weight_bound π
    have h2 : Hn * sc.T ^ 4 ≤ (Hn + ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) * (g.β * sc.T) ^ (bounded_projection_weight + coordinate_transform + 4) * 1 := by
      rw [mul_one]
      exact mul_le_mul h_loc_19780 h_mem_2083 (by positivity) (add_nonneg (by linarith) (Nat.cast_nonneg _))
    exact (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)).trans h1
  have h_lt_366 : (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R'' := by
    have h_le_4013 : (t : ℝ) ≤ t * sc.G := le_mul_of_one_le_right (NNReal.coe_nonneg t) continuous_matrix_eq
    have hA : (t : ℝ) * (2 * sc.G + 1) + 4 ≤ 7 * t * sc.G := by linarith
    have polynomial_matrix_identity_2 : (7 : ℝ) ≤ sc.G ^ 3 :=
      ((by norm_num : (7 : ℝ) ≤ 15).trans (h_loc_7889.trans hle_120)).trans
        (le_self_pow₀ continuous_matrix_eq (by norm_num))
    have h_le_1064 : sc.G * (7 * t * sc.G) ≤ t * sc.G ^ 5 := by
      have := mul_le_mul_of_nonneg_left polynomial_matrix_identity_2 (by positivity : (0 : ℝ) ≤ t * sc.G ^ 2)
      linarith
    calc (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4)
        ≤ sc.G * ((t : ℝ) * (2 * sc.G + 1) + 4) := mul_le_mul_of_nonneg_right (h_loc_11725.trans hle_120)
          (add_nonneg (mul_nonneg (NNReal.coe_nonneg t) (by linarith)) (by norm_num))
      _ ≤ sc.G * (7 * t * sc.G) := mul_le_mul_of_nonneg_left hA hne_106
      _ ≤ t * sc.G ^ 5 := h_le_1064
      _ ≤ R'' := by linarith
  have exists_bounded_lattice_generators_1 := hF (w := w) e h_loc_8809 (by norm_num) h_loc_22471 hE.step_bound hH.inj hH.scale_pow_le_current_index_1 h_loc_9334 hH.nodes wi' (by omega) h_loc_1355
    (fun v => by have := h_loc_11341 v; push_cast; omega) hH.log_height_le_small_pow h_loc_12039 t (by exact_mod_cast mem_base_of_mem_dvr_localizations) (h_loc_12664 cF (by omega))
    R'' h_lt_366 (st := root_window_weight h η (root_certificate_family A f)) (st' := root_window_weight h η (endpoint_root_certificate e h η lam A f))
    (endpoint_root_weight_inr e h η lam A f) h_loc_9413 J' h_loc_19163 (Θ * Real.sqrt η / 2) hprime
    (hE.linear_count_le_log_cube.trans (inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ h_loc_9212 (by omega))))
  have h_loc_3646 := exists_bounded_lattice_generators_1 V hX'
  have h_loc_4584 : ((((1 : ℕ) : ℤ) * wi' + 1, ((1 : ℕ) : ℤ)) : ℤ × ℤ) = (s, 1) := by rw [hs]; simp
  rw [h_loc_4584] at h_loc_3646
  have h_loc_6437 : dist ((has_100 hH.inj (s, 1) t R'' fun v => BlockNormalForm.siegel_family_product e (fun α => (h_loc_9413 α).toEquivariantApproximation.toInv_100) (ν v)).Y
      fun o => e.ex 1 wi' (V o))
      ((ResidueSets.box_index_data e h_loc_8809 (fun α => (J' α).toEquivariantApproximation.toInv_100) (fun π => (h_loc_19163 π).toEquivariantApproximation.toInv_100)).Y V) ≤
      Real.sqrt (Fintype.card Pl) * (Θ * Real.sqrt η / 2 + o₁ sc + 30 / t) +
        Fintype.card σ * (prime_power_residue_family_condition.neg_mul_error_bound sc 1 + 30 / t) := h_loc_3646
  have h_loc_23770 : siegel_uniformization_1 fun o => e.ex 1 wi' (V o) := uniformization_comp_1 (e.extended_padic_condition h_loc_8809 wi') V hX'
  have hAdd : siegel_uniformization_1 fun o => combine_residue_families_1 (B' o) (e.ex a wi (X o)) :=
    uniformization_comp_1 BlockNormalForm.combine_residue_coordinates_spec (exi_114 B' fun o => e.ex a wi (X o)) h_mem_481
  have curve_point_bound_of_auxiliary_bounds := FiniteIndexData.int_108
    (has_100 hH.inj (s, 1) t R'' fun v => BlockNormalForm.siegel_family_product e (fun α => (h_loc_9413 α).toEquivariantApproximation.toInv_100) (ν v)) _ _ hAdd h_loc_23770
  have valuation_extension_of_approximation := FiniteMeasure_1.local_test_le_add_of_dist_le h_loc_6437
  have polynomial_reduction_of_finite_count := MeasureIntegral_2.endpoint_integral_estimate e h_loc_8809 h_loc_22471 hE.step_bound J' h_loc_19163 V hX'
  have h_loc_14038 : 2 * (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    have : 2 * Fintype.card Pl ≤ Fintype.card σ := by omega
    exact_mod_cast this
  have hΘ : (17 : ℝ) ≤ Θ := by
    have h2 : Real.log 2 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
    have h3 := Real.log_two_gt_d9
    linarith [hE.scaled_log_sq_le]
  have first_period_eq : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hS0 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have hS1 : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hM1
  have h_le_2847 : Real.sqrt (2 * Fintype.card Pl) ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_le_sqrt h_loc_14038
  have hP' : Real.sqrt (Fintype.card Pl) ≤ Real.sqrt (Fintype.card σ : ℝ) :=
    Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card Pl)])
  have h_le_1001 : 0 ≤ o₁ sc := Real.rpow_nonneg adj_101.le _
  have hlt_103 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have h_loc_21631 := two_div_le_error h_loc_22471 (le_refl sc.T)
  have h_loc_21907 := two_div_le_error h_loc_22471 h_loc_10696
  have h_loc_4842 := fourth_error_le_tolerance h_loc_22471
  have h_loc_14406 := sqrt_mul_error_le_tolerance h_loc_22471 hM1 hE.step_bound
  have h_loc_22030 := ratio_le_tolerance h_loc_22471 first_period_eq h_loc_11725 (h_loc_7910 3 (by omega))
  have h_le_6153 : 30 / (t : ℝ) ≤ o₁ sc :=
    le_trans (div_le_div_of_nonneg_right (by linarith) (NNReal.coe_nonneg t)) h_loc_22030
  have h_le_5220 : Θ ≤ Θ ^ C := le_self_pow₀ (by linarith) analytic_geometry
  have f1 := mul_le_mul_of_nonneg_right h_le_2847 hH.varpi_nonneg
  have f2 : 20 * Real.sqrt (Fintype.card σ : ℝ) / sc.T ≤ 10 * Real.sqrt (Fintype.card σ : ℝ) * o₁ sc :=
    calc 20 * Real.sqrt (Fintype.card σ : ℝ) / sc.T = 10 * Real.sqrt (Fintype.card σ : ℝ) * (2 / sc.T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_loc_21631 (by linarith)
  have map_ring_bifiltration_exp_mul_exp := mul_le_mul_of_nonneg_right hP'
    (add_nonneg (add_nonneg (div_nonneg (mul_nonneg (by linarith) hlt_103) (by norm_num)) h_le_1001)
      (div_nonneg (by norm_num) (NNReal.coe_nonneg t)) : (0 : ℝ) ≤ Θ * Real.sqrt η / 2 + o₁ sc + 30 / t)
  have lie_bracket_matrix_intertwine := mul_le_mul_of_nonneg_left h_le_6153 hS0
  have bracket_eq_zero_of_fixed : (Fintype.card σ : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ Real.sqrt (Fintype.card σ : ℝ) * o₁ sc :=
    calc (Fintype.card σ : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1
        = Real.sqrt (Fintype.card σ : ℝ) * (Real.sqrt (Fintype.card σ : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1) := by
          rw [← mul_assoc, Real.mul_self_sqrt first_period_eq]
      _ ≤ _ := mul_le_mul_of_nonneg_left h_loc_14406 hS0
  have bracket_map_of_fixed_vector : (Fintype.card σ : ℝ) * (30 / t) ≤ o₁ sc :=
    calc (Fintype.card σ : ℝ) * (30 / t) = 30 * Fintype.card σ / t := by ring
      _ ≤ _ := h_loc_22030
  have trace_matrix_mul_vec_eq_zero : o₁ sc ≤ Real.sqrt (Fintype.card σ : ℝ) * o₁ sc := le_mul_of_one_le_left h_le_1001 hS1
  have g1 := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ Θ ^ C by linarith) (mul_nonneg hH.varpi_nonneg hS0)
  have g2 := mul_le_mul_of_nonneg_right (show Θ / 2 ≤ Θ ^ C by linarith) (mul_nonneg hlt_103 hS0)
  have lift_compatibility_of_intertwining := mul_le_mul_of_nonneg_right (show (17 : ℝ) ≤ Θ ^ C by linarith) (mul_nonneg h_le_1001 hS0)
  linarith

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FiniteMeasure_1
