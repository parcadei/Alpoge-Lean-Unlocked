module

public import P.CubicSplittingHeightData_M17872
public import P.SeparatedScaleBounds_M23067
public import P.RationalMatrixAlgebraConditions_M91135
public import P.CubicHeightEstimate_M12678
public import P.EndpointAuxiliaryScaleBound_M09699
public import P.InvariantSiegelFamilyExt_M02823
public import P.ExistsPrimeEndpointExponent_M23011
public import P.DistAddRightLe_M32730
public import P.ErrorBoundTwoLeThree_M73691
public import P.PadicApproximationEstimate_M31082
public import P.RationalMatrixConditionsChangeScale_M14540
public import P.UltrascaleSqrtBound_M09693
public import P.ScaledFiltrationInvariantFamily_M67176
public import P.CombineResidueCoordinatesBijective_M33401
public import P.UniformizationOfBijectiveAction_M14048
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem exists_endpoint_profile_exponent : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : endpoint_order_condition Pl h_arg_11590 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R' : ℕ} {o' δ : ℝ}
    (hH : CubicSplittingHeightData sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    RationalMatrixAlgebraConditions c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → ParametricSpecializationBounds a ν Hn wi → (∀ α, Real.log (q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    ∀ y : Inv_100 w (Box q), (∀ v, wit_102 (e.int_100 (ν v) y) (R' / t) o') →
      prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (root_certificate_family A f)) y lo U δ →
        prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (endpoint_root_certificate e h η lam A f)) (e.inv_100 hH.inj wi t R' hH.val_111 y) lo
          (U - Real.log Hn - 20 * Real.log sc.T) (δ + 100 * o' + 2 * o₁ sc + 100 / t + Θ * Real.sqrt η) := by
  obtain ⟨c₁, h_le_7967⟩ := PrimeFiltration.exists_prime_endpoint_exponent
  obtain ⟨c₂, h_loc_23⟩ := ResidueFiltration_1.exists_endpoint_modulus_exponent
  refine ⟨2 * (c₁ + c₂) + 10, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_arg_11590 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R' o' δ hH hE htc h_loc_10017 hS
    exists_ad_nilpotent_eigenvector_of_row_pairings hqz h_loc_5860 hlo hUT h_mem_2319 y outside_exceptional_primes hab
  classical
  haveI : Fintype h_arg_11590 := Fintype.ofInjective (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)
  intro Q' _ hQ' h_mem_156 J'
  rcases isEmpty_or_nonempty σ with h_loc_19962 | h_ne_zero_434
  · have h0 := FiniteMass_1.scaled_filtration_invariant_family (w := w) (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100)
      (e.inv_100 hH.inj wi t R' hH.val_111 y)
    rw [Fintype.card_eq_zero, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    exact h0
  have hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := hE.exists_small_power_specialization
  have polynomial_relation_iff : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_loc_11725 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hE.step_bound
  have h_loc_1238 : (3 : ℝ) ≤ sc.lo := by
    have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans hE.cubic_splitting_bound
    have h_loc_16353 : (3 : ℝ) ≤ h * sc.T := by nlinarith [sc.hundred_le_thirtieth_power]
    exact h_loc_16353.trans ((le_self_pow₀ (by linarith) (by omega)).trans hE.lower_scale_ge)
  obtain ⟨h_loc_9427, h_arg_12137, -, -, -, -⟩ := ScaledLogFiltration.rational_matrix_conditions_change_scale (c' := c₁) (by omega) hE htc hH.le_of_maximal_lie_bound
  obtain ⟨-, -, h_le_6791, he₂, h_loc_3078, mem_base_of_mem_dvr_localizations⟩ := ScaledLogFiltration.rational_matrix_conditions_change_scale (c' := c₂) (by omega) hE htc hH.le_of_maximal_lie_bound
  have exc_101 : 0 < t := hH.prime_measure_estimate_pos
  have matrix_comparison_of_local_data : 0 < k := by have := hH.scale_pow_le_current_index_1; omega
  have h_le_6175 : 1 ≤ Hn := by
    have h1 := hH.nodes ⟨0, matrix_comparison_of_local_data⟩
    exact le_trans (by exact_mod_cast h1.1) h1.2
  obtain ⟨Q₀, h_arg_12743, h_arg_1944, h_loc_7287, h_arg_8233, h_arg_5261, h_arg_5017, h_arg_10112, h_le_3979⟩ :=
    LogarithmicParameters.endpoint_auxiliary_scale_bound hH.val_111 hH.truncated_coefficient_le h_le_6175 polynomial_relation_iff h_mem_2319 Q' hQ' h_mem_156
  have h_le_8067 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [(h_arg_5261 α).2]
  have h_le_2286 : ∀ α, Real.log (e.skew_adjoint_of_hermitian_contraction a Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [(h_arg_10112 α).2]
  have J₀ : ∀ α, w.InvariantPairApproximation sc (Q₀ α) (root_window_weight h η (root_certificate_family A f) α) := fun α =>
    Classical.choice ((hS _ (hH.ok α)).1 (Q₀ α) (h_arg_5261 α).1 (by linarith [(h_arg_5261 α).2]))
  have J₀' : ∀ α, w.InvariantPairApproximation sc (e.skew_adjoint_of_hermitian_contraction a Q₀ α) (root_window_weight h η (endpoint_root_certificate e h η lam A f) α) := fun α =>
    Classical.choice ((hS _ (cubic_height_estimate hH α)).1 (e.skew_adjoint_of_hermitian_contraction a Q₀ α) (h_arg_10112 α).1 (by linarith [(h_arg_10112 α).2]))
  have h_loc_19163 : ∀ π, w.InvariantPairApproximation sc (Q₀ (e.lo π)) (root_window_weight h η (endpoint_root_certificate e h η lam A f) (e.lo π)) := fun π =>
    Classical.choice ((hS _ (cubic_height_estimate hH (e.lo π))).1 (Q₀ (e.lo π)) (h_arg_5261 (e.lo π)).1
      (by linarith [(h_arg_5261 (e.lo π)).2]))
  have h0 := hab Q₀ h_arg_8233 h_arg_5261 J₀
  have h_loc_23427 : ∀ v π, ν v * (q (e.lo π) : ℤ) ≤ q (e.up π) := by
    intro v π
    have h1 := (hH.nodes v).2
    have h2 := hH.field_tower_derivation_property_of_uniformity π
    have h3 := hH.scale_power_mul_succ_le
    have tan_101 : (0 : ℝ) ≤ q (e.lo π) := by positivity
    have h5 : (ν v : ℝ) * q (e.lo π) ≤ Hn * q (e.lo π) := mul_le_mul_of_nonneg_right h1 tan_101
    have abv_100 : 0 ≤ Hn * q (e.lo π) * (J - 1) :=
      mul_nonneg (mul_nonneg (by linarith) tan_101) (by linarith)
    have h4 : (ν v : ℝ) * q (e.lo π) ≤ q (e.up π) := by linarith
    exact_mod_cast h4
  have h_loc_5653 : ∀ v, 0 ≤ ν v := fun v => le_trans zero_le_one (hH.nodes v).1
  have h_loc_23693 := fun v => ModularCounting.endpoint_residue_scale_bound_1 hT h_loc_11725 (h_loc_5653 v) (h_loc_23427 v) h_arg_8233 h_le_8067 J₀ y h0 (e := e)
  have hcp : lattice_point_condition ν ((a : ℤ) * wi + 1, (a : ℤ)) :=
    ⟨Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -wi, by ring⟩, fun v wed_100 => exists_ad_nilpotent_eigenvector_of_row_pairings.2.2 v (by
      have h5 : (a : ℤ) * wi + 1 - ν v * a = 0 := wed_100
      linear_combination h5)⟩
  set complex_evaluation_subring : ℕ := ⌈(Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4)⌉₊ with h_arg_2031
  have h_loc_9674 : (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ complex_evaluation_subring := Nat.le_ceil _
  have hne_106 : 0 ≤ sc.G := by linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound]
  have h_loc_2663 : (Fintype.card σ : ℝ) * ((t : ℝ) * sc.G + 2) ≤ complex_evaluation_subring := by
    refine le_trans ?_ h_loc_9674
    have h_ne_zero_1091 : (0 : ℝ) ≤ t := t.2
    have first_period_eq : (0 : ℝ) ≤ Fintype.card σ := by positivity
    apply mul_le_mul_of_nonneg_left _ first_period_eq
    nlinarith
  have h_loc_11649 := indexed_action_comparison hH.inj hcp matrix_comparison_of_local_data exc_101 (R := complex_evaluation_subring) (R' := R') h_loc_23693
    (fun v => fun X hX => (FiniteEnumeration_2.padic_approximation_estimate J₀ _ (e.prime_system_estimate (ν v)) exc_101 h_loc_2663 X hX).imp
      fun u hu => ⟨hu.1, hu.2.trans (le_max_right _ _)⟩)
    (fun v => fun X hX => (outside_exceptional_primes v X hX).imp fun u hu => ⟨hu.1, hu.2.trans (le_max_left o' _)⟩)
  have h_loc_21394 : ∀ i, root_window_weight h η (endpoint_root_certificate e h η lam A f) (e (Sum.inr i)) =
      root_window_weight h η (root_certificate_family A f) (e (Sum.inr i)) := by
    intro i
    show (endpoint_root_certificate e h η lam A f (e (Sum.inr i))).concatenate_intervals h η = (root_certificate_family A f (e (Sum.inr i))).concatenate_intervals h η
    congr 1
    funext j k
    simp only [endpoint_root_certificate, endpoint_order_condition.weighted_root_certificates, Equiv.symm_apply_apply]
  have h_loc_19040 := h_loc_23 e h_loc_7287 hH.truncated_coefficient_le hT h_loc_11725 hH.inj hH.scale_pow_le_current_index_1 (hH.jet_submodule_le.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))) hH.nodes wi exists_ad_nilpotent_eigenvector_of_row_pairings.1 exists_ad_nilpotent_eigenvector_of_row_pairings.2.1 exists_ad_nilpotent_eigenvector_of_row_pairings.2.2 hH.log_height_le_small_pow
    h_le_3979 t mem_base_of_mem_dvr_localizations h_le_6791 complex_evaluation_subring h_loc_9674 h_loc_21394 J₀ J₀' h_loc_19163 (Θ * Real.sqrt η / 2)
    (h_le_7967 hH h_loc_9427 h_loc_10017 h_arg_12137 exists_ad_nilpotent_eigenvector_of_row_pairings) he₂
  have ring_hom_ext_of_surjective_mod := ResidueFamilies.endpoint_modulus_comparison_1 hH.val_111 h_loc_7287 hH.truncated_coefficient_le hT h_loc_1238 h_loc_11725 exists_ad_nilpotent_eigenvector_of_row_pairings.1 exists_ad_nilpotent_eigenvector_of_row_pairings.2.1 h_le_6175 hH.field_tower_derivation_property_of_uniformity hH.scale_power_mul_succ_le h_le_3979 h_arg_8233 h_le_8067 h_le_2286
    hH.inj mem_base_of_mem_dvr_localizations complex_evaluation_subring R' J₀ J₀' h_loc_19163 _ h_loc_11649 h_loc_19040
  have h_lt_1269 : (0 : ℝ) < Real.sqrt (Fintype.card σ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have h_loc_19891 := family_le_mono ring_hom_ext_of_surjective_mod (div_mul_cancel₀ _ h_lt_1269.ne').ge
  have hq4 : ∀ α, (e.skew_adjoint_of_hermitian_contraction a q α : ℝ) * sc.T ^ 4 ≤ Q' α := fun α => by
    have abv_100 := hQ' α
    have h7 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ pol_110 (by norm_num)
    have h_loc_9582 : (0 : ℝ) ≤ e.skew_adjoint_of_hermitian_contraction a q α := by positivity
    nlinarith
  have hfin := prime_power_residue_family_condition.comparison_of_bijective_action hT h_loc_11725 (e.inv_100 hH.inj wi t R' hH.val_111 y) h_le_2286 J₀' h_loc_19891 hq4 h_arg_5017 J'
  have h_loc_14038 : 2 * Fintype.card Pl ≤ Fintype.card σ := by
    have h_loc_102 := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h_loc_102
    omega
  refine family_le_mono hfin (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hx : 0 ≤ Θ * Real.sqrt η := mul_nonneg (le_trans h_loc_3903 hE.scaled_log_sq_le) (Real.sqrt_nonneg _)
  have ho' : 0 ≤ o' := by
    obtain ⟨E, -, -, h_loc_22855, -⟩ := finsupp_dual_coordinate_relation (Box q) ∅
    obtain ⟨u, -, hu⟩ := outside_exceptional_primes ⟨0, matrix_comparison_of_local_data⟩ E h_loc_22855
    exact le_trans dist_nonneg hu
  exact NonnegativeResidueBounds.ultrascale_sqrt_bound hT (Fintype.card_pos) h_loc_14038 h_loc_11725 h_loc_3078 ho' hx

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
