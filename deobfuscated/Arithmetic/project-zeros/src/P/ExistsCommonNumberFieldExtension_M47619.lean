module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.UniformCoordinatePairs_M20479
public import P.EntropySqrtBound_M22974
public import P.FilteredWeightApply_M38689
public import P.ClosedSetPolynomialCondition_M79504
public import P.ApproximationExponentLeInvPow_M36156
public import P.NonnegativeFamilyBoundMono_M11071

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.PrimeMeasureBounds_4

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem exists_common_number_field_extension (hH : galois_field_measure_condition) (c₁ : ℕ) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ h_loc_11109 : Fin (m + 1) → ℕ, (∀ i, Real.log (h_loc_11109 i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∃ (Q₂ : Fin (m + 1) → ℕ) (_ : ∀ i, NeZero (Q₂ i)) (K : ∀ α : NormalizedWeightCoordinates κ m, Inv_100 w (ZMod (Q₂ α.2))),
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, valuation_range * sc.T ^ c ≤ Q i) → (∀ i, Q i ≤ h_loc_11109 i) →
    ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
    ∀ (B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q) (X : characteristic_locus → EquivariantDomainMap 𝓔 N) (D : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q₂),
      siegel_uniformization_1 (fun o => (B o, X o, D o)) →
      dist ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => scale_valuation_representation 1 (B o) (X o)) ⊞₂
          witt_lift_matrix_condition w.A.toNormalizedMeasureAction D)
        ((Inv_100.wei_100 K).Y (fun o => scale_valuation_representation 1 (fun α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) ⊞₂
          witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) ≤ (sc.T ^ c₁)⁻¹ := by

  classical
  obtain ⟨extension_set_of_finset, hL⟩ := RealMeasure.closed_set_polynomial_condition hH (c₁ + 2)
  refine ⟨0, extension_set_of_finset + 4 * c₁ + 40, ?_⟩
  intro C c _ hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS 𝓔 _ valuation_range h_loc_7091 _ h_loc_11109 h_monic_31
  obtain ⟨hR, h_loc_15676, -, -⟩ := hE
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ pol_110).trans hR.2.2.2.1
  have extension_size_le : extension_set_of_finset ≤ c := by omega
  have h_loc_8440 : FiniteMeasureScaleBounds extension_set_of_finset sc g := FiniteMeasureScaleBounds.mono extension_size_le hR
  have h_le_6037 : (g.β * sc.T) ^ extension_set_of_finset ≤ sc.G :=
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ pol_110) extension_size_le).trans h_loc_15676
  have h_loc_8249 : sc.T ^ (1 / 1000 : ℝ) / 2 ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    linarith
  have h_loc_16455 : ∀ i, NeZero (max (h_loc_11109 i) 1) := fun i => ⟨(Nat.lt_of_lt_of_le Nat.one_pos (le_max_right _ _)).ne'⟩
  have h_le_4430 : ∀ i, Real.log ((max (h_loc_11109 i) 1 : ℕ) : ℝ) ≤ sc.T / 2 := by
    intro i
    rcases le_total (h_loc_11109 i) 1 with h | h
    · rw [max_eq_right h, Nat.cast_one, Real.log_one]; linarith
    · rw [max_eq_left h]; exact (h_monic_31 i).trans h_loc_8249
  have hex := fun i => @hL w sc g h_loc_8440 h_le_6037 (max (h_loc_11109 i) 1) (h_loc_16455 i) (h_le_4430 i)
  choose hG he Q₂ hQ₂ h4 h_loc_15614 h_cont_47 using hex
  haveI : ∀ i, NeZero (Q₂ i) := hQ₂
  haveI : ∀ α : NormalizedWeightCoordinates κ m, NeZero (Q₂ α.2) := fun α => hQ₂ α.2
  set sc' : RationalUltrascale := ExtendedRiemannHypothesis_1.LogarithmicWeights_1.NonnegativeMeasureBounds.rescale_ultrascale sc (c₁ + 2) (hG 0) (he 0) with h_ne_zero_706
  have hst : ∀ α : NormalizedWeightCoordinates κ m, nonnegative_function_family_bound sc.n (normalized_ball_weight g i₀ kl linear_approximation_filter α) := fun α =>
    com_125.Cone.PrimeMeasures.nonnegative_family_bound_mono (ExtendedRiemannHypothesis_1.PrimeResidueMeasure.normalized_ball_weight_family_bound g i₀ kl linear_approximation_filter α) (hS.index_le_radius.trans hS.r_le_n)
  have hon : ∀ α : NormalizedWeightCoordinates κ m, g.is_ball_bound (normalized_ball_weight g i₀ kl linear_approximation_filter α) := fun α =>
    ExtendedRiemannHypothesis_1.PrimeResidueMeasure.normalized_ball_weight_basis_bound i₀ kl linear_approximation_filter hS.index_add_offset_le α
  have hle : ∀ α : NormalizedWeightCoordinates κ m, ∀ j μ, normalized_ball_weight g i₀ kl linear_approximation_filter α j μ ≤ 1 := fun α j μ =>
    ExtendedRiemannHypothesis_1.Filter.ResidueSetMeasure.normalized_ball_weight_le_one i₀ kl linear_approximation_filter α j μ
  have h_le_2898 : ∀ α : NormalizedWeightCoordinates κ m, Nonempty (w.InvariantPairApproximation sc' (Q₂ α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α)) := fun α =>
    h_cont_47 α.2 (normalized_ball_weight g i₀ kl linear_approximation_filter α) (hst α) (hon α) (hle α)
  have J₂ : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc' (Q₂ α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α) := fun α => (h_le_2898 α).some
  refine ⟨Q₂, hQ₂, fun α => (J₂ α).toEquivariantApproximation.toInv_100, ?_⟩
  intro Q _ hQ h_mem_608 J B X D hU
  have hJ' : ∀ α : NormalizedWeightCoordinates κ m, ∃ J' : w.InvariantPairApproximation sc' (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α), J'.Y = (J α).Y := fun α =>
    com_125.FlatUltrafilterModel.InvariantPairApproximation.small_range_specialization w (J α) (sc' := sc') rfl rfl rfl rfl (by show sc.T ≤ 4 * sc.T; linarith)
      (by show sc.e ≤ ((4 * sc.T) ^ (c₁ + 2 + 1))⁻¹; linarith [sc.ramification_index_pos, he 0]) le_rfl le_rfl (J α).hat
  choose J' h_loc_18146 using hJ'
  have hme_102 : (0 : ℝ) < sc.T ^ c := by positivity
  set t : ℝ := (sc.T ^ c)⁻¹ with ht
  have h_lt_421 : ∀ i, (0 : ℝ) < Q i := fun i => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q i))
  have h_loc_8926 : ∀ i, valuation_range / Q i ≤ t := by
    intro i
    rw [div_le_iff₀ (h_lt_421 i), ht]
    calc valuation_range = valuation_range * sc.T ^ c * (sc.T ^ c)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hme_102.ne', mul_one]
      _ ≤ Q i * (sc.T ^ c)⁻¹ := mul_le_mul_of_nonneg_right  (hQ i) (inv_nonneg.2 hme_102.le)
      _ = (sc.T ^ c)⁻¹ * Q i := mul_comm _ _
  have hc3 : 3 ≤ c := by omega
  have h_loc_6366 : (4 : ℝ) ≤ sc.T ^ c := le_trans (by linarith) (le_self_pow₀ pol_110 (by omega))
  have analytic_estimate_of_local_bounds : t ≤ 1 / 4 := by rw [ht, one_div]; exact inv_anti₀ (by norm_num) h_loc_6366
  have h_loc_20253 : ∀ α : NormalizedWeightCoordinates κ m, 4 * (Q α.2 : ℝ) ≤ sc'.τ * Q₂ α.2 := by
    intro α
    have h1 : (Q α.2 : ℝ) ≤ ((max (h_loc_11109 α.2) 1 : ℕ) : ℝ) := by
      exact_mod_cast (h_mem_608 α.2).trans (le_max_left _ _)
    calc 4 * (Q α.2 : ℝ) ≤ 4 * ((max (h_loc_11109 α.2) 1 : ℕ) : ℝ) := by linarith
      _ ≤ sc.τ * Q₂ α.2 := h4 α.2
  have hcard : ∀ α : NormalizedWeightCoordinates κ m, (Q₂ α.2 : ℝ) ≤ Real.exp sc'.T := by
    intro α
    have hpos : (0 : ℝ) < Q₂ α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α.2))
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 (by show Real.log (Q₂ α.2) ≤ 4 * sc.T; linarith [h_loc_15614 α.2])
  have hU' : siegel_uniformization_1 (exi_114 D (exi_114 B X)) :=
    siegel_uniformization_1.comp hU (f := fun p : has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N × has_bounded_valuation_representation (κ := κ) Q₂ => (p.2.2, (p.1, p.2.1)))
      (uniform_fibers_of_equiv
        { toFun := fun p => (p.2.2, (p.1, p.2.1)), invFun := fun q => (q.2.1, q.2.2, q.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  have hlo_166 := ExtendedRiemannHypothesis_1.PrimeResidueMeasure.invariant_pair_approximation_refine J' (Q₂ := fun α : NormalizedWeightCoordinates κ m => Q₂ α.2) J₂ h_loc_20253 hcard h_loc_7091 h_loc_8926 analytic_estimate_of_local_bounds B X D hU'
  have coefficient_norm_4 : (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => scale_valuation_representation 1 (B o) (X o)) =
      (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100).Y (fun o => scale_valuation_representation 1 (B o) (X o)) := by
    show Inv_100.evaluate_siegel_family _ _ = Inv_100.evaluate_siegel_family _ _
    unfold Inv_100.evaluate_siegel_family
    congr 1
    funext α
    exact congrFun (h_loc_18146 α).symm _
  have hR1 : (fun o => scale_valuation_representation 1 (fun α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) =
      (fun o α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2)) +
        ((domain_weight_vector 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α.2))) := by
    funext o α
    simp [scale_valuation_representation]
  rw [coefficient_norm_4, hR1]
  refine hlo_166.trans ?_
  have hΘ : (100 : ℝ) ≤ Θ := hS.hundred_le_theta
  have h_loc_3391 : Θ ^ 3 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hc3).trans hS.theta_pow_le_scale
  have hM : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ sc.T := by
    have h_loc_11165 : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) = (κ : ℝ) * (m + 1) := by
      simp [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
    rw [h_loc_11165]
    have hm : (m : ℝ) ≤ Θ := (Nat.cast_le.2 hS.index_le_radius).trans hS.r_le
    have hk : (κ : ℝ) ≤ Θ := hS.kappa_le_theta
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hk (by linarith) (by positivity) (by linarith)
    nlinarith
  have h_loc_6168 : sc.τ ≤ t := by
    have he1 : sc.e ≤ 1 := sc.linear_count_le_log_cube.trans (by rw [div_le_one adj_101]; exact pol_110)
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.ramification_index_pos.le pol_110
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.ramification_index_pos.le adj_101.le) (h1.trans he1) (by norm_num)
    exact sc.tau_eq_1.trans (h2.trans (h1.trans hR.1.1))
  have hf := SmallParameterBounds.approximation_exponent_le_inv_pow hT (b := c₁ + 2) (c := c) (by omega) (inv_nonneg.2 hme_102.le) le_rfl
    sc.tau_pos.le h_loc_6168
  have eq_zero_of_rat_mul_integral : 0 ≤ exists_uniform_approximation_exponent (2 * t + 2 * sc.τ) (4 * sc.T) := Real.sqrt_nonneg _
  exact SmallParameterBounds.valuation_derivation_change_le hT (Nat.cast_nonneg _) hM c₁ eq_zero_of_rat_mul_integral hf

end ExtendedRiemannHypothesis_1.Filter.PrimeMeasureBounds_4
