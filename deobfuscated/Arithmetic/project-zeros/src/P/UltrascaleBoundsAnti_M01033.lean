module
public import P.EqZeroOfGridVanishing_M91130
public import P.ExistsIntegralAdjointSeparator_M34069
public import P.AnalyticMatrixBoundsMono_M00916
public import P.SeparatedScaleBounds_M23067
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

theorem ultrascale_bounds_anti {ce c c' : ℕ} {B x : ℝ} {sc : RationalUltrascale} {h : ℝ} (hS : FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h)
    (hx : 0 ≤ x) (pol_110 : 1 ≤ sc.T) (hc : c' ≤ c) : FiniteEntropy_1.UltrascalePowerBounds ce c' B x sc h := by
  have hme_102 : 1 ≤ sc.T ^ c := one_le_pow₀ pol_110
  have h_le_3732 : 1 ≤ h := hme_102.trans hS.scale_pow_le_2
  have h_loc_16353 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  have continuous_matrix_eq : 1 ≤ sc.G := (one_le_pow₀ h_loc_16353).trans hS.bound_eq_trans
  have adj_101 : 0 < sc.T := lt_of_lt_of_le one_pos pol_110
  refine { hS with hundred_le_thirtieth_power := ?_, scale_pow_le_2 := ?_, lower_scale_ge := ?_, bound_trans_eq := ?_, thin := ?_, bound_eq_trans := ?_, growth_pow_le_lambda := ?_ }
  · rcases le_total x 1 with hx1 | hx1
    · exact (pow_le_one₀ hx hx1).trans pol_110
    · exact (pow_le_pow_right₀ hx1 hc).trans hS.hundred_le_thirtieth_power
  · exact (pow_le_pow_right₀ pol_110 hc).trans hS.scale_pow_le_2
  · exact (pow_le_pow_right₀ h_loc_16353 hc).trans hS.lower_scale_ge
  · exact (pow_le_pow_right₀ h_loc_16353 hc).trans hS.bound_trans_eq
  · have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (pow_pos adj_101 c') (pow_le_pow_right₀ pol_110 hc)
    intro P hP
    obtain ⟨h1, h2⟩ := hS.thin P hP
    exact ⟨h1, h2.trans (by gcongr)⟩
  · exact (pow_le_pow_right₀ h_loc_16353 hc).trans hS.bound_eq_trans
  · exact (pow_le_pow_right₀ continuous_matrix_eq hc).trans hS.growth_pow_le_lambda

theorem ModularScaleParameters.mono {ce C c C' c' : ℕ} {B x : ℝ} {sc : RationalUltrascale} {h η ε Θ : ℝ} {m κ kl linear_approximation_filter N R : ℕ}
    (hS : ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R) (hx : 0 ≤ x) (hC : C' ≤ C) (hc : c' ≤ c) :
    ModularScaleParameters ce C' c' B x sc h η ε Θ m κ kl linear_approximation_filter N R := by
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_theta]
  have pol_110 : 1 ≤ sc.T := (one_le_pow₀ h_le_5806).trans hS.finite_family_condition_35
  have adj_101 : 0 < sc.T := lt_of_lt_of_le one_pos pol_110
  obtain ⟨tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient, h_le_6298, exponent_table, valuation_seven_and_six_sevenths, valuation_eight_eq_mul⟩ := hS.wide
  have h_le_1699 : 1 ≤ (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates kl linear_approximation_filter).β := (one_le_pow₀ pol_110).trans analytic_tensor_entry
  have h_mem_2083 : 1 ≤ (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates kl linear_approximation_filter).β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have hκ : 1 ≤ κ := by
    rw [hS.kappa_eq_ceil_inv_sq]
    exact Nat.ceil_pos.mpr (pow_pos (inv_pos.mpr hS.ε_pos) 2)
  have h_le_3811 : (1 : ℝ) ≤ (κ : ℝ) * m :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hκ) (Nat.one_le_cast.mpr hS.m_pos)
  have h_loc_12429 : (C' : ℝ) ≤ C := Nat.cast_le.mpr hC
  refine
    { hS with
      exists_normal_closure_valuations := ultrascale_bounds_anti hS.exists_normal_closure_valuations hx pol_110 hc
      wide := ?_
      finite_family_bound_17 := ?_
      finite_family_condition_35 := ?_
      finite_weight_condition_5 := ?_
      eight_le_level := ?_
      five_mul_le_radius := ?_ }
  · refine ⟨tez_100, twm_100, (pow_le_pow_right₀ pol_110 hc).trans analytic_tensor_entry, (pow_le_pow_right₀ h_mem_2083 hc).trans invariant_period_coefficient,
      (pow_le_pow_right₀ h_mem_2083 hc).trans h_le_6298, exponent_table, ?_, valuation_eight_eq_mul⟩
    have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (pow_pos adj_101 c') (pow_le_pow_right₀ pol_110 hc)
    intro P hP
    obtain ⟨h1, h2⟩ := valuation_seven_and_six_sevenths P hP
    exact ⟨h1, h2.trans (by gcongr)⟩
  · exact (pow_le_pow_right₀ h_mem_2083 hc).trans hS.finite_family_bound_17
  · exact (pow_le_pow_right₀ h_le_5806 hc).trans hS.finite_family_condition_35
  · exact h_loc_12429.trans hS.finite_weight_condition_5
  · refine le_trans ?_ hS.eight_le_level
    have hε := hS.ε_pos
    have h1 : ((C' : ℝ) / ε) ^ (2 * m) ≤ ((C : ℝ) / ε) ^ (2 * m) := by gcongr
    have h2 : ((κ : ℝ) * m) ^ C' ≤ ((κ : ℝ) * m) ^ C := pow_le_pow_right₀ h_le_3811 hC
    have h3 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 hc
    gcongr
  · refine le_trans ?_ hS.five_mul_le_radius
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_5806 hC) (NNReal.coe_nonneg _)

variable {w : com_125.FlatUltrafilterModel}

theorem RootScaleBounds.mono {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {q q₁ : ℕ}
    [NeZero q] [NeZero q₁] {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e D' R' o' ν' lo' U' δ' h_arg_8699 Λ' e' : ℝ}
    (I : RootScaleBounds w sc h η β r Φ q q₁ h_loc_23096 k₀ D R o ν lo U δ δ₁ S Λ e) (hD : D ≤ D') (hR : R ≤ R')
    (ho : o ≤ o') (hν : ν ≤ ν') (hlo : lo ≤ lo') (hU : U' ≤ U) (hδ : δ ≤ δ') (hδ₁ : δ₁ ≤ h_arg_8699)
    (hΛ : Λ ≤ Λ') (he : e ≤ e') :
    ∃ I' : RootScaleBounds w sc h η β r Φ q q₁ h_loc_23096 k₀ D' R' o' ν' lo' U' δ' h_arg_8699 S Λ' e', I'.y = I.y := by
  refine
    ⟨{ le_mul_successive_sub := I.le_mul_successive_sub
       bound_eq := I.bound_eq
       index_compatibility := I.index_compatibility
       index_eq_1 := I.index_eq_1
       y := I.y
       rat := FiniteIndexData.cartier_image_condition_mono I.rat hR hD ho
       exists_uniform_weight_power_bound := I.exists_uniform_weight_power_bound.trans hν
       abv := ?_
       upper := fun ζ₁ hζ => FiniteIndexData.family_le_mono (I.upper ζ₁ hζ)
         (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
       mod := FiniteIndexData.analytic_matrix_bounds_mono I.mod hΛ he
       family_eq := I.family_eq }, rfl⟩
  intro Q _ hQ exh_100 J
  exact FiniteIndexData.family_le_mono (I.abv Q hQ (fun α => ⟨hlo.trans (exh_100 α).1, (exh_100 α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

end ExtendedRiemannHypothesis_1.Base
