module

public import P.NegMulErrorBound_M48366
public import P.SiegelScaleBounds_M04396
public import P.SquareCornerBounds_M08298
public import P.SiegelUniformizationFstOfProd_M67785
public import P.CombineResidueCoordinatesBijective_M11926
public import P.ProfileScaleBound_M43979
public import P.BoundedParameterSetAtZero_M54249
public import P.DistZeroEqLocalTestNorm_M42848
public import P.MeasureValLtLe_M34013

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.NumberFieldIntegration_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

theorem neg_mul_error_le_residue_scale_sq {sc : RationalUltrascale} (hT : modular_divisibility_data_condition_1 sc) {ScaleDominates : ℝ} (h_le_2509 : 1 ≤ ScaleDominates) (h_le_6100 : ScaleDominates ≤ sc.T ^ (1 / 1000 : ℝ)) :
    1 / sc.T + 20 * neg_mul_error_bound sc 2 * ScaleDominates ≤ rational_ultrascale_residue_scale sc ^ 2 / 4 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have e2 : neg_mul_error_bound sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold neg_mul_error_bound; norm_num
  have curve_point_vanishing_of_fiber_hypotheses : rational_ultrascale_residue_scale sc ^ 2 = sc.T ^ (-(2 / 27 : ℝ)) := by
    unfold rational_ultrascale_residue_scale neg_mul_error_bound
    rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  set a : ℝ := -(1 / 9 : ℝ) + 1 / 1000 with ha
  have hinv : 1 / sc.T ≤ sc.T ^ a := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num [ha])
  have hmul : neg_mul_error_bound sc 2 * ScaleDominates ≤ sc.T ^ a := by
    rw [e2, ha, Real.rpow_add adj_101]
    exact mul_le_mul_of_nonneg_left h_le_6100 (by positivity)
  have h_mem_1597 : (84 : ℝ) ≤ sc.T ^ (1 / 30 : ℝ) := by
    have h5 : (84 : ℝ) ^ (30 : ℕ) ≤ sc.T :=
      le_trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
        (by norm_num : (60 : ℕ) ≤ 5000))) hT.1
    have h := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0 : ℝ) ≤ 1 / 30)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((30 : ℕ) : ℝ) * (1 / 30) = 1 by norm_num, Real.rpow_one] at h
  have hb : sc.T ^ (1 / 30 : ℝ) ≤ sc.T ^ (-(2 / 27 : ℝ) - a) :=
    Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num [ha])
  have hsplit : sc.T ^ (-(2 / 27 : ℝ)) = sc.T ^ a * sc.T ^ (-(2 / 27 : ℝ) - a) := by
    rw [← Real.rpow_add adj_101]; ring_nf
  have h_le_4924 : 0 ≤ sc.T ^ a := by positivity
  rw [curve_point_vanishing_of_fiber_hypotheses, hsplit]
  have hk := mul_le_mul_of_nonneg_left (h_mem_1597.trans hb) h_le_4924
  calc 1 / sc.T + 20 * neg_mul_error_bound sc 2 * ScaleDominates = 1 / sc.T + 20 * (neg_mul_error_bound sc 2 * ScaleDominates) := by ring
    _ ≤ sc.T ^ a + 20 * sc.T ^ a := add_le_add hinv (mul_le_mul_of_nonneg_left                  hmul (by norm_num))
    _ = sc.T ^ a * 84 / 4 := by ring
    _ ≤ sc.T ^ a * sc.T ^ (-(2 / 27 : ℝ) - a) / 4 := div_le_div_of_nonneg_right                 hk (by norm_num)

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.NumberFieldIntegration_1

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem residue_family_scale_comparison (hT : modular_divisibility_data_condition_1 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {ScaleDominates : ℝ} (h_le_2509 : 1 ≤ ScaleDominates)
    (h_le_6100 : ScaleDominates ≤ sc.T ^ (1 / 1000 : ℝ)) {q D q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (D α)]
    [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)] {p p' : σ → ℕ → ℝ → ℝ≥0} {lo U δ δ' S Λ e₀ : ℝ}
    (hgp : ∀ α, profile_comparison sc.n (p α) (p α) ≤ ScaleDominates ^ 2) (h_loc_14986 : ∀ α, profile_comparison sc.n (p' α) (p' α) ≤ ScaleDominates ^ 2)
    (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) (h_mem_2319 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U)
    (h_arg_2971 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ D α) (h_ne_zero_248 : ∀ α, (D α : ℝ) * sc.T ^ 4 ≤ q α)
    (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T)
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) (p α)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) (p' α)))
    (v : Inv_100 w (∀ α, ZMod (q α))) (wed_100 : siegel_scale_bounds sc p v lo U δ)
    (h_loc_21870 : ∀ X : characteristic_locus → ∀ α, ZMod (q α), siegel_uniformization_1 X → isi_100 (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ))
    {h_arg_11802 : ∀ α, ResidueCellEstimate w sc (D α) (p' α)} (h_arg_6570 : ∀ α, ResidueMomentBounds (h_arg_11802 α))
    (hle : Le combine_residue_families_1 v (Inv_100.wei_100 fun α => (h_arg_11802 α).toInv_100) (δ' * √(Fintype.card σ))) (orbit_height : dist_le_of_observable_family_close v S Λ e₀)
    {h_loc_22486 : ∀ α, ResidueCellEstimate w sc (q' α) (p α)} (h_loc_16132 : ∀ α, ResidueMomentBounds (h_loc_22486 α)) :
    siegel_scale_bounds sc p (exists_algebraically_closed_lift 1 q' v) lo (U - 10 * Real.log sc.T) (δ + rational_ultrascale_residue_scale sc) ∧
      ∀ X : characteristic_locus → ∀ α, ZMod (q' α), siegel_uniformization_1 X →
        dist ((exists_algebraically_closed_lift 1 q' v).Y X) ((Inv_100.wei_100 fun α => (h_loc_22486 α).toInv_100).Y X) ^ 2 ≤
          (√(∑ α, profile_comparison sc.n (p' α) (p' α)) +
              ((δ' + rational_ultrascale_residue_scale sc) * √(Fintype.card σ) + e₀ +
                Λ * int_to_lex_product (Fintype.card σ * (sc.T ^ 4)⁻¹) S)) ^ 2 -
            ∑ α, profile_comparison sc.n (p α) (p α) + 20 * (δ + rational_ultrascale_residue_scale sc) * Fintype.card σ * ScaleDominates := by
  classical
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have integral_base_eq : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ pol_110
  have h_loc_10235 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α := fun α => by
    have h1 := h_arg_2971 α
    have h2 := h_ne_zero_248 α
    have h3 : (D α : ℝ) ≤ D α * sc.T ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg _) integral_base_eq
    linarith
  have h_loc_6085 : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) (p α)) := fun Q _ h1 h2 α => (hex Q h1 h2 α).1
  have hA1 : siegel_scale_bounds sc p (exists_algebraically_closed_lift 1 q' v) lo (U - 10 * Real.log sc.T) (δ + neg_mul_error_bound sc 2) :=
    separated_moduli_estimate hT hσ hU h_loc_10235 h_mem_2319 v h_loc_6085 wed_100
  have h_le_2671 : neg_mul_error_bound sc 2 ≤ rational_ultrascale_residue_scale sc := by
    unfold rational_ultrascale_residue_scale neg_mul_error_bound
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hA2 : siegel_scale_bounds sc p (exists_algebraically_closed_lift 1 q' v) lo (U - 10 * Real.log sc.T) (δ + rational_ultrascale_residue_scale sc) := by
    intro Q' _ h1 h2 J
    exact family_le_mono (hA1 Q' h1 h2 J) (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  refine ⟨hA2, fun X hX => ?_⟩
  have hn := NumberFieldIntegration_1.indexed_divisibility_estimate hT hσ h_le_2509 h_le_6100 h_loc_14986 h_arg_2971 h_ne_zero_248 v h_loc_21870 h_arg_6570 hle orbit_height hX
  have h_loc_18716 : ∀ X : characteristic_locus → ∀ α, ZMod (q' α), siegel_uniformization_1 X → isi_100 ((exists_algebraically_closed_lift 1 q' v).Y X) ≤ sc.T ^ (1 / 2 : ℝ) :=
    fun X hX => NumberFieldIntegration_1.siegel_family_change_modulus v h_loc_21870 hX
  have h_loc_19535 : ∀ α, (q' α : ℝ) * sc.T ^ 10 ≤ Q α := fun α => by
    have h1 := h_loc_10235 α
    have h2 := hQ α
    have h3 : (q' α : ℝ) ≤ q' α * sc.T ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg _) integral_base_eq
    have h4 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    nlinarith
  have h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    have := (hQl α).2
    linarith
  have h_le_2815 : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T :=
    fun α => ⟨(hQl α).1, by linarith [(hQl α).2]⟩
  have LieBracketRetractConditions : ∀ α, w.InvariantPairApproximation sc (Q α) (p α) := fun α => Classical.choice (hex Q hQ h_le_2815 α).1
  have hip := profile_scale_bound hT hσ h_le_2509 h_le_6100 hgp hgp (exists_algebraically_closed_lift 1 q' v) hA1 h_loc_18716 h_loc_19535 hQl h_loc_21966 LieBracketRetractConditions LieBracketRetractConditions h_loc_16132 hX
  have hXs := (joint_iff_marginals_and_independence (E := fun α o => X o α)).1 hX
  have mZ : ∀ α, (h_loc_22486 α).Y (fun o => X o α) ∈ parameter_fiber_set w.A (fun o => X o α) :=
    fun α => ⟨(h_loc_22486 α).toInv_100.fix _ (hXs.1 α), (h_loc_22486 α).toInv_100.mean _ (hXs.1 α)⟩
  have hZ2 : isi_100 ((Inv_100.wei_100 fun α => (h_loc_22486 α).toInv_100).Y X) ^ 2 = ∑ α, isi_100 ((h_loc_22486 α).Y fun o => X o α) ^ 2 := by
    rw [← pairing_self_eq_norm_sq]
    simp only [← pairing_self_eq_norm_sq]
    exact FiniteMeasureSum_3.joint_fiber_pairing hXs.2 mZ mZ
  have h_loc_10422 : ∀ α, isi_100 ((h_loc_22486 α).Y fun o => X o α) ^ 2 ≤ profile_comparison sc.n (p α) (p α) + 1 / sc.T := fun α => by
    have h := (h_loc_16132 α).norm_sq_eq_step_sum _ (hXs.1 α)
    rw [abs_le] at h
    linarith [h.2]
  have int_109 : isi_100 ((Inv_100.wei_100 fun α => (h_loc_22486 α).toInv_100).Y X) ^ 2 ≤
      ∑ α, profile_comparison sc.n (p α) (p α) + Fintype.card σ * (1 / sc.T) := by
    rw [hZ2]
    refine (Finset.sum_le_sum fun α _ => h_loc_10422 α).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_loc_12195 := NumberFieldIntegration_1.neg_mul_error_le_residue_scale_sq hT h_le_2509 h_le_6100
  have lie_103 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hsq : √(Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt lie_103
  have h5 : Fintype.card σ * (1 / sc.T) + 20 * neg_mul_error_bound sc 2 * ScaleDominates * Fintype.card σ ≤
      rational_ultrascale_residue_scale sc ^ 2 / 4 * Fintype.card σ := by
    have := mul_le_mul_of_nonneg_right h_loc_12195 lie_103
    linarith
  have hd := MetricCone.dist_sq_eq_symm_integral ((exists_algebraically_closed_lift 1 q' v).Y X) ((Inv_100.wei_100 fun α => (h_loc_22486 α).toInv_100).Y X)
  have ha0 := matrix_norm_nonneg ((exists_algebraically_closed_lift 1 q' v).Y X)
  set a := isi_100 ((exists_algebraically_closed_lift 1 q' v).Y X) with ha
  set A' := √(∑ α, profile_comparison sc.n (p' α) (p' α)) with hA'
  set d₀ := (δ' + rational_ultrascale_residue_scale sc / 2) * √(Fintype.card σ : ℝ) + e₀ +
    Λ * int_to_lex_product (Fintype.card σ * (sc.T ^ 4)⁻¹) S with hd₀
  set s := rational_ultrascale_residue_scale sc / 2 * √(Fintype.card σ : ℝ) with hs
  have hc0 : 0 ≤ rational_ultrascale_residue_scale sc := by unfold rational_ultrascale_residue_scale neg_mul_error_bound; positivity
  have hs0 : 0 ≤ s := by positivity
  have h2 : a ^ 2 ≤ (A' + d₀) ^ 2 := pow_le_pow_left₀ ha0 hn 2
  have valuation_test_element : 0 ≤ A' + d₀ := ha0.trans hn
  have abv_100 : (A' + d₀) ^ 2 + s ^ 2 ≤ (A' + (d₀ + s)) ^ 2 := by nlinarith [mul_nonneg valuation_test_element hs0]
  have h7 : s ^ 2 = rational_ultrascale_residue_scale sc ^ 2 / 4 * Fintype.card σ := by rw [hs, mul_pow, hsq]; ring
  have h_loc_9582 : (δ' + rational_ultrascale_residue_scale sc) * √(Fintype.card σ : ℝ) + e₀ + Λ * int_to_lex_product (Fintype.card σ * (sc.T ^ 4)⁻¹) S =
      d₀ + s := by rw [hd₀, hs]; ring
  rw [h_loc_9582]
  rw [hd]
  linarith [h2, int_109, hip, h5, abv_100, h7]

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
