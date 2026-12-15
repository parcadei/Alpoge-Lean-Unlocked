module

public import P.SiegelScaleBounds_M04396
public import P.Core_M63696
public import P.SquareCornerBounds_M08298
public import P.ProfileComparisonTransfer_M01917
public import P.BoundedParameterSetAtZero_M54249

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

theorem profile_scale_bound (hT : modular_divisibility_data_condition_1 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {g : σ → ℕ → ℝ → ℝ≥0} {ScaleDominates : ℝ} (h_le_2509 : 1 ≤ ScaleDominates) (h_le_6100 : ScaleDominates ≤ sc.T ^ (1 / 1000 : ℝ))
    (hgp : ∀ α, profile_comparison sc.n (p α) (p α) ≤ ScaleDominates ^ 2) (hgg : ∀ α, profile_comparison sc.n (g α) (g α) ≤ ScaleDominates ^ 2)
    (y : Inv_100 w (∀ α, ZMod (q α))) (h : siegel_scale_bounds sc p y lo U δ)
    (hy : ∀ X : characteristic_locus → ∀ α, ZMod (q α), siegel_uniformization_1 X → isi_100 (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ))
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) (h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_arg_14017 : ∀ α, w.InvariantPairApproximation sc (Q α) (p α)) (h_arg_2742 : ∀ α, w.InvariantPairApproximation sc (Q α) (g α))
    {ζ : ∀ α, ResidueCellEstimate w sc (q α) (g α)} (hζ : ∀ α, ResidueMomentBounds (ζ α)) {X : characteristic_locus → ∀ α, ZMod (q α)} (hX : siegel_uniformization_1 X) :
    ∑ α, profile_comparison sc.n (p α) (g α) - 10 * (δ + rational_ultrascale_residue_scale sc) * Fintype.card σ * ScaleDominates ≤
      matrix_family_bilinear_form (y.Y X) ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X) := by
  classical
  have hle := h Q hQ hQl h_arg_14017
  have key := modular_family_comparison hT hσ h_le_2509 h_le_6100 hgp hgg h_arg_14017 y hy hle hQ h_loc_21966 h_arg_2742 hζ hX
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have he : neg_mul_error_bound sc 1 ≤ rational_ultrascale_residue_scale sc := by
    unfold rational_ultrascale_residue_scale neg_mul_error_bound
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hc0 : 0 ≤ rational_ultrascale_residue_scale sc := by
    unfold rational_ultrascale_residue_scale neg_mul_error_bound
    exact Real.rpow_nonneg (by linarith) _
  have lie_bracket_eq_zero_of_ne : neg_mul_error_bound sc 1 ≤ 10 * rational_ultrascale_residue_scale sc * ScaleDominates := by nlinarith
  have hcard : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h2 : neg_mul_error_bound sc 1 * Fintype.card σ ≤ 10 * rational_ultrascale_residue_scale sc * ScaleDominates * Fintype.card σ :=
    mul_le_mul_of_nonneg_right lie_bracket_eq_zero_of_ne hcard
  nlinarith

theorem profile_integral_bound (hT : modular_divisibility_data_condition_1 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {ScaleDominates : ℝ} (h_le_2509 : 1 ≤ ScaleDominates) (h_le_6100 : ScaleDominates ≤ sc.T ^ (1 / 1000 : ℝ))
    (hgp : ∀ α, profile_comparison sc.n (p α) (p α) ≤ ScaleDominates ^ 2)
    (y : Inv_100 w (∀ α, ZMod (q α))) (h : siegel_scale_bounds sc p y lo U δ)
    (hy : ∀ X : characteristic_locus → ∀ α, ZMod (q α), siegel_uniformization_1 X → isi_100 (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) {e₀ : ℝ} (he₀ : 0 ≤ e₀) (h_le_3553 : e₀ ≤ sc.T ^ (1 / 4 : ℝ))
    (hn : ∀ X : characteristic_locus → ∀ α, ZMod (q α), siegel_uniformization_1 X →
      isi_100 (y.Y X) ≤ √(∑ α, profile_comparison sc.n (p α) (p α)) + e₀)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) (h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_arg_14017 : ∀ α, w.InvariantPairApproximation sc (Q α) (p α)) {ζ : ∀ α, ResidueCellEstimate w sc (q α) (p α)} (hζ : ∀ α, ResidueMomentBounds (ζ α)) :
    SquareCornerBounds y (Inv_100.wei_100 fun α => (ζ α).toInv_100)
      √(2 * e₀ * √(∑ α, profile_comparison sc.n (p α) (p α)) + e₀ ^ 2 + Fintype.card σ / sc.T +
        20 * (δ + rational_ultrascale_residue_scale sc) * Fintype.card σ * ScaleDominates) := by
  classical
  intro X hX
  have hip := profile_scale_bound hT hσ h_le_2509 h_le_6100 hgp hgp y h hy hQ hQl h_loc_21966 h_arg_14017 h_arg_14017 hζ hX
  have h_loc_8274 := (joint_iff_marginals_and_independence (E := fun α ω => X ω α)).1 hX
  have mZ : ∀ α, (ζ α).Y (fun o => X o α) ∈ parameter_fiber_set w.A (fun o => X o α) :=
    fun α => ⟨(ζ α).fix _ (h_loc_8274.1 α), (ζ α).mean _ (h_loc_8274.1 α)⟩
  have P : isi_100 ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X) ^ 2 =
      ∑ α, isi_100 ((ζ α).Y fun o => X o α) ^ 2 := by
    rw [← pairing_self_eq_norm_sq]
    simp only [← pairing_self_eq_norm_sq]
    exact FiniteMeasureSum_3.joint_fiber_pairing h_loc_8274.2 mZ mZ
  have theta_addition_condition_of_plane_curve : ∀ α, isi_100 ((ζ α).Y fun o => X o α) ^ 2 ≤ profile_comparison sc.n (p α) (p α) + 1 / sc.T :=
    fun α => by linarith [(abs_le.1 ((hζ α).norm_sq_eq_step_sum _ (h_loc_8274.1 α))).2]
  have hsum : isi_100 ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X) ^ 2 ≤
      ∑ α, profile_comparison sc.n (p α) (p α) + Fintype.card σ / sc.T := by
    rw [P]
    refine (Finset.sum_le_sum fun α _ => theta_addition_condition_of_plane_curve α).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hne_106 : 0 ≤ ∑ α, profile_comparison sc.n (p α) (p α) := by
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => ?_
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  set G := ∑ α, profile_comparison sc.n (p α) (p α) with hG
  have hs : √G ^ 2 = G := Real.sq_sqrt hne_106
  have hs0 : 0 ≤ √G := Real.sqrt_nonneg G
  have hny := hn X hX
  have hy0 := matrix_norm_nonneg (y.Y X)
  have h_le_8775 : isi_100 (y.Y X) ^ 2 ≤ G + 2 * e₀ * √G + e₀ ^ 2 := by nlinarith
  have hd := dist_sq_eq_symm_integral (y.Y X) ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X)
  have has_deriv_at_linear_mul_difference : dist (y.Y X) ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X) ^ 2 ≤
      2 * e₀ * √G + e₀ ^ 2 + Fintype.card σ / sc.T +
        20 * (δ + rational_ultrascale_residue_scale sc) * Fintype.card σ * ScaleDominates := by
    rw [hd]
    linarith
  exact (le_abs_self _).trans (Real.abs_le_sqrt has_deriv_at_linear_mul_difference)

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
