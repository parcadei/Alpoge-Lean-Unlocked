module
public import P.FiniteMeasureScaleBounds_M03453
public import P.TransformEqIffRestrictionEq_M82399
public import P.SiegelUniformizationFstOfProd_M67785
public import P.UniformizationOfBijectiveAction_M14048
public import P.ConstantSquareCornerBounds_M88703
public import P.SeparatedScaleBounds_M23067
public import P.PlaceParameterEstimate_M22294
public import P.LatticePointZeroOne_M61340
public import P.UpInjective_M45275
public import P.WeightedFiberEstimateAdd_M61051
public import P.PadicApproximationEstimate_M31082
public import P.SiegelUniformizationCoordinate_M48199
public import P.NormKroneckerEqMul_M72247
public import P.SiegelUniformizationCompEquiv_M37323
public import P.InversePowerScaleBounds_M83755

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueSetDensity

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1 ExtendedRiemannHypothesis_1.configuration_space

def family_comparison_condition : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q Q₂ : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q] [NeZero Q₂] {R₀ : ℕ},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q ≤ RationalGradedStabilizer → h * sc.T ^ 2 * Q₂ ≤ Q → h_arg_10194 ≤ Real.log RationalGradedStabilizer →
    Real.log RationalGradedStabilizer ≤ US → 2 * Real.log RationalGradedStabilizer ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → h_arg_10194 ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η),
      Le combine_residue_families_1 (change_siegel_modulus h Q R₀ (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100))
        (Inv_100.differential_height_data_of_coordinates_2 1 : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂)) (C * prime_power_residue_family_condition.neg_mul_error_bound sc 5 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))) ∧
      Le (fun a d => combine_residue_families_1 a (-d)) (change_siegel_modulus h Q R₀ (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100))
        (Inv_100.differential_height_data_of_coordinates_2 1 : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂)) (C * prime_power_residue_family_condition.neg_mul_error_bound sc 5 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)))

section Aux

variable {w : com_125.FlatUltrafilterModel}

private theorem comparison_le_congr_mono {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : Inv_100 w Γ}
    {y y' : Inv_100 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hact : act = act') (hy : ∀ X, y.Y X = y'.Y X)
    (hδ : δ ≤ δ') : Le act' ξ y' δ' := by
  subst hact
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun A X h_le_5470 => ?_⟩
  rw [← hy X]
  exact (h2 A X h_le_5470).trans hδ

private theorem scaled_filtration_invariant_family {σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ] {Q q : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]
    {act : ScaledFiltrationCompatibility.Box Q → ScaledFiltrationCompatibility.Box q → ScaledFiltrationCompatibility.Box Q} {ξ : Inv_100 w (ScaledFiltrationCompatibility.Box Q)} {y : Inv_100 w (ScaledFiltrationCompatibility.Box q)} :
    Le act ξ y 0 := by
  refine ⟨fun d => ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩,
    fun A X _ => ?_⟩
  have hA : (fun o => act (A o) (X o)) = A := funext fun o => Subsingleton.elim _ _
  rw [hA, dist_self]

private theorem witt_complexity_mono {Γ : Type} [Fintype Γ] {y y' : Inv_100 w Γ} {R R' o o' : ℝ} (h : wit_102 y R o)
    (hy : ∀ X, y.Y X = y'.Y X) (hR : R ≤ R') (ho : o ≤ o') : wit_102 y' R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, by rw [← hy X]; exact hd.trans ho⟩

private theorem cartier_image_zero {Γ : Type} [Fintype Γ] : cartier_image_condition (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Γ) 0 0 0 :=
  fun _ _ => ⟨0, IsRat.exists_bounded_local_ideal_expansion w.exists_bihomogeneous_coordinates, by simp [FiniteIndexData.exists_bounded_local_ideal_expansion]⟩


private theorem box_family_scale_estimate {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ}
    {r : ℕ} {q Q Q₂ : ℕ} [NeZero q] [NeZero Q] [NeZero Q₂] (v : marked_geometric_fiber) (h_lt_505 : 0 < scale_threshold β r)
    (Y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => q))
    (g : ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => Q₂) → ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => Q₂))
    (hg : Function.Injective g) (hρ : (coordinates_of_weight_operator β r : ℝ) + 2 * r ≤ sc.T) (hQ : (Q₂ : ℝ) * sc.T ^ 4 ≤ Q)
    (hq : Real.log (∏ _α : AdmissibleScale Φ β r, (q : ℝ)) + Real.log (∏ _α : AdmissibleScale Φ β r, (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun a d => combine_residue_families_1 a (g d)) (change_box_modulus (β := β) v Q Y)
      (Inv_100.differential_height_data_of_coordinates_2 1 : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂)) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  have integral_base_eq : (0 : ℝ) ≤ sc.T ^ 4 := by have := sc.hundred_le_thirtieth_power; positivity
  have hE := complex_period_condition.invariant_family_shift_bound (w := w) (q := fun _ : AdmissibleScale Φ β r => q) (q' := fun _ => Q) aev_102 v
    (2 * r : ℝ≥0) (by push_cast; exact hρ) (Inv_100.smul (scale_threshold β r : ℝ≥0) Y) (fun γ => complex_period_condition.lift (g γ))
    (fun γ α => by
      have wed_100 : ((g γ α).val : ℝ) ≤ Q₂ := by exact_mod_cast (ZMod.val_lt (g γ α)).le
      have habs : (|(complex_period_condition.lift (g γ) α : ℤ)| : ℝ) = ((g γ α).val : ℝ) := by
        unfold complex_period_condition.lift
        rw [Int.cast_natCast]
        exact abs_of_nonneg (Nat.cast_nonneg _)
      rw [habs]
      exact le_trans (mul_le_mul_of_nonneg_right wed_100 integral_base_eq) hQ) hq hΓ hnm
  have hS := le_smul hE ((scale_threshold β r : ℝ≥0)⁻¹)
  have he : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := Real.rpow_nonneg (by linarith [sc.hundred_le_thirtieth_power]) _
  refine comparison_le_congr_mono hS ?_ ?_ ?_
  · funext a d
    funext α
    simp [complex_period_condition.residue_translate, complex_period_condition.lift, combine_residue_families_1]
  · intro X
    have hinj : Function.Injective fun γ => complex_period_condition.lift (g γ) := by
      intro a b hab
      apply hg
      funext α
      have h1 := congrFun hab α
      simp only [complex_period_condition.lift, Nat.cast_inj] at h1
      exact ZMod.val_injective _ h1
    have hF : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => complex_period_condition.lift (g (X o))) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction X :=
      valuation_matrix_eq_of_same_fibers (fun ω ω' h => by show complex_period_condition.lift (g (X ω)) = complex_period_condition.lift (g (X ω')); rw [h]) (fun ω ω' h => hinj h)
    show ((scale_threshold β r : ℝ≥0)⁻¹) • ((((coordinates_of_weight_operator β r : ℕ) : ℝ≥0) + 2 * (r : ℝ≥0)) •
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => complex_period_condition.lift (g (X o))) = (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X
    rw [smul_smul, hF]
    congr 1
    have eva_108 : (scale_threshold β r : ℝ≥0) ≠ 0 := by exact_mod_cast h_lt_505.ne'
    rw [show ((coordinates_of_weight_operator β r : ℕ) : ℝ≥0) + 2 * (r : ℝ≥0) = (scale_threshold β r : ℝ≥0) by simp [scale_threshold]]
    exact inv_mul_cancel₀ eva_108
  · have h_le_5827 : ((scale_threshold β r : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by
      have : (1 : ℝ) ≤ scale_threshold β r := by exact_mod_cast h_lt_505
      push_cast
      exact inv_le_one_of_one_le₀ this
    calc (((scale_threshold β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ 1 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 :=
          mul_le_mul_of_nonneg_right h_le_5827 he
      _ = prime_power_residue_family_condition.neg_mul_error_bound sc 5 := one_mul _

end Aux


set_option maxHeartbeats 800000 in
theorem family_comparison_condition_holds : family_comparison_condition := by
  refine ⟨4000, 300, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q Q₂ _ _ _ R₀ hN hR h_le_4957 hQ h_loc_492 h_loc_19705 h_arg_7884 bounded_integral_weighted_coeff h_arg_11600 h_arg_811
    hR₁ hR₂ J
  by_cases first_period_eq : Fintype.card (AdmissibleScale Φ β r) = 0
  · have : IsEmpty (AdmissibleScale Φ β r) := Fintype.card_eq_zero_iff.mp first_period_eq
    rw [first_period_eq, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    refine ⟨?_, ?_⟩
    · exact scaled_filtration_invariant_family (σ := AdmissibleScale Φ β r) (Q := fun _ => Q) (q := fun _ => Q₂)
    · exact scaled_filtration_invariant_family (σ := AdmissibleScale Φ β r) (Q := fun _ => Q) (q := fun _ => Q₂)
        (act := fun a d => combine_residue_families_1 a (-d))
  have hM1 : (1 : ℝ) ≤ Fintype.card (AdmissibleScale Φ β r) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr first_period_eq
  have hE := hR.env
  have h_lt_505 : 0 < scale_threshold β r := by
    have := hN.one_le_rank
    unfold scale_threshold
    omega
  set t : ℝ≥0 := Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) with h_arg_6956
  obtain ⟨h_le_889, h_le_4642, h_loc_2794, lift_compatibility_1⟩ := inverse_power_scale_bounds hE.exists_small_power_specialization.1 hE.cubic_splitting_bound hE.bound_eq_trans
  obtain ⟨hu0, h_loc_2716, h_loc_1774, h_ne_zero_489⟩ := small_power_scale_bounds hE.exists_small_power_specialization.1
  set u : ℝ := sc.T ^ (1 / 1000 : ℝ) with hu
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_889
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have hle_120 := sc.cubic_splitting_bound
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := pol_110.trans hle_120
  have hne_106 : (0 : ℝ) < sc.G := lt_of_lt_of_le one_pos continuous_matrix_eq
  have h_le_4717 : sc.T ≤ sc.G ^ 2 := hle_120.trans (le_self_pow₀ continuous_matrix_eq (by norm_num))
  set M : ℝ := (Fintype.card (AdmissibleScale Φ β r) : ℝ) with h_arg_5284
  have h_loc_8730 : M ≤ u := hE.step_bound
  have h_loc_11725 : M ≤ sc.T := h_loc_8730.trans h_loc_1774
  have h_le_7479 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h_le_4631 : Real.log RationalGradedStabilizer ≤ u := h_loc_19705.trans hR.small_scale_le
  have h_loc_20140 : Real.log Q₂ ≤ u := h_arg_811.trans hR.small_scale_le
  have h_lt_421 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have h_loc_18063 : (Q : ℝ) ≤ RationalGradedStabilizer := by
    have hF : (1 : ℝ) ≤ 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 := by
      have h1 : (1 : ℝ) ≤ 4 ^ coordinates_of_weight_operator β r := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ coordinates_of_weight_operator β r + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) (coordinates_of_weight_operator β r)]
      have h3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    calc (Q : ℝ) = 1 * Q := (one_mul _).symm
      _ ≤ 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q := mul_le_mul_of_nonneg_right hF h_lt_421.le
      _ ≤ RationalGradedStabilizer := h_le_4957
  have h_loc_2990 : Real.log Q ≤ u := (Real.log_le_log h_lt_421 h_loc_18063).trans h_le_4631
  have hcard : Real.log (Fintype.card (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂)) = M * Real.log Q₂ := by
    rw [show Fintype.card (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂) = Q₂ ^ Fintype.card (AdmissibleScale Φ β r) by
      simp [ScaledFiltrationCompatibility.Box, Fintype.card_pi, ZMod.card, Finset.prod_const]]
    rw [Nat.cast_pow, Real.log_pow]
  have h_loc_5093 : ∀ {L : ℝ}, L ≤ u → M * L ≤ u * u := fun hL =>
    (mul_le_mul_of_nonneg_left hL h_le_7479).trans (mul_le_mul_of_nonneg_right h_loc_8730 hu0)
  have h_le_6478 : u * u ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul h_loc_1774 h_loc_1774 hu0 adj_101.le
  have height_bound_prod : ∀ n : ℕ, Real.log (∏ _α : AdmissibleScale Φ β r, (n : ℝ)) = M * Real.log n := by
    intro n
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hβ := hN.beta_condition
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
  have h_loc_12609 : (r : ℝ) ≤ coordinates_of_weight_operator β r := by
    have h1 : 60 * (r : ℝ) / β ≤ coordinates_of_weight_operator β r := Nat.le_ceil _
    have h2 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      have := mul_le_mul_of_nonneg_left hN.beta_le_one_twentieth hr0
      linarith only [this, hr0]
    linarith only [h1, h2]
  have h_le_6772 : (20 : ℝ) ≤ Θ := by
    have h1 := hR.one_div_beta_le
    have h2 : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith only [hN.beta_le_one_twentieth]
    linarith only [h1, h2]
  have theta_pow_le_scale_1 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith only [h_le_6772]) (by norm_num)) hE.power_le_tensor_height
  have h_le_7878 : (scale_threshold β r : ℝ) = coordinates_of_weight_operator β r + 2 * r := by simp [scale_threshold]
  have h_le_2761 : (coordinates_of_weight_operator β r : ℝ) + 2 * r ≤ sc.T := by
    have h_loc_1937 : (coordinates_of_weight_operator β r : ℝ) ≤ Θ := hR.weight_coordinate_le_theta
    have h3 := mul_le_mul_of_nonneg_right h_le_6772 (by linarith only [h_le_6772] : (0 : ℝ) ≤ Θ)
    have e : Θ * Θ = Θ ^ 2 := by ring
    linarith only [h_loc_1937, h3, e, theta_pow_le_scale_1, h_loc_12609, h_le_6772]
  have h_le_5827 : (1 : ℝ) ≤ scale_threshold β r := by rw [h_le_7878]; linarith only [h_loc_12609, hr1]
  have h_le_1071 : (scale_threshold β r : ℝ) ≤ sc.T := by rw [h_le_7878]; exact h_le_2761
  have h_loc_21011 : 0 < scale_by_seven_fifths h * scale_threshold β r := by
    unfold scale_by_seven_fifths; have := hN.h_pos; positivity
  have ht : 0 < t := by rw [h_arg_6956]; exact Real.toNNReal_pos.mpr h_loc_21011
  have h_le_6537 : (t : ℝ) = scale_by_seven_fifths h * scale_threshold β r := Real.coe_toNNReal _ h_loc_21011.le
  have h_loc_10537 : sc.T ≤ (t : ℝ) := by
    rw [h_le_6537]
    refine h_loc_2794.trans ?_
    unfold scale_by_seven_fifths
    have := hN.h_pos
    nlinarith only [h_le_5827, this]
  have h_loc_451 : 1 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_7742 : sc.G ^ 2 ≤ R₀ / (t : ℝ) := by
    rw [le_div_iff₀ (by rw [h_le_6537]; exact h_loc_21011), h_le_6537]
    have e : sc.G ^ 2 * (scale_by_seven_fifths h * scale_threshold β r) = scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2 := by ring
    linarith only [e, hR₁]
  have htT : (1 / t : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := (one_div_le_one_div_of_le adj_101 h_loc_10537).trans h_loc_451
  have h_le_7296 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos hne_106).trans (by linarith only)
  have h_loc_9634 : sc.T / (1 / sc.G ^ 2) = sc.T * sc.G ^ 2 := by field_simp
  have h_loc_10339 : Real.log (sc.T / (1 / sc.G ^ 2)) ≤ 3 * sc.G := by
    rw [h_loc_9634]
    have h2 : sc.T * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right hle_120 (sq_nonneg sc.G)
      have e : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
      linarith only [this, e]
    calc Real.log (sc.T * sc.G ^ 2) ≤ Real.log (sc.G ^ 3) := Real.log_le_log (by positivity) h2
      _ = 3 * Real.log sc.G := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * sc.G := by linarith only [h_le_7296]
  have h_lt_325 : 0 ≤ Real.log (sc.T / (1 / sc.G ^ 2)) := by
    apply Real.log_nonneg
    rw [h_loc_9634]
    exact one_le_mul_of_one_le_of_one_le pol_110 (one_le_pow₀ continuous_matrix_eq)
  have hQ₂ : (Q₂ : ℝ) * sc.T ^ 4 ≤ Q :=
    calc (Q₂ : ℝ) * sc.T ^ 4 = sc.T ^ 2 * (sc.T ^ 2 * Q₂) := by ring
      _ ≤ h * (sc.T ^ 2 * Q₂) := mul_le_mul_of_nonneg_right h_le_4642 (by positivity)
      _ = h * sc.T ^ 2 * Q₂ := by ring
      _ ≤ Q := hQ
  have hq : Real.log (∏ _α : AdmissibleScale Φ β r, (RationalGradedStabilizer : ℝ)) + Real.log (∏ _α : AdmissibleScale Φ β r, (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [height_bound_prod, height_bound_prod, h_loc_2716]
    linarith only [h_loc_5093 h_le_4631, h_loc_5093 h_loc_2990, h_ne_zero_489]
  have hΓ : Real.log (Fintype.card (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    rw [hcard, h_loc_2716]
    linarith only [h_loc_5093 h_loc_20140, h_ne_zero_489, mul_nonneg hu0 hu0]
  obtain ⟨h_arg_2503, h_arg_8113, h_arg_14244, h_arg_7137, h_arg_8177⟩ := quadratic_growth_bounds_1 (T := sc.T) (G := sc.G) (M := M) (ρ := (scale_threshold β r : ℝ))
    (L := Real.log (sc.T / (1 / sc.G ^ 2))) h_le_889 lift_compatibility_1 hle_120 h_le_7479 h_loc_11725 h_le_5827 h_le_1071 h_lt_325 h_loc_10339
  set K : ℝ := 10 ^ 4 * (M * (sc.G + 1) + 1) * Real.log (sc.G ^ 3) with hK
  obtain ⟨hK0, h_ne_90, h_arg_4214⟩ := log_scale_constant_nonneg (T := sc.T) (G := sc.G) (M := M) (ρ := (scale_threshold β r : ℝ))
    h_le_889 lift_compatibility_1 hle_120 h_le_7479 h_loc_11725 h_le_5827 h_le_1071 hK
  have intertwine_transformed_operator : sc.e ≤ (sc.T ^ 2)⁻¹ :=
    hE.linear_count_le_log_cube.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by norm_num)))
  obtain ⟨h_arg_1689, h_arg_1355⟩ := combined_scale_error_le (M := M) h_le_889 lift_compatibility_1 hle_120 h_loc_11725 sc.ramification_index_pos.le intertwine_transformed_operator
  have hr : FiniteIndexData.SeparatedScaleBounds (sc.G ^ 20) (sc.G ^ 2) (1 / sc.G ^ 2) := by
    refine ⟨?_, ?_, ?_, ?_, le_rfl, ?_, ⟨sc.ω, ?_⟩⟩
    · linarith only [le_self_pow₀ continuous_matrix_eq (show 20 ≠ 0 by norm_num), h_le_889, hle_120]
    · linarith only [le_self_pow₀ continuous_matrix_eq (show 2 ≠ 0 by norm_num), h_le_889, hle_120]
    · exact pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
    · rw [← pow_mul]; exact pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
    · rw [div_le_one (by positivity)]; exact one_le_pow₀ continuous_matrix_eq
    · rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)) hE.power_bound
  have hpi := finite_family_scale_bound (w := w) (sc := sc) J (S := sc.G ^ 3) (K := K)
    (by linarith only [le_self_pow₀ continuous_matrix_eq (show 3 ≠ 0 by norm_num), h_le_889, hle_120])
    (by rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)) hE.power_bound) hK0 h_arg_8113 h_ne_90 le_rfl
  have h_loc_994 : ∀ i : Fin 3, wit_102 (change_box_modulus (β := β) (some (projective_residue_finset i)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100))
      (R₀ / t) (3 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
    intro i
    have hH : Real.log (∏ _α : AdmissibleScale Φ β r, (RationalGradedStabilizer : ℝ)) ≤ sc.T ^ 2 := by
      rw [height_bound_prod]; exact (h_loc_5093 h_le_4631).trans h_le_6478
    have hl := ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteTypeMeasure.place_parameter_estimate hr (some (projective_residue_finset i)) Q (Y := Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)
      (σ := sc.T) hN.one_le_rank pol_110 h_le_4717 hH (h_le_1071.trans h_le_4717) h_arg_2503 h_arg_14244 h_arg_4214 hpi
    exact witt_complexity_mono (ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.witt_bound_of_cartier_image hl) (fun _ => rfl) (h_arg_7137.trans h_loc_7742)
      (by linarith only [h_arg_1689, h_loc_451])
  have h_loc_4946 : wit_102 (Inv_100.differential_height_data_of_coordinates_2 1 : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂)) (R₀ / t) (3 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
    have hH : ∀ X : characteristic_locus → ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => Q₂), siegel_uniformization_1 X →
        H (fun o => id (X o)) ≤ sc.T ^ 2 := by
      intro X hX
      have h1 : H X ≤ Real.log (Fintype.card (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂)) := Ari_102.number_field_zeta_condition.ResidueDistributions.entropy_le_log_card hX.1
      rw [hcard] at h1
      exact h1.trans ((h_loc_5093 h_loc_20140).trans h_le_6478)
    have hz := FiniteIndexData.entropy_bound_of_separated_scales hr (1 : ℝ≥0) (by simp only [NNReal.coe_one]; exact one_le_pow₀ continuous_matrix_eq)
      (id : ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => Q₂) → _) pol_110 h_le_4717 hH (by positivity) (by positivity)
      (cartier_image_zero (w := w))
    refine witt_complexity_mono (ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.witt_bound_of_cartier_image hz) (fun X => zero_box_add_1 _) ?_ ?_
    · have := h_arg_8177.trans h_loc_7742
      simp only [NNReal.coe_one]
      linarith only [this]
    · simp only [NNReal.coe_one]
      linarith only [h_arg_1355, h_loc_451]
  have he : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := Real.rpow_nonneg adj_101.le _
  have key : ∀ g : ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => Q₂) → ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => Q₂),
      Function.Injective g →
      Le (fun a d => combine_residue_families_1 a (g d)) (change_siegel_modulus h Q R₀ (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100))
        (Inv_100.differential_height_data_of_coordinates_2 1 : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂))
        (300 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))) := by
    intro g hg
    have h_loc_1720 : ∀ i : Fin 3, Le (fun a d => combine_residue_families_1 a (g d))
        (change_box_modulus (β := β) (some (projective_residue_finset i)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100))
        (Inv_100.differential_height_data_of_coordinates_2 1 : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂)) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := fun i =>
      box_family_scale_estimate hE.exists_small_power_specialization _ h_lt_505 _ g hg h_le_2761 hQ₂ hq hΓ hE.step_bound
    have hc := indexed_action_comparison projective_residue_finset_injective lattice_point_zero_one (by norm_num) ht (R := R₀) (R' := R₀)
      (ξ := fun i => change_box_modulus (β := β) (some (projective_residue_finset i)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100))
      (y := fun _ => (Inv_100.differential_height_data_of_coordinates_2 1 : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂))) h_loc_1720 h_loc_994 (fun _ => h_loc_4946)
    have hn := constant_square_corner_bounds projective_residue_finset_injective lattice_point_zero_one (by norm_num) ht
      (R := R₀) (Inv_100.differential_height_data_of_coordinates_2 1 : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂)) h_loc_4946
    have hfin := le_of_square_corner_bounds hc hn
    refine family_le_mono hfin ?_
    have hsq : 1 ≤ Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hM1
    have h_loc_18083 : (100 : ℝ) / t ≤ 100 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left htT (by norm_num)
    have h_loc_5346 : (22 : ℝ) / t ≤ 22 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left htT (by norm_num)
    calc prime_power_residue_family_condition.neg_mul_error_bound sc 5 + 20 * (3 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) + 100 / (t : ℝ) + 2 * (2 * (3 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) + 22 / (t : ℝ))
        ≤ 300 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 * 1 := by linarith
      _ ≤ 300 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by gcongr
  exact ⟨key id Function.injective_id, key (fun d => -d) neg_injective⟩

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueSetDensity
