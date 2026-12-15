module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ResidueMeasureOfGalois_M86618
public import P.SquareCornerBoundsTrans_M37519
public import P.ConstantSquareCornerBounds_M88703
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.ExistsChartForParameterFiber_M97304
public import P.WeightedProductCoordinateBound_M31763
public import P.ScaledBoxFamilyBound_M66596
public import P.UltrascaleBoundsOfExtendedEstimate_M49934

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteWeights_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.Filter

open Classical

open ExtendedRiemannHypothesis_1.PrimeMeasureTheory (marked_geometric_fiber)

theorem square_corner_bounds_trans_2 {Γ : Type} [Fintype Γ] {w : FlatUltrafilterModel} {y y' y'' : Inv_100 w Γ} {e e' : ℝ} (h : SquareCornerBounds y y' e)
    (h' : SquareCornerBounds y' y'' e') : SquareCornerBounds y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem square_corner_bounds_mono_2 {Γ : Type} [Fintype Γ] {w : FlatUltrafilterModel} {y y' : Inv_100 w Γ} {e e' : ℝ} (h : SquareCornerBounds y y' e)
    (he : e ≤ e') : SquareCornerBounds y y' e' := fun X hX => (h X hX).trans he

theorem standard_triple_lattice_point_2 : lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩

theorem square_corner_bounds_average {Γ : Type} [Fintype Γ] {w : FlatUltrafilterModel} {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (R : ℕ)
    {z z' : marked_geometric_fiber → Inv_100 w Γ} (h : ∀ v, SquareCornerBounds (z v) (z' v) 0) :
    SquareCornerBounds (siegel_family_average ϖ R z) (siegel_family_average ϖ R z') (6 * (ϖ : ℝ)⁻¹) := by
  have h1 := SquareCornerBounds.has_100 zero_one_two_injective standard_triple_lattice_point_2 (by norm_num) hϖ R
    (z := fun i => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (z (marked_fiber_triple i)))
    (z' := fun i => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (z' (marked_fiber_triple i))) (e := 0)
    (fun i => by
      have := SquareCornerBounds.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (h (marked_fiber_triple i))
      rw [mul_zero] at this
      exact this)
  intro X hX
  have h2 := SquareCornerBounds.smul 3 h1 X hX
  unfold siegel_family_average
  refine h2.trans (le_of_eq ?_)
  push_cast
  ring

theorem square_corner_bounds_smul_2 {Γ : Type} [Fintype Γ] {w : FlatUltrafilterModel} {c : ℝ≥0} (hc : c ≠ 0) {Z P : Inv_100 w Γ}
    (h : SquareCornerBounds (Inv_100.smul c⁻¹ Z) P 0) : SquareCornerBounds Z (Inv_100.smul c P) 0 := by
  intro X hX
  have e0 : c⁻¹ • Z.Y X = P.Y X := dist_le_zero.1 (h X hX)
  show dist (Z.Y X) (c • P.Y X) ≤ 0
  rw [← e0, smul_smul, mul_inv_cancel₀ hc, one_smul, dist_self]

theorem power_scale_le_tau_mul {Y T τ h Q : ℝ} {n c : ℕ} (h_le_6454 : 1 ≤ Y) (h_loc_22210 : 100 ≤ T) (h_le_3732 : 100 * T ≤ h) (hc : 2 ≤ c)
    (hτ : T * h⁻¹ ≤ τ) (hQ : Y ^ (3 * n) * (h * T) ^ c ≤ Q) : 10 * Y ^ n * T ≤ τ * Q := by
  have adj_101 : 0 < T := by linarith
  have log_height_linear_family : 0 < h := by linarith
  have h_le_4907 : 0 ≤ τ := le_trans (by positivity) hτ
  have e1 : Y ^ n ≤ Y ^ (3 * n) := pow_le_pow_right₀ h_le_6454 (by omega)
  have h_loc_7722 : (1 : ℝ) ≤ h * T := by nlinarith
  have e2 : (h * T) ^ 2 ≤ (h * T) ^ c := pow_le_pow_right₀ h_loc_7722 hc
  have spe_100 : 10 * h ≤ (h * T) ^ 2 := by nlinarith
  have h_lt_528 : 0 < Y ^ n := by positivity
  have key : 10 * h * Y ^ n ≤ Y ^ (3 * n) * (h * T) ^ c := by
    calc 10 * h * Y ^ n ≤ (h * T) ^ c * Y ^ (3 * n) := mul_le_mul (spe_100.trans e2) e1 h_lt_528.le (by positivity)
      _ = _ := by ring
  calc 10 * Y ^ n * T = (T * h⁻¹) * (10 * h * Y ^ n) := by
        rw [show (T * h⁻¹) * (10 * h * Y ^ n) = 10 * Y ^ n * T * (h * h⁻¹) by ring, mul_inv_cancel₀ log_height_linear_family.ne',
          mul_one]
    _ ≤ τ * (Y ^ (3 * n) * (h * T) ^ c) := mul_le_mul hτ key (by positivity) h_le_4907
    _ ≤ τ * Q := mul_le_mul_of_nonneg_left hQ h_le_4907

set_option maxHeartbeats 800000 in
theorem exists_uniform_ultrascale_threshold (hH : galois_field_measure_condition) (hT : ExtendedRiemannHypothesis_1.SignedPairingIdentities.residue_class_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∀ A : ℝ,
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → UltrascaleParameterBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → residue_family_bound η m g → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → Nonempty σ₀ →
    ∀ (Q₁ Q₀ : ℕ) [NeZero Q₁] [NeZero Q₀], (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ →
    ∀ (J : ∀ a : σ₀, w.InvariantPairApproximation sc Q₁ ((RootEnumerationCertificate.exists_refined_invariant_approximation (g a)).concatenate_intervals h η))
      (J₀ : ∀ α : σ₀ × Fin (r + 1), w.InvariantPairApproximation sc Q₀ ((root_enumeration_certificate_of_multiplicities r (g α.1) α.2).concatenate_intervals h η)),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
      SquareCornerBounds (siegel_family_average (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R') fun v =>
      complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (replicate_siegel_family r (Inv_100.wei_100 fun a => (J a).toEquivariantApproximation.toInv_100)))
        (Inv_100.smul (10 * r : ℝ≥0) (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100))
        (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨h_arg_2814, hN⟩ := NonnegativeLog_2.ultrascale_bounds_of_extended_estimate hH hT
  refine ⟨h_arg_2814, fun ce hce A => ?_⟩
  obtain ⟨c1, hN⟩ := hN ce hce (A + 1)
  refine ⟨max c1 (⌈729 * (|A| + 3)⌉₊ + 2000), fun c hc => ?_⟩
  have hc1 : c1 ≤ c := le_trans (le_max_left _ _) hc
  have nor_101 : ⌈729 * (|A| + 3)⌉₊ + 2000 ≤ c := le_trans (le_max_right _ _) hc
  intro Θ B x w sc h η m r σ₀ _ _ g h_loc_24702 h_loc_22189 h1r hrm hmn hlo_138 h_loc_22471 eva_108 Q₁ Q₀ _ _ hQ exh_100 h_monic_37 J J₀ R' h_le_2760 h_loc_1580
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_7234 : (100 : ℝ) ≤ Θ := h_loc_22189.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have h_le_1482 : 2000 ≤ c := by omega
  have theta_pow_le_scale_1 : Θ ^ c ≤ sc.T := h_loc_22189.pow_le
  have h_le_7948 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_le_5806 (by omega)) theta_pow_le_scale_1
  have h_le_4642 : sc.T ^ 2 ≤ h := le_trans (pow_le_pow_right₀ pol_110 (by omega)) h_loc_24702.scale_pow_le_2
  have h_le_3732 : 100 * sc.T ≤ h := by nlinarith
  have log_height_linear_family : 0 < h := by linarith
  have continuous_matrix_eq : h ≤ sc.G := by
    have h_loc_16353 : (1 : ℝ) ≤ h * sc.T := by nlinarith
    calc h ≤ h * sc.T := le_mul_of_one_le_right log_height_linear_family.le pol_110
      _ ≤ (h * sc.T) ^ c := le_self_pow₀ h_loc_16353 (by omega)
      _ ≤ sc.G := h_loc_24702.bound_eq_trans
  set ϖ : ℝ≥0 := Real.toNNReal (2 / 5 * h) with h_arg_382
  have h_loc_18581 : (ϖ : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  have h_ne_zero_1094 : 0 < ϖ := by rw [← NNReal.coe_pos, h_loc_18581]; positivity
  have h_le_632 : sc.T ≤ ϖ := by rw [h_loc_18581]; nlinarith
  have h_loc_12198 : (ϖ : ℝ) ≤ sc.G := by rw [h_loc_18581]; nlinarith
  have h_loc_19620 : Fintype.card (σ₀ × Fin (r + 1)) = Fintype.card σ₀ * (r + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have h_lt_439 : 0 < Fintype.card σ₀ := Fintype.card_pos
  have hrM : r + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by rw [h_loc_19620]; nlinarith
  have h_mem_1472 : Fintype.card σ₀ ≤ Fintype.card (σ₀ × Fin (r + 1)) := by rw [h_loc_19620]; nlinarith
  have h_loc_20499 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := h_loc_22189.names
  have h_loc_18126 : (Fintype.card σ₀ : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_mem_1472) h_loc_20499
  have h_loc_3961 : (r : ℝ) + 1 ≤ Θ := le_trans (by exact_mod_cast hrM) h_loc_20499
  have h_le_1350 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 2) ^ (1000 : ℕ) ≤ sc.T := by
      rw [← pow_mul]; exact (pow_le_pow_right₀ h_le_5806 (by omega)).trans theta_pow_le_scale_1
    have e : ((Θ ^ 2) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) = Θ ^ 2 := by
      rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    calc Θ ^ 2 = ((Θ ^ 2) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := e.symm
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h_le_2888 : Θ + 3 ≤ Θ ^ 2 := by nlinarith
  have hnm : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have uniform_intermediate_valuation_condition_1 : (r : ℝ) + ((0 : ℕ) : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Nat.cast_zero, add_zero]; linarith
  have h_loc_22759 : sc.ω.S.Nonempty := Finset.nonempty_iff_ne_empty.2 fun hS => by
    have h1 := sc.ω.sum_fiber_eq_sum_sigma
    rw [hS, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := h_loc_22759
  have h_lt_228 : (7 : ℝ) ≤ sc.Y := le_trans (by exact_mod_cast sc.ω.seven_le_mem P hP) (sc.exists_computable_growth_exponent P hP).2
  have hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₀ :=
    power_scale_le_tau_mul (by linarith) h_loc_22210 h_le_3732 (by omega) h_loc_24702.scale_mul_inv_le_tau h_monic_37
  have hQ' : 3 ^ r * ((r : ℝ) + 1) * (Q₀ : ℝ) * sc.T ^ 10 ≤ Q₁ := by
    have : 3 ^ r * ((r : ℝ) + 1) * (Q₀ : ℝ) * sc.T ^ 10 = (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
    rw [this]; exact hQ
  have h_loc_24008 : (ϖ : ℝ) * sc.G ^ 2 ≤ R' := by rw [h_loc_18581]; exact h_le_2760
  have hB := Full_1.bounded_family_estimate h_loc_22471 (fun a => (J a).concatenate_intervals) (fun a => (J a).le_one) J uniform_intermediate_valuation_condition_1 hnm hQ'
    exh_100 hq' h_le_632 h_loc_12198 h_loc_24008 (le_refl (Fintype.card σ₀ * R'))
  have hρ : ∀ v, Full_1.marked_fiber_weight_1 0 v = 0 := by intro v; cases v <;> simp [Full_1.marked_fiber_weight_1]
  have hA := square_corner_bounds_average h_ne_zero_1094 (Fintype.card σ₀ * R')
    (z := fun v => complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0
      (replicate_siegel_family r (Inv_100.wei_100 fun a => (J a).toEquivariantApproximation.toInv_100)))
    (z' := fun v => complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : σ₀ × Fin (r + 1) => Q₀) v (Full_1.marked_fiber_weight_1 0 v)
      (complex_period_condition.invariant_family_of_approximations (Q := fun _ : σ₀ × Fin (r + 1) => Q₁) (Full_1.marked_fiber_weight_1 0 v) fun α => J α.1))
    (fun v => by
      dsimp only
      rw [hρ v]
      exact complex_period_condition.square_corner_comparison v 0 (ResidueWeights_1.weighted_product_coordinate_bound w r J))
  have h_loc_19636 : ∀ a, SquareCornerBounds (Full_1.modular_invariant_family r 0 (J a) Q₀ ϖ R')
      (Inv_100.smul (10 * r : ℝ≥0) (Inv_100.wei_100 fun β : Unit × Fin (r + 1) => (J₀ (a, β.2)).toEquivariantApproximation.toInv_100))
      (Θ ^ (-(A + 1))) := fun a =>
    hN c hc1 Θ B x w sc h η m r (Fintype.card (σ₀ × Fin (r + 1))) (g a) h_loc_24702 h_loc_22189 hrM h1r hrm hmn
      ⟨fun _ k => hlo_138.1 a k, fun _ k => hlo_138.2 a k⟩ h_loc_22471 Q₁ Q₀ hQ exh_100 h_monic_37 (J a) (fun l => J₀ (a, l)) R'
      h_le_2760 h_loc_1580
  have h_loc_7196 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast h1r
    positivity
  have hE := square_corner_bounds_smul_2 h_loc_7196
    (ResidueWeights_1.scaled_box_family_bound w r h1r (q' := Q₀) fun a l => (J₀ (a, l)).toEquivariantApproximation.toInv_100)
  set ε : ℝ := sc.T ^ (-((1 / 3 : ℝ) ^ 6)) with h_arg_3884
  have h_le_3914 : prime_power_residue_family_condition.neg_mul_error_bound sc 6 = ε := rfl
  have hu : (ϖ : ℝ)⁻¹ ≤ ε := by
    have h1 : (ϖ : ℝ)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ adj_101 h_le_632
    have h2 : sc.T⁻¹ ≤ ε := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    linarith
  have h_le_1032 : ε * 10 ^ 6 ≤ Θ ^ (-A) := by
    have h1 : ε ≤ (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 6)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) theta_pow_le_scale_1 (by norm_num)
    have h2 : (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 6)) = Θ ^ (-((c : ℝ) * (1 / 3) ^ 6)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_3767.le]; ring_nf
    have h_loc_24499 : (729 * (|A| + 3) : ℝ) ≤ c :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈729 * (|A| + 3)⌉₊ ≤ c by omega))
    have h3 : Θ ^ (-((c : ℝ) * (1 / 3) ^ 6)) ≤ Θ ^ (-(A + 3)) :=
      Real.rpow_le_rpow_of_exponent_le h_le_5806 (by have := le_abs_self A; nlinarith)
    have hsplit : Θ ^ (-A) = Θ ^ (-(A + 3)) * Θ ^ ((3 : ℕ) : ℝ) := by
      rw [← Real.rpow_add h_le_3767]; congr 1; push_cast; ring
    rw [Real.rpow_natCast] at hsplit
    have h_loc_3391 : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
      calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
        _ ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) h_loc_7234 3
    have hp : 0 ≤ Θ ^ (-(A + 3)) := (Real.rpow_pos_of_pos h_le_3767 _).le
    rw [h2] at h1
    nlinarith
  have hxA : Θ ^ (-(A + 1)) * 100 ≤ Θ ^ (-A) := by
    have hsplit : Θ ^ (-A) = Θ ^ (-(A + 1)) * Θ ^ ((1 : ℕ) : ℝ) := by
      rw [← Real.rpow_add h_le_3767]; congr 1; push_cast; ring
    rw [Real.rpow_natCast, pow_one] at hsplit
    have hp : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos h_le_3767 _).le
    nlinarith
  have hsq : Real.sqrt (∑ _a : σ₀, (Θ ^ (-(A + 1))) ^ 2) = Real.sqrt (Fintype.card σ₀) * Θ ^ (-(A + 1)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (Real.rpow_pos_of_pos h_le_3767 _).le]
  have hD := SquareCornerBounds.exi_108 (FiniteIndexData.uniform_fibers_of_equiv (complex_period_condition.scale_box_equiv_1 fun _ : σ₀ × Fin (r + 1) => Q₀))
    (square_corner_bounds_mono_2 (SquareCornerBounds.wei_100 h_loc_19636) (le_of_eq hsq))
  have h_le_7120 : Real.sqrt (Fintype.card σ₀) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    Real.sqrt_le_sqrt (by exact_mod_cast h_mem_1472)
  have h_lt_1218 : 1 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    Real.one_le_sqrt.2 (by exact_mod_cast (le_trans (by omega) hrM))
  have hx0 : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos h_le_3767 _).le
  have h_ne_zero_861 : 0 ≤ Θ ^ (-A) := (Real.rpow_pos_of_pos h_le_3767 _).le
  have hε0 : 0 ≤ ε := (Real.rpow_pos_of_pos adj_101 _).le
  have shifted_commutator_sandwich_eq_zero : Real.sqrt (Fintype.card σ₀) * Θ ^ (-(A + 1)) ≤
      Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) * (Θ ^ (-A) / 100) :=
    mul_le_mul h_le_7120 (by linarith) hx0 (by positivity)
  have mul_106 : Θ ^ (-A) ≤ Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    le_mul_of_one_le_right h_ne_zero_861 h_lt_1218
  have szp_100 := square_corner_bounds_trans_2 (square_corner_bounds_trans_2 (square_corner_bounds_trans_2 hA hB.1) hD) hE
  intro X hX
  refine (szp_100 X hX).trans ?_
  linarith

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteWeights_3
