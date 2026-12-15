module

public import P.SiegelScaleBounds_M04396
public import P.Core_M63696
public import P.SquareCornerBounds_M08298
public import P.SiegelUniformizationFstOfProd_M67785
public import P.IndepCoordRestrict_M21759
public import P.DivisibilityScaleBound_M95805
public import P.ExistsResidueCellWithMomentBounds_M18009
public import P.CombineResidueCoordinatesBijective_M33401
public import P.ProfileComparisonComm_M38105

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.IntegralEstimates_1

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

private theorem exists_small_index_exponent : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0},
    modular_divisibility_data_condition_1 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → θ ≤ 1 →
    0 ≤ lo → lo + (c + 30) * Real.log sc.T ≤ U → ∀ (y : Inv_100 w (∀ α, ZMod (q α))),
    (∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) (p α)) ∧ Nonempty (w.InvariantPairApproximation sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ)))) →
    (∀ (q' : ℕ) [NeZero q'], lo ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : ResidueCellEstimate w sc q' (fun m μ => min (p α m μ) θ), ResidueMomentBounds ζ) →
    siegel_scale_bounds sc p y lo U δ →
    siegel_scale_bounds sc (fun α m μ => p α m μ - θ) (global_bound_of_projective_image θ y) lo (U - 10 * Real.log sc.T) (δ + 2 * neg_mul_error_bound sc 4 + 2 * neg_mul_error_bound sc 1) := by
  obtain ⟨c₀, hc₀⟩ := divisibility_scale_bound
  refine ⟨c₀, ?_⟩
  intro w sc σ _ _ q _ p lo U δ θ hT hσ hU hθ hle_130 hlo y hex hcell h
  intro Q _ hQ hQl J'
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hL : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_loc_3705 : ∀ α, (1 : ℝ) ≤ Q α := fun α => by
    have := Nat.pos_of_ne_zero (NeZero.ne (Q α)); exact_mod_cast this
  have tangent_size_one_of_height_axioms : ∀ α, (1 : ℝ) ≤ q α := fun α => by
    have := Nat.pos_of_ne_zero (NeZero.ne (q α)); exact_mod_cast this
  have orbit_height := fun α => exists_auxiliary_moduli (c₀ := c₀) hT.1 hle_130 hlo
    (Nat.pos_of_ne_zero (NeZero.ne (Q α))) (hQl α).2
  choose q' Q₀ h_ne_zero_1227 hdvd h_mem_139 h_loc_14699 h_loc_816 h_le_8379 h_arg_10745 using orbit_height
  have h_loc_19760 : ∀ α, (Q α : ℝ) ≤ Q₀ α := fun α =>
    le_trans (le_mul_of_one_le_right (by linarith [h_loc_3705 α]) (one_le_pow₀ pol_110)) (h_le_8379 α)
  have h_loc_19982 : ∀ α, (1 : ℝ) ≤ Q₀ α := fun α => (h_loc_3705 α).trans (h_loc_19760 α)
  haveI : ∀ α, NeZero (q' α) := fun α => ⟨Nat.pos_iff_ne_zero.1 (h_ne_zero_1227 α)⟩
  haveI : ∀ α, NeZero (Q₀ α) := fun α => ⟨by have := h_loc_19982 α; intro h0; rw [h0] at this; norm_num at this⟩
  set Alg_100 : σ → ℕ := fun α => ⌈(Q₀ α : ℝ) * sc.T ^ 10⌉₊ with h_arg_10727
  have hQb := fun α => ceil_scale_log_bound (h_loc_19982 α) pol_110 10
  have h_loc_10661 : ∀ α, (1 : ℝ) ≤ Alg_100 α := fun α =>
    le_trans (one_le_mul_of_one_le_of_one_le (h_loc_19982 α) (one_le_pow₀ pol_110)) (hQb α).1
  haveI : ∀ α, NeZero (Alg_100 α) := fun α => ⟨by have := h_loc_10661 α; intro h0; rw [h0] at this; norm_num at this⟩
  set weighted_value_condition : σ → ℕ := fun α => ⌈(Alg_100 α : ℝ) * sc.T ^ 10⌉₊ with h_arg_6399
  have h_le_3344 := fun α => ceil_scale_log_bound (h_loc_10661 α) pol_110 10
  have h_le_5814 : ∀ α, (1 : ℝ) ≤ weighted_value_condition α := fun α =>
    le_trans (one_le_mul_of_one_le_of_one_le (h_loc_10661 α) (one_le_pow₀ pol_110)) (h_le_3344 α).1
  haveI : ∀ α, NeZero (weighted_value_condition α) := fun α => ⟨by have := h_le_5814 α; intro h0; rw [h0] at this; norm_num at this⟩
  have h_loc_2990 : ∀ α, lo ≤ Real.log (Q α) := fun α => (hQl α).1
  have h_le_646 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α =>
    (h_loc_2990 α).trans (Real.log_le_log (by linarith [h_loc_3705 α]) (h_loc_19760 α))
  have h_loc_23075 : ∀ α, (Q₀ α : ℝ) ≤ Alg_100 α := fun α =>
    le_trans (le_mul_of_one_le_right (by linarith [h_loc_19982 α]) (one_le_pow₀ pol_110)) (hQb α).1
  have h_loc_14594 : ∀ α, (Alg_100 α : ℝ) ≤ weighted_value_condition α := fun α =>
    le_trans (le_mul_of_one_le_right (by linarith [h_loc_10661 α]) (one_le_pow₀ pol_110)) (h_le_3344 α).1
  have h_le_6246 : ∀ α, lo ≤ Real.log (Alg_100 α) := fun α =>
    (h_le_646 α).trans (Real.log_le_log (by linarith [h_loc_19982 α]) (h_loc_23075 α))
  have h_loc_22132 : ∀ α, lo ≤ Real.log (weighted_value_condition α) := fun α =>
    (h_le_6246 α).trans (Real.log_le_log (by linarith [h_loc_10661 α]) (h_loc_14594 α))
  have coefficient_norm_4 : (1 : ℝ) ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le adj_101]
    refine le_trans (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)) (le_trans ?_ hT.1)
    exact le_trans (by norm_num : (3 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h_le_2395 : lo + 1 ≤ U + 30 * Real.log sc.T := by
    have := mul_nonneg (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ c₀) hL
    nlinarith
  have h_le_1378 : ∀ α, Real.log (Alg_100 α) ≤ U + 30 * Real.log sc.T := fun α => by
    have := (hQb α).2; have := h_arg_10745 α; push_cast at *; linarith
  have h_le_6958 : ∀ α, Real.log (weighted_value_condition α) ≤ U + 30 * Real.log sc.T := fun α => by
    have := (h_le_3344 α).2; have := (hQb α).2; have := h_arg_10745 α; push_cast at *; linarith
  have h_loc_1783 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α := hQ
  have h_loc_15778 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (h_loc_1783 α).trans (h_loc_19760 α)
  have h_loc_22399 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Alg_100 α := fun α => (h_loc_15778 α).trans (h_loc_23075 α)
  have h_loc_23659 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ weighted_value_condition α := fun α => (h_loc_22399 α).trans (h_loc_14594 α)
  have e0 := hex Q₀ h_loc_15778 (fun α => ⟨h_le_646 α, by linarith [h_arg_10745 α]⟩)
  have antilinear_part_eq := hex Alg_100 h_loc_22399 (fun α => ⟨h_le_6246 α, h_le_1378 α⟩)
  have e2 := hex weighted_value_condition h_loc_23659 (fun α => ⟨h_loc_22132 α, h_le_6958 α⟩)
  have J₀ : ∀ α, w.InvariantPairApproximation sc (Q₀ α) (p α) := fun α => Classical.choice (e0 α).1
  have J₀' : ∀ α, w.InvariantPairApproximation sc (Q₀ α) (fun m μ => p α m μ - θ) := fun α => Classical.choice (e0 α).2.2.1
  have h_le_8067 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_arg_10745 α]
  have h_loc_11894 : ∀ α, SquareCornerBounds (global_bound_of_projective_image θ (J₀ α).toEquivariantApproximation.toInv_100) (J₀' α).toEquivariantApproximation.toInv_100 (neg_mul_error_bound sc 4) := fun α => by
    obtain ⟨h_loc_1150, -, h_arg_6199⟩ := exists_residue_cell_with_moment_bounds hT (h_le_8067 α) (Classical.choice (e0 α).2.2.2)
    exact hc₀ hT hθ (hdvd α) (h_loc_816 α) (by push_cast; exact (hQb α).1) (by linarith [h_le_1378 α])
      (antilinear_part_eq α).1 (antilinear_part_eq α).2.1 (antilinear_part_eq α).2.2.1 (hcell (q' α) (h_mem_139 α) (by linarith [h_loc_14699 α, h_le_2395]) α)
      (Q₂ := weighted_value_condition α) (by push_cast; exact (h_le_3344 α).1) (by linarith [h_le_6958 α]) (e2 α).1 (e2 α).2.1
      (antilinear_part_eq α).2.2.2 ⟨h_loc_1150, h_arg_6199⟩ (e0 α).2.1 (J₀ α) (J₀' α)
  have spe_100 : 0 ≤ neg_mul_error_bound sc 4 := Real.rpow_nonneg (le_of_lt adj_101) _
  have h₀ := action_bound_of_square_error (projective_image_relation (h Q₀ h_loc_15778 (fun α => ⟨h_le_646 α, by linarith [h_arg_10745 α]⟩) J₀) θ)
    (square_corner_family_bound_1 spe_100 J₀ J₀' h_loc_11894)
  have h₀' : Le combine_residue_families_1 (Inv_100.wei_100 fun α => (J₀' α).toEquivariantApproximation.toInv_100) (global_bound_of_projective_image θ y)
      ((δ + 2 * neg_mul_error_bound sc 4) * √(Fintype.card σ)) := family_le_mono h₀ (le_of_eq (by ring))
  have hq4 : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) (by linarith [tangent_size_one_of_height_axioms α])) (h_loc_1783 α)
  refine family_le_mono (comparison_of_bijective_action hT hσ (global_bound_of_projective_image θ y) h_le_8067 J₀' h₀' hq4 h_le_8379 J') (le_of_eq ?_)
  ring

theorem invariant_family_extension_1 (hT : modular_divisibility_data_condition_1 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) (c : ℝ≥0) (y : Inv_100 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) (p α)))
    (h : siegel_scale_bounds sc p y lo U δ) :
    siegel_scale_bounds sc (fun α => c • p α) (Inv_100.smul c y) lo U (c * δ + (1 + c) * neg_mul_error_bound sc 1) := by
  intro Q _ hQ hQl J'
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have exh_100 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have J : ∀ α, w.InvariantPairApproximation sc (Q α) (p α) := fun α =>
    Classical.choice (hex Q hQ (fun α => ⟨(hQl α).1, by linarith [(hQl α).2]⟩) α)
  have h1 := le_smul (h Q hQ hQl J) c
  have h2 := action_bound_of_square_error h1 (weighted_product_comparison c J J')
  refine family_le_mono h2 ?_
  have hs := sqrt_error_le hT
  have hc : (0 : ℝ) ≤ c := c.2
  have hq : (0 : ℝ) ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (mul_nonneg (le_of_lt sc.ramification_index_pos) (by linarith))]
  have key : 2 * ((1 + (c : ℝ)) * (10 * √(sc.e * sc.T))) ≤ (1 + c) * neg_mul_error_bound sc 1 := by nlinarith [Real.sqrt_nonneg (sc.e * sc.T)]
  nlinarith [mul_le_mul_of_nonneg_right key hq]

theorem siegel_scale_bounds_map {Θ : Type} [Fintype Θ] (ρ : ℝ≥0) (φ : (∀ α, ZMod (q α)) → Θ)
    (y : Inv_100 w (∀ α, ZMod (q α))) (h : siegel_scale_bounds sc p y lo U δ) : siegel_scale_bounds sc p (square_corner_bounds_map ρ φ y) lo U δ := by
  intro Q _ hQ hQl J
  have h1 := le_add_right_1 (h Q hQ hQl J) (square_corner_bounds_map ρ φ (exists_bounded_local_ideal_expansion : Inv_100 w (∀ α, ZMod (q α))))
  refine ⟨h1.1, fun A X h_le_5470 => ?_⟩
  have h2 := h1.2 A X h_le_5470
  simpa [FiniteIndexData.add, Inv_100.combine_siegel_families, square_corner_bounds_map, FiniteIndexData.exists_bounded_local_ideal_expansion, MetricCone.zero_box_add_1] using h2

theorem invariant_siegel_family_comparison_1 (hT : modular_divisibility_data_condition_1 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) {p' : σ → ℕ → ℝ → ℝ≥0} {δ' : ℝ}
    (y y' : Inv_100 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) (p α)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) (p' α)))
    (h : siegel_scale_bounds sc p y lo U δ) (h' : siegel_scale_bounds sc p' y' lo U δ') :
    siegel_scale_bounds sc (p + p') (add y y') lo U (δ + δ' + neg_mul_error_bound sc 1) := by
  intro Q _ hQ hQl invariant_pair_approx
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have exh_100 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_le_2815 : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T :=
    fun α => ⟨(hQl α).1, by linarith [(hQl α).2]⟩
  have J : ∀ α, w.InvariantPairApproximation sc (Q α) (p α) := fun α => Classical.choice (hex Q hQ h_le_2815 α).1
  have J' : ∀ α, w.InvariantPairApproximation sc (Q α) (p' α) := fun α => Classical.choice (hex Q hQ h_le_2815 α).2
  have h1 := lintegral_le_of_exceptional_set (h Q hQ hQl J) (h' Q hQ hQl J')
  have h2 := action_bound_of_square_error h1 (square_corner_bounds_product_sum J J' invariant_pair_approx)
  refine family_le_mono h2 ?_
  have hs := sqrt_error_le hT
  have hq : (0 : ℝ) ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (mul_nonneg (le_of_lt sc.ramification_index_pos) (by linarith))]
  have key : 2 * (30 * √(sc.e * sc.T)) ≤ neg_mul_error_bound sc 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right key hq]

theorem exists_uniform_modulus_threshold : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0},
    modular_divisibility_data_condition_1 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → θ ≤ 1 →
    lo + (c + 30) * Real.log sc.T ≤ U → ((c : ℝ) + 30) * Real.log sc.T ≤ U → ∀ (y : Inv_100 w (∀ α, ZMod (q α))),
    (∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) (p α)) ∧ Nonempty (w.InvariantPairApproximation sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ)))) →
    (∀ (q' : ℕ) [NeZero q'], lo ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : ResidueCellEstimate w sc q' (fun m μ => min (p α m μ) θ), ResidueMomentBounds ζ) →
    siegel_scale_bounds sc p y lo U δ →
    siegel_scale_bounds sc (fun α m μ => p α m μ - θ) (global_bound_of_projective_image θ y) lo (U - 10 * Real.log sc.T) (δ + 3 * neg_mul_error_bound sc 4) := by
  obtain ⟨c, hc⟩ := exists_small_index_exponent
  refine ⟨c, ?_⟩

  intro w sc σ _ _ q _ p lo U δ θ hT hσ hU hθ hlo hcU y hex hcell h
  have hL : 0 ≤ Real.log sc.T := Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num)) hT.1)
  have h_loc_22453 : lo ≤ max lo 0 := le_max_left _ _
  have h0 : 0 ≤ max lo 0 := le_max_right _ _
  have h_le_1572 : max lo 0 + (c + 30) * Real.log sc.T ≤ U := by
    rcases max_cases lo 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  have hex' : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, max lo 0 ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) (p α)) ∧ Nonempty (w.InvariantPairApproximation sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) :=
    fun Q _ hQ hQl => hex Q hQ fun α => ⟨h_loc_22453.trans (hQl α).1, (hQl α).2⟩
  have h_loc_9045 : ∀ (q' : ℕ) [NeZero q'], max lo 0 ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : ResidueCellEstimate w sc q' (fun m μ => min (p α m μ) θ), ResidueMomentBounds ζ :=
    fun q' _ h1 h2 => hcell q' (h_loc_22453.trans h1) h2
  have h' : siegel_scale_bounds sc p y (max lo 0) U δ :=
    fun Q _ hQ hQl J => h Q hQ (fun α => ⟨h_loc_22453.trans (hQl α).1, (hQl α).2⟩) J
  intro Q _ hQ hQl J'
  have h_le_2815 : ∀ α, max lo 0 ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T := fun α => by
    have h_loc_3705 : (1 : ℝ) ≤ Q α := by
      have := Nat.pos_of_ne_zero (NeZero.ne (Q α)); exact_mod_cast this
    exact ⟨max_le (hQl α).1 (Real.log_nonneg h_loc_3705), (hQl α).2⟩
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_lt_382 : (16 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have hx : (2 : ℝ) ≤ sc.T ^ (26 / 81 : ℝ) := by
    by_contra hlt
    push_neg at hlt
    have h4 : (sc.T ^ (26 / 81 : ℝ)) ^ 4 < 2 ^ 4 :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg (le_of_lt adj_101) _) (by norm_num)
    have h5 : (sc.T ^ (26 / 81 : ℝ)) ^ 4 = sc.T ^ (104 / 81 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt adj_101)]; norm_num
    have abv_100 : sc.T ≤ sc.T ^ (104 / 81 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 : ℝ) ≤ 104 / 81 by norm_num)
      simpa using this
    rw [h5] at h4
    linarith
  have h_le_3817 : 2 * neg_mul_error_bound sc 1 ≤ neg_mul_error_bound sc 4 := by
    have hsplit : neg_mul_error_bound sc 4 = neg_mul_error_bound sc 1 * sc.T ^ (26 / 81 : ℝ) := by
      unfold neg_mul_error_bound
      rw [← Real.rpow_add adj_101]; norm_num
    have he : 0 ≤ neg_mul_error_bound sc 1 := Real.rpow_nonneg (le_of_lt adj_101) _
    rw [hsplit]; nlinarith
  refine family_le_mono (hc hT hσ hU hθ h0 h_le_1572 y hex' h_loc_9045 h' Q hQ h_le_2815 J') ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
