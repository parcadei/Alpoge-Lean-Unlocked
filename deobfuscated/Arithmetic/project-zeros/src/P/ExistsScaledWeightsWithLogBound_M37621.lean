module

public import P.SiegelScaleBounds_M04396
public import P.Core_M63696
public import P.SquareCornerBounds_M08298
public import P.SiegelUniformizationFstOfProd_M67785
public import P.UniformWeightScaleEstimate_M27595
public import P.ExistsResidueCellWithMomentBounds_M18009
public import P.CombineResidueCoordinatesBijective_M33401
public import P.UltrascaleSqrtBound_M63919
public import P.ProfileComparisonComm_M38105
public import P.SubgradientEstimateOfAntitone_M39468

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

omit [Fintype σ] [DecidableEq σ] in
private theorem exists_scaled_weights_with_log_bound {T : ℝ} (hT : 1 ≤ T) (Q : σ → ℕ) [∀ α, NeZero (Q α)] (k : ℕ) :
    ∃ Q' : σ → ℕ, (∀ α, NeZero (Q' α)) ∧ (∀ α, (Q α : ℝ) * T ^ k ≤ Q' α) ∧
      ∀ α, Real.log (Q' α) ≤ Real.log (Q α) + k * Real.log T + 1 := by
  have h1 : ∀ α, (1 : ℝ) ≤ Q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  refine ⟨fun α => ⌈(Q α : ℝ) * T ^ k⌉₊, fun α => ⟨?_⟩, fun α =>
    (ExtendedRiemannHypothesis_1.IntegralEstimates_1.ceil_scale_log_bound (h1 α) hT k).1, fun α =>
    (ExtendedRiemannHypothesis_1.IntegralEstimates_1.ceil_scale_log_bound (h1 α) hT k).2⟩
  have := (ExtendedRiemannHypothesis_1.IntegralEstimates_1.ceil_scale_log_bound (h1 α) hT k).1
  have hp : (0 : ℝ) < ⌈(Q α : ℝ) * T ^ k⌉₊ :=
    lt_of_lt_of_le (mul_pos (by linarith [h1 α]) (by positivity)) this
  exact_mod_cast hp.ne'

private theorem residue_error_sum_le_fourth (hT : modular_divisibility_data_condition_1 sc) : 3 * neg_mul_error_bound sc 1 + 2 * neg_mul_error_bound sc 3 ≤ neg_mul_error_bound sc 4 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  unfold neg_mul_error_bound
  have h_loc_12645 : sc.T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 3)) :=
    Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h5 : (5 : ℝ) ≤ sc.T ^ (2 / 81 : ℝ) := by
    have hlo_156 : (5 : ℝ) ≤ ((10 : ℝ) ^ 5000) ^ (2 / 81 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      calc (5 : ℝ) ≤ 10 ^ (1 : ℝ) := by norm_num
        _ ≤ 10 ^ (((5000 : ℕ) : ℝ) * (2 / 81 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact hlo_156.trans (Real.rpow_le_rpow (by positivity) hT.1 (by norm_num))
  have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 4)) = sc.T ^ (2 / 81 : ℝ) * sc.T ^ (-((1 / 3 : ℝ) ^ 3)) := by
    rw [← Real.rpow_add adj_101]
    norm_num
  rw [hsplit]
  have hp : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 3)) := Real.rpow_nonneg adj_101.le _
  nlinarith

theorem modular_profile_approximation (hT : modular_divisibility_data_condition_1 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) {θ : ℝ≥0} (hθ : θ ≤ 1) (h_ne_zero_1249 : (sc.T)⁻¹ ≤ θ)
    (hp : ∀ α m μ, p α m μ ≤ 1) {q' : σ → ℕ} [∀ α, NeZero (q' α)]
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (h_mem_2319 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U)
    (y : Inv_100 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) (p α)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • p α)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => p α m μ - θ))))
    (hcell : ∀ α, ∃ ζ : ResidueCellEstimate w sc (q' α) (fun m μ => p α m μ - θ), ResidueMomentBounds ζ)
    (h : siegel_scale_bounds sc p y lo U δ) :
    siegel_scale_bounds sc (fun α m μ => min (p α m μ) θ) (square_corner_bounds_lift θ q' y) lo (U - 10 * Real.log sc.T)
      (δ + neg_mul_error_bound sc 4) := by
  intro Q _ hQq h_loc_16921 coordinate_relation_set
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_3903 : (1 : ℝ) ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le adj_101]
    have := Real.exp_one_lt_d9
    linarith [sc.hundred_le_thirtieth_power]
  have h_loc_21473 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hpos : ∀ (X : σ → ℕ) [∀ α, NeZero (X α)] (α : σ), (0 : ℝ) < X α := fun X _ α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have height_linear_forms_le : ∀ (X X' : σ → ℕ) (k : ℕ), (∀ α, (X α : ℝ) * sc.T ^ k ≤ X' α) → ∀ α, (X α : ℝ) ≤ X' α :=
    fun X X' k h α => le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ pol_110)) (h α)
  obtain ⟨Q₀, h_arg_12743, h_loc_20840, h_le_3217⟩ := exists_scaled_weights_with_log_bound pol_110 Q 4
  obtain ⟨Q₁, h_arg_3829, h_arg_459, h_arg_14013⟩ := exists_scaled_weights_with_log_bound pol_110 Q₀ 10
  obtain ⟨Q₂, h_arg_6614, h_arg_14307, h_arg_9362⟩ := exists_scaled_weights_with_log_bound pol_110 Q₁ 10
  have h_loc_1267 := height_linear_forms_le _ _ _ h_loc_20840
  have h_loc_11808 := height_linear_forms_le _ _ _ h_arg_459
  have h_loc_6233 := height_linear_forms_le _ _ _ h_arg_14307
  have h_le_4437 : ∀ α, Real.log (Q α) ≤ U - 10 * Real.log sc.T := fun α => (h_loc_16921 α).2
  have h_le_2859 : ∀ α, Real.log (Q₀ α) ≤ U := fun α => by
    push_cast at h_le_3217; linarith [h_le_3217 α, h_le_4437 α]
  have h_le_7035 : ∀ α, Real.log (Q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by
    push_cast at h_le_3217 h_arg_14013 h_arg_9362; linarith [h_le_3217 α, h_arg_14013 α, h_arg_9362 α, h_le_4437 α]
  have h_le_5618 : ∀ α, Real.log (Q₁ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos Q₁ α) (h_loc_6233 α)).trans (h_le_7035 α)
  have h_le_7566 : ∀ α, Real.log (Q₀ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos Q₀ α) (h_loc_11808 α)).trans (h_le_5618 α)
  have h_le_7031 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α =>
    (h_loc_16921 α).1.trans (Real.log_le_log (hpos Q α) (h_loc_1267 α))
  have h_le_5017 : ∀ α, lo ≤ Real.log (Q₁ α) := fun α =>
    (h_le_7031 α).trans (Real.log_le_log (hpos Q₀ α) (h_loc_11808 α))
  have h_le_7813 : ∀ α, lo ≤ Real.log (Q₂ α) := fun α =>
    (h_le_5017 α).trans (Real.log_le_log (hpos Q₁ α) (h_loc_6233 α))
  have h_loc_17997 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (hQq α).trans (h_loc_1267 α)
  have h_loc_14505 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₁ α := fun α => (h_loc_17997 α).trans (h_loc_11808 α)
  have h_loc_21360 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₂ α := fun α => (h_loc_14505 α).trans (h_loc_6233 α)
  have h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_le_4437 α]
  have h_le_32 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_le_7566 α]
  have h_le_3607 : ∀ α, Real.log (Q₁ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_le_5618 α]
  have h_le_3885 : ∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_le_7035 α]
  have ideal_rank_condition := hex Q hQq (fun α => ⟨(h_loc_16921 α).1, by linarith [h_le_4437 α]⟩)
  have E₀ := hex Q₀ h_loc_17997 (fun α => ⟨h_le_7031 α, h_le_7566 α⟩)
  have E₁ := hex Q₁ h_loc_14505 (fun α => ⟨h_le_5017 α, h_le_5618 α⟩)
  have E₂ := hex Q₂ h_loc_21360 (fun α => ⟨h_le_7813 α, h_le_7035 α⟩)
  let h_loc_14843 : ∀ α, w.InvariantPairApproximation sc (Q₀ α) (p α) := fun α => Classical.choice (E₀ α).1
  let h_loc_16315 : ∀ α, w.InvariantPairApproximation sc (Q₀ α) (fun m μ => min (p α m μ) θ) := fun α => Classical.choice (E₀ α).2.1
  choose ζ hζ using fun α => exists_residue_cell_with_moment_bounds hT (h_le_32 α) (h_loc_14843 α)
  choose h_arg_13010 h_loc_3135 using fun α => exists_residue_cell_with_moment_bounds hT (h_le_32 α) (h_loc_16315 α)
  choose h_arg_8863 h_arg_10171 using fun α => exists_residue_cell_with_moment_bounds hT (h_le_32 α) (Classical.choice (E₀ α).2.2.1)
  choose h_arg_11793 h_loc_11328 using fun α => exists_residue_cell_with_moment_bounds hT (h_loc_21966 α) (Classical.choice (ideal_rank_condition α).2.2.1)
  choose h_arg_10522 h_arg_5955 using fun α => exists_residue_cell_with_moment_bounds hT (h_le_32 α) (Classical.choice (E₀ α).2.2.2.1)
  choose h_arg_3883 h_arg_11413 using fun α => exists_residue_cell_with_moment_bounds hT (h_le_32 α) (Classical.choice (E₀ α).2.2.2.2.1)
  choose h_arg_11529 h_arg_12076 using fun α => exists_residue_cell_with_moment_bounds hT (h_le_32 α) (Classical.choice (E₀ α).2.2.2.2.2)
  have h_loc_19040 := uniform_weight_scale_estimate h_ne_zero_1249 hθ hT hσ ζ h_arg_13010 h_arg_11793 h_arg_8863 (fun α => (hζ α).2) (fun α => (h_loc_3135 α).2)
    (fun α => (h_loc_11328 α).2) (fun α => (h_arg_10171 α).2) h_arg_10522 h_arg_3883 h_arg_11529 (fun α => (h_arg_5955 α).2) (fun α => (h_arg_11413 α).2)
    (fun α => (h_arg_12076 α).2) h_loc_20840 h_arg_459 h_le_3607 (fun α => ⟨(E₁ α).1, (E₁ α).2.1, (E₁ α).2.2.1⟩)
    (fun α => ⟨(E₁ α).2.2.2.1, (E₁ α).2.2.2.2.1, (E₁ α).2.2.2.2.2⟩) Q₂ h_arg_14307 h_le_3885 (fun α => (E₂ α).2.1)
  have h_loc_1471 : (Inv_100.wei_100 fun α => (ζ α).toInv_100) = Inv_100.wei_100 fun α => (h_loc_14843 α).toEquivariantApproximation.toInv_100 := by
    congr 1; funext α; exact (hζ α).1
  have em : (Inv_100.wei_100 fun α => (h_arg_13010 α).toInv_100) = Inv_100.wei_100 fun α => (h_loc_16315 α).toEquivariantApproximation.toInv_100 := by
    congr 1; funext α; exact (h_loc_3135 α).1
  rw [h_loc_1471, em] at h_loc_19040
  have hST : ∑ α, Real.log (Q₀ α) ≤ sc.T := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_le_32 α
      _ = (Fintype.card σ : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right hσ (Real.rpow_nonneg adj_101.le _)
      _ = sc.T ^ (1 / 500 : ℝ) := by rw [← Real.rpow_add adj_101]; norm_num
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hτ1 : 2 * (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h_loc_11725 : (Fintype.card σ : ℝ) ≤ sc.T := hσ.trans h_loc_21473
    have combined_bound_eq : sc.T ≤ sc.T ^ 3 := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ 3 := pow_le_pow_right₀ pol_110 (by norm_num)
    have h4 : 2 * sc.T ≤ sc.T ^ 4 := by
      have : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
      rw [this]; nlinarith [sc.hundred_le_thirtieth_power]
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have h_loc_20828 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q α := fun α =>
    (hq α).trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ pol_110)) (hQq α))
  have h_loc_25215 : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) (Nat.cast_nonneg _)) (hQq α)
  have hJ₀ := h Q₀ h_loc_17997 (fun α => ⟨h_le_7031 α, h_le_2859 α⟩) h_loc_14843
  have hle := ExtendedRiemannHypothesis_1.ResidueMeasure_3.modular_family_log_bound_1 hT hσ h_le_32 h_loc_14843 y hST hτ1 hq h_loc_20828 θ hJ₀
  have h_loc_10168 := action_bound_of_square_error hle h_loc_19040
  have hb := ExtendedRiemannHypothesis_1.ModularMeasure_11.ultrascale_sqrt_bound hT (M := (Fintype.card σ : ℝ)) (by positivity) hσ (by positivity) le_rfl
    adj_101.le le_rfl
  have hA : 0 ≤ (Fintype.card σ : ℝ) * (70 * sc.e + 40 * exists_uniform_approximation_exponent (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by linarith [sc.ramification_index_pos])
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  have hB : 0 ≤ (Fintype.card σ : ℝ) * (50 * sc.e + 4 * exists_uniform_approximation_exponent (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by linarith [sc.ramification_index_pos])
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  have h₀ : Le combine_residue_families_1 (Inv_100.wei_100 fun α => (h_loc_16315 α).toEquivariantApproximation.toInv_100) (square_corner_bounds_lift θ q' y)
      ((δ + neg_mul_error_bound sc 1 + 2 * neg_mul_error_bound sc 3) * √(Fintype.card σ)) := family_le_mono h_loc_10168 (by nlinarith)
  have hd := ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.comparison_of_bijective_action hT hσ (square_corner_bounds_lift θ q' y) h_le_32 h_loc_16315 h₀ h_loc_25215 h_loc_20840 coordinate_relation_set
  refine family_le_mono hd ?_
  have := residue_error_sum_le_fourth hT
  have h_mem_1607 := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  nlinarith

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
