module

public import P.SiegelScaleBounds_M04396
public import P.SquareCornerBounds_M08298
import P.SiegelUniformizationFstOfProd_M67785
import P.ExistsResidueCellWithMomentBounds_M18009
import P.TranslatedFiberTransform_M50375
import P.WeightedProductMap_M63307
import P.CombineResiduesInjectiveLeft_M74597
import P.WeightedProductSumType_M31377
import P.CombineResidueCoordinatesBijective_M65315
import P.PeriodQuadraticLatticeBound_M25089

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ResidueMeasure_15

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}

theorem combine_mul_errors (hT : modular_divisibility_data_condition_1 sc) : 4 * neg_mul_error_bound sc 1 + 2 * neg_mul_error_bound sc 3 ≤ neg_mul_error_bound sc 4 := by
  have adj_101 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_loc_18580 : 0 < sc.T := lt_of_lt_of_le (by positivity) adj_101
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) adj_101
  set u : ℝ := sc.T ^ (1 / 81 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow pol_110 (by norm_num)
  have ten_101 : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 81) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_18580.le]
    congr 1
    ring
  have e1 : neg_mul_error_bound sc 1 = (u ^ 27)⁻¹ := by
    rw [← ten_101, ← Real.rpow_neg h_loc_18580.le]
    unfold neg_mul_error_bound
    norm_num
  have spe_100 : neg_mul_error_bound sc 3 = (u ^ 3)⁻¹ := by
    rw [← ten_101, ← Real.rpow_neg h_loc_18580.le]
    unfold neg_mul_error_bound
    norm_num
  have finite_prime_condition_of_max_valuation_diff : neg_mul_error_bound sc 4 = (u ^ 1)⁻¹ := by
    rw [← ten_101, ← Real.rpow_neg h_loc_18580.le]
    unfold neg_mul_error_bound
    norm_num
  have h_loc_23 : sc.T = u ^ 81 := by
    rw [← ten_101]
    norm_num
  have hu3 : 3 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h1 : u ^ 81 ≤ 3 ^ 81 := pow_le_pow_left₀ (by linarith) hlt.le 81
    have h3 : (3 : ℝ) ^ 81 < 10 ^ 5000 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h_loc_10516 : sc.T < sc.T :=
      calc sc.T = u ^ 81 := h_loc_23
        _ ≤ 3 ^ 81 := h1
        _ < 10 ^ 5000 := h3
        _ ≤ sc.T := adj_101
    exact lt_irrefl _ h_loc_10516
  rw [e1, spe_100, finite_prime_condition_of_max_valuation_diff, ← inv_pow, ← inv_pow, ← inv_pow]
  set v : ℝ := u⁻¹ with wed_100
  have height_cons_one_le_sum : 0 ≤ v := by positivity
  have h_le_6051 : v ≤ 1 / 3 := by
    rw [wed_100]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have hv1 : v ≤ 1 := by linarith
  have h_loc_8971 : v ^ 27 ≤ v ^ 3 := pow_le_pow_of_le_one height_cons_one_le_sum hv1 (by norm_num)
  have polynomial_span_condition_holds : v ^ 2 ≤ 1 / 9 := by nlinarith
  have h_le_7002 : v ^ 3 ≤ v / 9 := by
    have := mul_le_mul_of_nonneg_right polynomial_span_condition_holds height_cons_one_le_sum
    rw [pow_succ]
    linarith
  rw [pow_one]
  linarith

theorem negative_power_error_bound (hT : modular_divisibility_data_condition_1 sc) {δ : ℝ}
    (h0 : 0 ≤ (δ + (neg_mul_error_bound sc 1 + 2 * neg_mul_error_bound sc 3)) / √2 + 2 * neg_mul_error_bound sc 1) :
    (δ + (neg_mul_error_bound sc 1 + 2 * neg_mul_error_bound sc 3)) / √2 + 2 * neg_mul_error_bound sc 1 ≤ δ + neg_mul_error_bound sc 4 := by
  have hk := combine_mul_errors hT
  have det_eq_weight_two_minor : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have hs1 : 1 ≤ √2 := by nlinarith
  have h_loc_3816 : √2 ≤ 3 / 2 := by nlinarith
  set x : ℝ := δ + (neg_mul_error_bound sc 1 + 2 * neg_mul_error_bound sc 3) with hx
  set z : ℝ := x / √2 with hz
  have hxz : x = z * √2 := by rw [hz]; field_simp
  have h_le_1280 : -(2 * neg_mul_error_bound sc 1) ≤ z := by linarith
  have hm : -(2 * neg_mul_error_bound sc 1) * (√2 - 1) ≤ z * (√2 - 1) := mul_le_mul_of_nonneg_right h_le_1280 (by linarith)
  have he1 : 0 ≤ neg_mul_error_bound sc 1 := by
    unfold neg_mul_error_bound
    exact Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hm' : -(neg_mul_error_bound sc 1) ≤ -(2 * neg_mul_error_bound sc 1) * (√2 - 1) := by nlinarith
  have hδ : δ = z * √2 - (neg_mul_error_bound sc 1 + 2 * neg_mul_error_bound sc 3) := by linarith
  rw [hδ]
  nlinarith

instance ne_zero_sum_elim_1 {σ : Type} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (s : σ ⊕ σ) :
    NeZero (Sum.elim q q' s) := by
  cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

theorem small_card_modulus_comparison {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0} (hT : modular_divisibility_data_condition_1 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hθ : θ ≤ 1) (h_ne_zero_1249 : (sc.T)⁻¹ ≤ θ) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (h_mem_2319 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) (y : Inv_100 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) (p α)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • p α)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => p α m μ - θ))))
    (h : siegel_scale_bounds sc p y lo U δ) :
    siegel_scale_bounds sc (Sum.elim (fun α m μ => min (p α m μ) θ) fun α m μ => p α m μ - θ)
      (exi_108 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (PrimeLocalAnalysis.uniform_fibers_of_equiv _)
        (global_bound_of_projective_image θ (square_corner_bounds_map θ Prod.fst (exists_annihilator_mod_principal 2 Prod.fst Prod.snd (extend_product_family θ q' y))))) lo
      (U - 10 * Real.log sc.T) (δ + neg_mul_error_bound sc 4) := by
  intro NoetherianSetSystem _ h_loc_18107 h_arg_14800 J
  classical
  have adj_101 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) adj_101
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have hUT : U ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have integral_base_eq : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ pol_110
  have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
  have h_le_7523 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ pol_110 (by norm_num)
  have h_loc_4200 : 0 ≤ neg_mul_error_bound sc 3 := Real.rpow_nonneg (le_trans (by positivity) adj_101) _
  obtain ⟨K, hK0, h_le_363, h_le_8329⟩ := ResidueScaleBounds.period_quadratic_lattice_bound hT
  obtain ⟨Q₀, Q', h_ne_zero_814, h_loc_24509, hM⟩ := ResidueScaleBounds.log_modulus_family_estimate hT hq h_mem_2319 NoetherianSetSystem h_loc_18107 h_arg_14800
  haveI : ∀ α, NeZero (Q₀ α) := fun α => ⟨(h_ne_zero_814 α).ne'⟩
  haveI : ∀ α, NeZero (Q' α) := fun α => ⟨(h_loc_24509 α).ne'⟩
  haveI : ∀ α, NeZero (Q₀ α * K) := fun α => ⟨(Nat.mul_pos (h_ne_zero_814 α) hK0).ne'⟩
  haveI : ∀ α, NeZero (Q₀ α * K * K) := fun α => ⟨(Nat.mul_pos (Nat.mul_pos (h_ne_zero_814 α) hK0) hK0).ne'⟩
  have hlm : ∀ a b : ℕ, 0 < a → 0 < b → Real.log ((a * b : ℕ) : ℝ) = Real.log a + Real.log b :=
    fun a b ha hb => by
      push_cast
      exact Real.log_mul (Nat.cast_pos.mpr ha).ne' (Nat.cast_pos.mpr hb).ne'
  have hK1 : (1 : ℝ) ≤ K := le_trans h_ne_zero_1243 h_le_363
  have h_loc_4966 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have h_le_32 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hM α).2.2.1.trans hUT
  have h_loc_8864 : ∀ α, Real.log (Q' α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hM α).2.2.2.2.2.1.trans hUT
  have hlc : ∀ α, Real.log ((Q₀ α * K : ℕ) : ℝ) = Real.log (Q₀ α) + Real.log K := fun α => hlm _ _ (h_ne_zero_814 α) hK0
  have h_loc_15248 : ∀ α, Real.log ((Q₀ α * K * K : ℕ) : ℝ) = Real.log (Q₀ α) + Real.log K + Real.log K := fun α => by
    rw [hlm _ _ (Nat.mul_pos (h_ne_zero_814 α) hK0) hK0, hlc]
  have h_loc_14028 : ∀ α, Real.log ((Q₀ α * K : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    rw [hlc]
    linarith [(hM α).2.2.1]
  have h_le_3885 : ∀ α, Real.log ((Q₀ α * K * K : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    rw [h_loc_15248]
    linarith [(hM α).2.2.1]
  have h_loc_20784 : ∀ α, (Q₀ α : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K : ℕ) : ℝ) := fun α => by
    push_cast
    exact mul_le_mul_of_nonneg_left h_le_363 (Nat.cast_nonneg _)
  have h_loc_12493 : ∀ α, ((Q₀ α * K : ℕ) : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K * K : ℕ) : ℝ) := fun α => by
    push_cast
    exact mul_le_mul_of_nonneg_left h_le_363 (by positivity)
  have h_loc_15139 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K : ℕ) : ℝ) := fun α =>
    (hM α).1.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_1243) (h_loc_20784 α))
  have h_loc_21360 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K * K : ℕ) : ℝ) := fun α =>
    (h_loc_15139 α).trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_1243) (h_loc_12493 α))
  have h_loc_19134 := hex Q₀ (fun α => (hM α).1) (fun α => ⟨(hM α).2.1, by linarith [(hM α).2.2.1]⟩)
  have h_loc_21128 := hex Q' (fun α => (hM α).2.2.2.1) (fun α => ⟨(hM α).2.2.2.2.1, by linarith [(hM α).2.2.2.2.2.1]⟩)
  have h_loc_17993 := hex (fun α => Q₀ α * K) h_loc_15139 (fun α => ⟨by rw [hlc]; linarith [(hM α).2.1],
    by rw [hlc]; linarith [(hM α).2.2.1]⟩)
  have h_loc_4230 := hex (fun α => Q₀ α * K * K) h_loc_21360 (fun α => ⟨by rw [h_loc_15248]; linarith [(hM α).2.1],
    by rw [h_loc_15248]; linarith [(hM α).2.2.1]⟩)
  choose ζ h_loc_16819 hζ using fun α => exists_residue_cell_with_moment_bounds hT (h_le_32 α) (h_loc_19134 α).1.some
  choose h_arg_13010 h_arg_4638 h_loc_3135 using fun α => exists_residue_cell_with_moment_bounds hT (h_le_32 α) (h_loc_19134 α).2.1.some
  choose h_arg_11793 h_arg_8681 h_loc_11328 using fun α => exists_residue_cell_with_moment_bounds hT (h_loc_8864 α) (h_loc_21128 α).2.2.1.some
  choose h_arg_8863 _ h_arg_10171 using fun α => exists_residue_cell_with_moment_bounds hT (h_le_32 α) (h_loc_19134 α).2.2.1.some
  choose h_arg_10522 _ h_arg_5955 using fun α => exists_residue_cell_with_moment_bounds hT (h_le_32 α) (h_loc_19134 α).2.2.2.1.some
  choose h_arg_3883 _ h_arg_11413 using fun α => exists_residue_cell_with_moment_bounds hT (h_le_32 α) (h_loc_19134 α).2.2.2.2.1.some
  choose h_arg_11529 _ h_arg_12076 using fun α => exists_residue_cell_with_moment_bounds hT (h_le_32 α) (h_loc_19134 α).2.2.2.2.2.some
  have h1 := h Q₀ (fun α => (hM α).1) (fun α => ⟨(hM α).2.1, (hM α).2.2.1⟩) fun α => (h_loc_19134 α).1.some
  have h_loc_19535 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α := fun α =>
    (hq α).trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_1243).trans (hM α).2.2.2.1)
  have h2 := ModularAverages.residue_modulus_comparison hT hσ h_le_32 hq h_loc_19535 θ (fun α => (h_loc_19134 α).1.some) y h1
  have h3 : SquareCornerBounds (global_bound_of_projective_image θ (square_corner_bounds_map θ Prod.fst (exists_annihilator_mod_principal 2 Prod.fst Prod.snd
      (extend_product_family θ Q' (Inv_100.wei_100 fun α => (ζ α).toInv_100)))))
      (Inv_100.box (Inv_100.wei_100 fun α => (h_arg_13010 α).toInv_100) (Inv_100.wei_100 fun α => (h_arg_11793 α).toInv_100)) (√(∑ _α : σ, neg_mul_error_bound sc 3 ^ 2)) :=
    ModularAverages.uniform_residue_distance_bound_1 θ (e := fun _ => neg_mul_error_bound sc 3) (fun _ => h_loc_4200) fun α Z X' h_loc_11117 =>
      ModularAverages.two_moduli_scale_comparison h_ne_zero_1249 hθ hT (h_loc_20784 α) (h_loc_14028 α) (hM α).2.2.2.2.2.2.1 (h_loc_17993 α).1.some
        (h_loc_17993 α).2.1.some (h_loc_17993 α).2.2.1.some (h_loc_17993 α).2.2.2.1.some (h_loc_17993 α).2.2.2.2.1.some
        (h_loc_17993 α).2.2.2.2.2.some (h_loc_12493 α) (h_le_3885 α) (h_loc_4230 α).2.1.some (hζ α) (h_loc_3135 α) (h_loc_11328 α) (h_arg_10171 α)
        (h_arg_5955 α) (h_arg_11413 α) (h_arg_12076 α) h_loc_11117
  simp only [h_loc_16819, h_arg_4638, h_arg_8681] at h3
  have h4 := action_bound_of_square_error h2 h3
  let GradedVanishingFiltration : ∀ s : σ ⊕ σ, w.InvariantPairApproximation sc (Sum.elim Q₀ Q' s)
      (Sum.elim (fun α m μ => min (p α m μ) θ) (fun α m μ => p α m μ - θ) s) := fun s =>
    match s with
    | .inl α => (h_loc_19134 α).2.1.some
    | .inr α => (h_loc_21128 α).2.2.1.some
  have h5 := ModularAverages.combine_invariant_residue_families (Q := Sum.elim Q₀ Q') (fun s => (GradedVanishingFiltration s).toEquivariantApproximation.toInv_100)
    (global_bound_of_projective_image θ (square_corner_bounds_map θ Prod.fst (exists_annihilator_mod_principal 2 Prod.fst Prod.snd (extend_product_family θ q' y)))) h4
  have hsum : √(∑ _α : σ, neg_mul_error_bound sc 3 ^ 2) = neg_mul_error_bound sc 3 * √(Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq h_loc_4200, mul_comm]
  have hcard : (Fintype.card (σ ⊕ σ) : ℝ) = 2 * Fintype.card σ := by
    rw [Fintype.card_sum]
    push_cast
    ring
  set h_loc_4260 : ℝ := (δ + (neg_mul_error_bound sc 1 + 2 * neg_mul_error_bound sc 3)) / √2 with h_arg_10197
  have hB : δ * √(Fintype.card σ) + neg_mul_error_bound sc 1 * √(Fintype.card σ) + 2 * √(∑ _α : σ, neg_mul_error_bound sc 3 ^ 2) =
      h_loc_4260 * √(Fintype.card (σ ⊕ σ)) := by
    rw [hsum, hcard, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), h_arg_10197]
    have : √2 ≠ 0 := by positivity
    field_simp
    ring
  have abv_100 := family_le_mono h5 (le_of_eq hB)
  have hσ2 : (Fintype.card (σ ⊕ σ) : ℝ) ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by rw [hcard]; linarith
  have h_loc_1001 : ∀ s, Real.log ((Sum.elim Q₀ Q' s : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun s => by
    cases s with
    | inl α => exact h_le_32 α
    | inr α => exact h_loc_8864 α
  have h_loc_9458 : ∀ s, ((Sum.elim q q' s : ℕ) : ℝ) * sc.T ^ 4 ≤ NoetherianSetSystem s := fun s =>
    (mul_le_mul_of_nonneg_left h_le_7523 (Nat.cast_nonneg _)).trans (h_loc_18107 s)
  have h_loc_9860 : ∀ s, (NoetherianSetSystem s : ℝ) * sc.T ^ 4 ≤ ((Sum.elim Q₀ Q' s : ℕ) : ℝ) := fun s => by
    cases s with
    | inl α => exact (hM α).2.2.2.2.2.2.2.1
    | inr α => exact (hM α).2.2.2.2.2.2.2.2
  have h7 := ModularAverage.log_modulus_scale_bound hT hσ2 _ h_loc_1001 GradedVanishingFiltration abv_100 h_loc_9458 h_loc_9860 J
  refine ⟨h7.1, fun A X h_le_5470 => ?_⟩
  have d := h7.2 A X h_le_5470
  have d0 := dist_nonneg.trans d
  rcases (Real.sqrt_nonneg (Fintype.card (σ ⊕ σ) : ℝ)).eq_or_lt with hz | hpos
  · rw [← hz, mul_zero] at d ⊢
    exact d
  · have hnn : 0 ≤ h_loc_4260 + 2 * neg_mul_error_bound sc 1 := (mul_nonneg_iff_of_pos_right hpos).mp d0
    exact d.trans (mul_le_mul_of_nonneg_right (negative_power_error_bound hT hnn) hpos.le)

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ResidueMeasure_15
