module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.PadicConditionZmodProduct_M05239
public import P.TruncatedPairEstimate_M93615
public import P.TruncatedApproximationBound_M27565
public import P.ResidueCellShiftBound_M89852
public import P.UltrascaleErrorBounds_M37316
public import P.TruncatedProfileComparison_M47971
public import P.BoundedFiltrationAddUniform_M46637
public import P.InvariantSiegelFamilyExt_M90428
import P.MatrixBoundsOfEntrywiseApprox_M59184

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ResidueClassMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

theorem padic_condition_add_val (q q' : ℕ) [NeZero q] [NeZero q'] :
    padic_coefficient_condition (fun p : ZMod q × ZMod q' => p.1 + ((p.2.val : ℕ) : ZMod q)) := by
  intro c
  let e : {p : ZMod q × ZMod q' // p.1 + ((p.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c - ((x.val : ℕ) : ZMod q), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, hp⟩
        subst hp
        exact Subtype.ext (Prod.ext (by simp) rfl)
      right_inv := fun x => rfl }
  rw [(Nat.card_congr e).trans Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem neg_mul_error_scale_bound {sc : RationalUltrascale} (hT : modular_divisibility_data_condition_1 sc) {dA d D' : ℝ} (h_le_1245 : dA ≤ 2 * neg_mul_error_bound sc 2) (has_matrix_derivative_at_ratio : 0 ≤ d)
    (h_ne_zero_9 : 0 ≤ D') (hD' : D' ≤ sc.T ^ (1 / 100 : ℝ))
    (hd : d ^ 2 ≤ sc.T ^ (1 / 100 : ℝ) * neg_mul_error_bound sc 2 +
      4 * neg_mul_error_bound sc 2 * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * neg_mul_error_bound sc 2) + 4 * neg_mul_error_bound sc 2 ^ 2) :
    dA + d ≤ neg_mul_error_bound sc 3 := by
  have adj_101 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_loc_18580 : 0 < sc.T := lt_of_lt_of_le (by positivity) adj_101
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) adj_101
  set u : ℝ := sc.T ^ (1 / 5400 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow pol_110 (by norm_num)
  have hu0 : 0 < u := by linarith
  have ten_101 : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 5400) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_18580.le]
    congr 1
    ring
  have hε : neg_mul_error_bound sc 2 = (u ^ 600)⁻¹ := by
    rw [← ten_101, ← Real.rpow_neg h_loc_18580.le]
    unfold neg_mul_error_bound
    norm_num
  have h_le_1798 : neg_mul_error_bound sc 3 = (u ^ 200)⁻¹ := by
    rw [← ten_101, ← Real.rpow_neg h_loc_18580.le]
    unfold neg_mul_error_bound
    norm_num
  have h_loc_18083 : sc.T ^ (1 / 100 : ℝ) = u ^ 54 := by
    rw [← ten_101]
    norm_num
  have h_loc_23 : sc.T = u ^ 5400 := by
    rw [← ten_101]
    norm_num
  have abv_100 : (6 : ℝ) ≤ u ^ 73 := by
    by_contra hlt
    push_neg at hlt
    have h1 : (u ^ 73) ^ 74 ≤ 6 ^ 74 := pow_le_pow_left₀ (by positivity) hlt.le 74
    have h2 : u ^ 5400 ≤ (u ^ 73) ^ 74 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hu1 (by norm_num)
    have h3 : (6 : ℝ) ^ 74 < 10 ^ 5000 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h_loc_10516 : sc.T < sc.T :=
      calc sc.T = u ^ 5400 := h_loc_23
        _ ≤ (u ^ 73) ^ 74 := h2
        _ ≤ 6 ^ 74 := h1
        _ < 10 ^ 5000 := h3
        _ ≤ sc.T := adj_101
    exact lt_irrefl _ h_loc_10516
  have h_le_1658 : 6 * (u ^ 273)⁻¹ ≤ neg_mul_error_bound sc 3 := by
    rw [h_le_1798, show u ^ 273 = u ^ 200 * u ^ 73 by ring, mul_inv]
    have ha : 0 < (u ^ 200)⁻¹ := by positivity
    have hb : u ^ 73 * (u ^ 73)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have analytic_polynomial_condition_of_special_linear : 0 < (u ^ 73)⁻¹ := by positivity
    have h_le_5256 : 6 * (u ^ 73)⁻¹ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right abv_100 analytic_polynomial_condition_of_special_linear.le]
    nlinarith [mul_le_mul_of_nonneg_left h_le_5256 ha.le]
  set ε := neg_mul_error_bound sc 2 with h_arg_3884
  set k : ℝ := (u ^ 273)⁻¹ with hk
  have matrix_comparison_of_local_data : 0 < k := by positivity
  have val_151 : k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have h_le_8683 : 1 ≤ u ^ 54 := one_le_pow₀ hu1
  have hs : sc.T ^ (1 / 100 : ℝ) * ε = k ^ 2 := by
    rw [h_loc_18083, hε, hk]
    field_simp
  have h_loc_24981 : ε * u ^ 54 = k ^ 2 := by rw [← hs, h_loc_18083, mul_comm]
  have h_le_8451 : ε ≤ k ^ 2 := by
    rw [← h_loc_24981]
    exact le_mul_of_one_le_right hε0 h_le_8683
  have valuation_condition_of_analytic_hypotheses : k ^ 2 ≤ 1 := by nlinarith
  have hsq : √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ε) ≤ 2 * u ^ 54 := by
    have analytic_norm_bound_eq : D' ^ 2 ≤ (u ^ 54) ^ 2 := pow_le_pow_left₀ h_ne_zero_9 (by rwa [h_loc_18083] at hD') 2
    calc √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ε) ≤ √((2 * u ^ 54) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [hs]
          nlinarith [mul_le_mul h_le_8683 h_le_8683 zero_le_one (by linarith)]
      _ = 2 * u ^ 54 := Real.sqrt_sq (by positivity)
  have h4 : 4 * ε * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ε) ≤ 8 * k ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * ε)
    nlinarith [this, h_loc_24981]
  have hε2 : ε ^ 2 ≤ k ^ 2 := by nlinarith
  have h_le_5486 : d ^ 2 ≤ (4 * k) ^ 2 := by
    have e1 : (4 * k) ^ 2 = 16 * k ^ 2 := by ring
    rw [e1]
    linarith [hd, h4, hε2, hs]
  have h_loc_19758 : d ≤ 4 * k := (pow_le_pow_iff_left₀ has_matrix_derivative_at_ratio (by positivity) two_ne_zero).mp h_le_5486
  have h_le_515 : k ^ 2 ≤ k := by nlinarith
  linarith

theorem separated_moduli_error_bound {sc : RationalUltrascale} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
    {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hθ : sc.T⁻¹ ≤ θ) (h_le_5931 : θ ≤ 1) (hT : modular_divisibility_data_condition_1 sc)
    (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_le_3885 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (MatrixParameterBounds : w.InvariantPairApproximation sc Q a) (coordinate_relation_set : w.InvariantPairApproximation sc Q fun m μ => min (a m μ) θ)
    (h_loc_6438 : w.InvariantPairApproximation sc Q fun m μ => a m μ - θ) (h_arg_12063 : w.InvariantPairApproximation sc Q ((1 / 2 : ℝ≥0) • a))
    (h_arg_976 : w.InvariantPairApproximation sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ)))
    (h_arg_11762 : w.InvariantPairApproximation sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => a m μ - θ)))
    (h_arg_9894 : w.InvariantPairApproximation sc Q₂ fun m μ => min (a m μ) θ)
    {ζ : ResidueCellEstimate w sc q a} {h_arg_13010 : ResidueCellEstimate w sc q fun m μ => min (a m μ) θ}
    {h_arg_11793 : ResidueCellEstimate w sc q' fun m μ => a m μ - θ} {h_arg_8863 : ResidueCellEstimate w sc q fun m μ => a m μ - θ}
    {h_arg_10522 : ResidueCellEstimate w sc q ((1 / 2 : ℝ≥0) • a)}
    {h_arg_3883 : ResidueCellEstimate w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ))}
    {h_arg_11529 : ResidueCellEstimate w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => a m μ - θ))}
    (hζ : ResidueMomentBounds ζ) (h_loc_3135 : ResidueMomentBounds h_arg_13010) (h_loc_11328 : ResidueMomentBounds h_arg_11793) (h_arg_10171 : ResidueMomentBounds h_arg_8863) (h_arg_5955 : ResidueMomentBounds h_arg_10522)
    (h_arg_11413 : ResidueMomentBounds h_arg_3883) (h_arg_12076 : ResidueMomentBounds h_arg_11529) {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'}
    (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o)) :
    dist (filtration_level_condition_bounded_filtration_map Z (mat_100 w.A.toNormalizedMeasureAction 2
        (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X' ⊞₂
          (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z ⊞₂ (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X'))) (h_arg_13010.Y Z) ≤
      neg_mul_error_bound sc 3 := by
  have hU : ∀ V : characteristic_locus → ZMod q × ZMod q', siegel_uniformization_1 V →
      siegel_uniformization_1 fun o => (V o).1 + (((V o).2.val : ℕ) : ZMod q) :=
    uniformization_comp_1 (padic_condition_add_val q q')
  have hF : ∀ V : characteristic_locus → ZMod q × ZMod q', siegel_uniformization_1 V → siegel_uniformization_1 fun o => (V o).1 :=
    uniformization_comp_1 fst_satisfies_prime_condition
  have hS : ∀ V : characteristic_locus → ZMod q × ZMod q', siegel_uniformization_1 V → siegel_uniformization_1 fun o => (V o).2 :=
    uniformization_comp_1 snd_projection_condition
  let sh : ZMod q × ZMod q' → ZMod q := fun p => p.1 + ((p.2.val : ℕ) : ZMod q)
  let y₀ : Inv_100 w (ZMod q × ZMod q') := square_corner_bounds_map θ Prod.snd (ζ.toInv_100.exi_108 sh hU)
  let y₁ : Inv_100 w (ZMod q × ZMod q') := square_corner_bounds_map θ Prod.snd (h_arg_13010.toInv_100.exi_108 sh hU)
  let y₂ : Inv_100 w (ZMod q × ZMod q') := h_arg_8863.toInv_100.exi_108 sh hU
  let h_loc_5272 : Inv_100 w (ZMod q × ZMod q') := square_corner_bounds_map θ Prod.snd (h_arg_13010.toInv_100.exi_108 Prod.fst hF)
  let y₂' : Inv_100 w (ZMod q × ZMod q') := h_arg_11793.toInv_100.exi_108 Prod.snd hS
  have hsum : SquareCornerBounds y₀ (add y₁ y₂) (2 * neg_mul_error_bound sc 2) := fun W hW =>
    ModularMeasure_6.truncated_pair_estimate (Z := fun o => (W o).1) (X' := fun o => (W o).2) hT hQ h_loc_21966 hq MatrixParameterBounds coordinate_relation_set h_loc_6438 h_arg_12063
      h_arg_976 h_arg_11762 hζ h_loc_3135 h_arg_10171 h_arg_5955 h_arg_11413 h_arg_12076 hW
  have hg₁ : SquareCornerBounds (exists_annihilator_mod_principal 1 Prod.fst Prod.snd y₁) h_loc_5272 (neg_mul_error_bound sc 2) := fun W hW =>
    ModularMeasure_6.truncated_approximation_bound (Z := fun o => (W o).1) (X' := fun o => (W o).2) h_le_5931 hT hQ h_loc_21966 hq coordinate_relation_set hQ₂
      h_le_3885 h_arg_9894 h_loc_3135 hW
  have hg₂ : SquareCornerBounds (exists_annihilator_mod_principal 1 Prod.fst Prod.snd y₂) y₂' (neg_mul_error_bound sc 2) := fun W hW =>
    ModularMeasure_6.residue_cell_shift_bound (Z := fun o => (W o).1) (X' := fun o => (W o).2) hT hQ h_loc_21966 hq h_loc_6438 h_arg_10171 h_loc_11328 hW
  have hd : dist (y₁.Y fun o => (Z o, X' o)) (y₂.Y fun o => (Z o, X' o)) ^ 2 ≤
      dist (h_loc_5272.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ^ 2 +
        sc.T ^ (1 / 100 : ℝ) * neg_mul_error_bound sc 2 :=
    ModularMeasure_6.pair_approximation_truncate hθ h_le_5931 hT hQ h_loc_21966 hq MatrixParameterBounds coordinate_relation_set h_loc_6438 h_arg_12063 hQ₂ h_le_3885 h_arg_9894 h_loc_3135 h_arg_10171 h_loc_11328 h_arg_5955 h_loc_11117
  have log_height_le_of_size_bound : dist (h_loc_5272.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ≤ sc.T ^ (1 / 100 : ℝ) :=
    ModularMeasure_6.truncated_profile_comparison h_le_5931 hT hQ h_loc_21966 hq coordinate_relation_set h_loc_6438 h_loc_3135 h_loc_11328 h_loc_11117
  have h_loc_13634 : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have h_loc_20242 : 0 ≤ neg_mul_error_bound sc 2 := Real.rpow_nonneg h_loc_13634 _
  have hs0 : 0 ≤ sc.T ^ (1 / 100 : ℝ) * neg_mul_error_bound sc 2 := mul_nonneg (Real.rpow_nonneg h_loc_13634 _) h_loc_20242
  have hmid := FiniteResidueMeasure_2.square_corner_comparison_1 h_loc_20242 hs0 hg₁ hg₂ h_loc_11117 hd
  have hA := SquareCornerBounds.exists_annihilator_mod_principal 2 Prod.fst Prod.snd hsum _ h_loc_11117
  have h_loc_12400 : filtration_level_condition_bounded_filtration_map Z ((add h_loc_5272 y₂').Y fun o => (Z o, X' o)) = h_arg_13010.Y Z :=
    ModularMeasure_6.bounded_filtration_add_uniform (θ := θ) h_arg_13010 h_arg_11793 h_loc_11117
  have hnum := neg_mul_error_scale_bound hT hA dist_nonneg dist_nonneg log_height_le_of_size_bound hmid
  have hlip := ModularMeasure_3.dist_filtration_map_le_1 Z ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd y₀).Y fun o => (Z o, X' o))
    ((add h_loc_5272 y₂').Y fun o => (Z o, X' o))
  rw [h_loc_12400] at hlip
  exact hlip.trans ((dist_triangle _ _ _).trans hnum)

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ResidueClassMeasure

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem uniform_weight_scale_estimate : ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, (sc.T)⁻¹ ≤ θ → θ ≤ 1 → modular_divisibility_data_condition_1 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ζ : ∀ α, ResidueCellEstimate w sc (q α) (a α)) (h_arg_13010 : ∀ α, ResidueCellEstimate w sc (q α) fun m μ => min (a α m μ) θ)
      (h_arg_11793 : ∀ α, ResidueCellEstimate w sc (q' α) fun m μ => a α m μ - θ)
      (h_arg_8863 : ∀ α, ResidueCellEstimate w sc (q α) fun m μ => a α m μ - θ),
    (∀ α, ResidueMomentBounds (ζ α)) → (∀ α, ResidueMomentBounds (h_arg_13010 α)) → (∀ α, ResidueMomentBounds (h_arg_11793 α)) → (∀ α, ResidueMomentBounds (h_arg_8863 α)) →
    ∀ (h_arg_10522 : ∀ α, ResidueCellEstimate w sc (q α) ((1 / 2 : ℝ≥0) • a α))
      (h_arg_3883 : ∀ α, ResidueCellEstimate w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ)))
      (h_arg_11529 : ∀ α, ResidueCellEstimate w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ))),
    (∀ α, ResidueMomentBounds (h_arg_10522 α)) → (∀ α, ResidueMomentBounds (h_arg_3883 α)) → (∀ α, ResidueMomentBounds (h_arg_11529 α)) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) (a α)) ∧ Nonempty (w.InvariantPairApproximation sc (Q α) fun m μ => min (a α m μ) θ) ∧
      Nonempty (w.InvariantPairApproximation sc (Q α) fun m μ => a α m μ - θ)) →
    (∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • a α)) ∧
      Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ))) ∧
      Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ)))) →
    ∀ (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)], (∀ α, (Q α : ℝ) * sc.T ^ 10 ≤ Q₂ α) →
    (∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ)) → (∀ α, Nonempty (w.InvariantPairApproximation sc (Q₂ α) fun m μ => min (a α m μ) θ)) →
    SquareCornerBounds (square_corner_bounds_lift θ q' (Inv_100.wei_100 fun α => (ζ α).toInv_100)) (Inv_100.wei_100 fun α => (h_arg_13010 α).toInv_100)
      (neg_mul_error_bound sc 3 * √(Fintype.card σ)) := by
  intro w sc σ _ _ q q' Q _ _ _ a θ hθ h_le_5931 hT _ ζ h_arg_13010 h_arg_11793 h_arg_8863 hζ h_loc_3135 h_loc_11328 h_arg_10171 h_arg_10522 h_arg_3883 h_arg_11529 h_arg_5955 h_arg_11413 h_arg_12076
    hq hQ h_loc_21966 blo_104 h_loc_10177 Q₂ _ hQ₂ h_le_3885 h_arg_10065
  have h_le_2131 : 0 ≤ neg_mul_error_bound sc 3 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have h_loc_3471 : SquareCornerBounds (square_corner_bounds_lift θ q' (Inv_100.wei_100 fun α => (ζ α).toInv_100)) (Inv_100.wei_100 fun α => (h_arg_13010 α).toInv_100)
      (√(∑ _α : σ, neg_mul_error_bound sc 3 ^ 2)) := by
    refine ModularMeasure_6.joint_uniformization_distance_bound θ (e := fun _ => neg_mul_error_bound sc 3) (fun _ => h_le_2131) (fun α Z X' h_loc_11117 => ?_)
    obtain ⟨MatrixParameterBounds, coordinate_relation_set, h_loc_6438⟩ := blo_104 α
    obtain ⟨h_arg_12063, h_arg_976, h_arg_11762⟩ := h_loc_10177 α
    exact ResidueClassMeasure.separated_moduli_error_bound hθ h_le_5931 hT (hq α) (hQ α) (h_loc_21966 α) (hQ₂ α) (h_le_3885 α) MatrixParameterBounds.some coordinate_relation_set.some h_loc_6438.some
      h_arg_12063.some h_arg_976.some h_arg_11762.some (h_arg_10065 α).some (hζ α) (h_loc_3135 α) (h_loc_11328 α) (h_arg_10171 α) (h_arg_5955 α) (h_arg_11413 α)
      (h_arg_12076 α) h_loc_11117
  intro X hX
  refine (h_loc_3471 X hX).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq h_le_2131]
  ring

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
