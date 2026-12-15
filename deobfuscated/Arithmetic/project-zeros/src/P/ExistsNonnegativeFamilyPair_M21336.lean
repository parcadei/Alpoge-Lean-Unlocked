module
public import P.SumEqZeroOfMomentsEqZero_M24467
public import P.LocalExponentSumSubCorrection_M52190
public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.IndependentFactorEstimate_M13521
public import P.InvariantSiegelFamilyExt_M90428
public import P.ResidueDerivationData_M23050
public import P.SmulNonnegativeFamily_M74013
public import P.WeightSequenceBounds_M70123
public import P.LogBoundsOfExpWindow_M60717
public import P.ResidueDerivationTransfer_M99765
public import P.FamilyBoundAdd_M21819
public import P.ResidueMomentComparison_M33119
public import P.BilinearFormAddBounded_M88437
public import P.FamilyBoundAdd_M35791
public import P.ExistsLargeScaleNat_M10201
public import P.BilinearFormLeOfSmul_M20915
public import P.ResidueDifferenceCoefficientCondition_M75791
import P.MatrixFamilyPairingComm_M10674


@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section


namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

open ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueClassMeasure

theorem exists_nonnegative_family_pair (homogeneous_pred : lam ≤ 1) (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc)
    (h_loc_2028 : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hst : com_125.nonnegative_function_family_bound sc.n p ∧ com_125.nonnegative_function_family_bound sc.n g ∧ com_125.nonnegative_function_family_bound sc.n g' ∧ com_125.nonnegative_function_family_bound sc.n top)
    (h_loc_18428 : transfer_invariant_valuation_predicate.is_ball_bound p ∧ transfer_invariant_valuation_predicate.is_ball_bound g ∧ transfer_invariant_valuation_predicate.is_ball_bound g' ∧ transfer_invariant_valuation_predicate.is_ball_bound top)
    (hg : ∀ j μ, g j μ = 0 ∨ g j μ = 1) (hg' : ∀ j μ, g' j μ = 0 ∨ g' j μ = 1)
    (h_loc_16183 : ∀ j μ, top j μ = 0 ∨ top j μ = 1)
    (hgg' : ∀ j μ, g j μ ≤ g' j μ) (hp : ∀ j μ, p j μ ≤ lam) (h_loc_17156 : ∀ j μ, g' j μ ≠ 0 → p j μ = lam)
    (htop : ∀ j μ, p j μ + (1 - lam) * g' j μ ≤ top j μ)
    (hsup : ∀ (a : ℕ → ℝ → ℝ≥0), com_125.nonnegative_function_family_bound sc.n a → transfer_invariant_valuation_predicate.is_ball_bound a → (∀ j μ, a j μ ≤ top j μ) →
      (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.InvariantPairApproximation sc Q a)) ∧
      (∃ ζ : ResidueCellEstimate w sc q a, prime_power_residue_family_condition.ResidueMomentBounds ζ) ∧ (∃ ζ : ResidueCellEstimate w sc q' a, prime_power_residue_family_condition.ResidueMomentBounds ζ))
    (hlo_172 : (q' : ℝ) * sc.T ^ 10 ≤ q) (h_loc_17165 : Real.log q ≤ sc.T ^ (1 / 2000 : ℝ))
    {ζ₁ : ResidueCellEstimate w sc q (p + (1 - lam) • g')} {ζ₂ : ResidueCellEstimate w sc q' g} {ζ : ResidueCellEstimate w sc q (p + (1 - lam) • g)}
    (hζ₁ : prime_power_residue_family_condition.ResidueMomentBounds ζ₁) (hζ₂ : prime_power_residue_family_condition.ResidueMomentBounds ζ₂) (hζ : prime_power_residue_family_condition.ResidueMomentBounds ζ)
    {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o)) :
    dist (filtration_level_condition_bounded_filtration_map Z ((ζ₁.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂
      lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X')) (ζ.Y Z) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  have H : ResidueClassMeasures.ResidueDerivationData w sc transfer_invariant_valuation_predicate q q' p g g' top lam :=
    ⟨homogeneous_pred, hT, h_loc_2028, hst, h_loc_18428, hg, hg', h_loc_16183, hgg', hp, h_loc_17156, htop, hsup, hlo_172, h_loc_17165⟩
  obtain ⟨⟨h_loc_22486, h_loc_16132⟩, ⟨h_arg_4290, h_loc_2999⟩, ⟨h_loc_1150, h_arg_6199⟩, ⟨h_arg_12674, h_arg_2282⟩, ⟨h_arg_10995, h_arg_464⟩⟩ := ResidueClassMeasures.exists_residue_moment H
  have hU : ∀ V : characteristic_locus → ZMod q × ZMod q', siegel_uniformization_1 V →
      siegel_uniformization_1 fun o => (V o).1 - (((V o).2.val : ℕ) : ZMod q) :=
    uniformization_comp_1 (residue_difference_coefficient_condition q q')
  have hF : ∀ V : characteristic_locus → ZMod q × ZMod q', siegel_uniformization_1 V → siegel_uniformization_1 fun o => (V o).1 :=
    uniformization_comp_1 fst_satisfies_prime_condition
  have hS : ∀ V : characteristic_locus → ZMod q × ZMod q', siegel_uniformization_1 V → siegel_uniformization_1 fun o => (V o).2 :=
    uniformization_comp_1 snd_projection_condition
  let sh : ZMod q × ZMod q' → ZMod q := fun a => a.1 - ((a.2.val : ℕ) : ZMod q)
  let y₀ : Inv_100 w (ZMod q × ZMod q') :=
    square_corner_bounds_map lam Prod.snd (add (ζ₁.toInv_100.exi_108 sh hU) ((ζ₂.toInv_100.exi_108 Prod.snd hS).smul (1 - lam)))
  let y₁ : Inv_100 w (ZMod q × ZMod q') := square_corner_bounds_map lam Prod.snd (h_loc_22486.toInv_100.exi_108 sh hU)
  let y₂ : Inv_100 w (ZMod q × ZMod q') := add (h_arg_4290.toInv_100.exi_108 sh hU) (h_loc_1150.toInv_100.exi_108 Prod.snd hS)
  let h_loc_5272 : Inv_100 w (ZMod q × ZMod q') := square_corner_bounds_map lam Prod.snd (h_loc_22486.toInv_100.exi_108 Prod.fst hF)
  let y₂' : Inv_100 w (ZMod q × ZMod q') := add (h_arg_12674.toInv_100.exi_108 Prod.snd hS) (h_arg_10995.toInv_100.exi_108 Prod.fst hF)
  have hsum : SquareCornerBounds y₀ (add y₁ y₂) (3 * prime_power_residue_family_condition.neg_mul_error_bound sc 2) := fun W hW =>
    ResidueClassMeasures.residue_cell_comparison_1 (Z := fun o => (W o).1) (X' := fun o => (W o).2) H hζ₁ hζ₂ h_loc_16132 h_loc_2999 h_arg_6199 hW
  have hg₁ : SquareCornerBounds (exists_annihilator_mod_principal 2 Prod.fst Prod.snd y₁) h_loc_5272 (prime_power_residue_family_condition.neg_mul_error_bound sc 2) := fun W hW =>
    ResidueClassMeasures.joint_uniformization_dist_bound (Z := fun o => (W o).1) (X' := fun o => (W o).2) H h_loc_16132 hW
  have hg₂ : SquareCornerBounds (exists_annihilator_mod_principal 2 Prod.fst Prod.snd y₂) y₂' (prime_power_residue_family_condition.neg_mul_error_bound sc 3) := fun W hW =>
    ResidueClassMeasures.residue_derivation_transfer (Z := fun o => (W o).1) (X' := fun o => (W o).2) H h_loc_2999 h_arg_6199 h_arg_2282 h_arg_464 hW
  have hd : dist (y₁.Y fun o => (Z o, X' o)) (y₂.Y fun o => (Z o, X' o)) ^ 2 ≤
      dist (h_loc_5272.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ^ 2 +
        sc.T ^ (1 / 100 : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 2 :=
    ResidueClassMeasures.residue_derivation_moment_transfer H h_loc_16132 h_loc_2999 h_arg_6199 h_arg_2282 h_arg_464 h_loc_11117
  have log_height_le_of_size_bound : dist (h_loc_5272.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ≤ sc.T ^ (1 / 100 : ℝ) :=
    ResidueClassMeasures.residue_moment_comparison H h_loc_16132 h_arg_2282 h_arg_464 h_loc_11117
  have h_loc_13634 : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hlo_101 : ∀ k : ℕ, 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc k := fun k => Real.rpow_nonneg h_loc_13634 _
  have h23 : prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  set hf : ℝ≥0 := 1 / 2 with hhf
  have eq_zero_of_rat_mul_integral : 0 < hf := by norm_num [hhf]
  have hfr : (hf : ℝ) = 1 / 2 := by norm_num [hhf]
  have h_loc_2946 : ∀ {y y' : Inv_100 w (ZMod q × ZMod q')} {e : ℝ}, SquareCornerBounds (exists_annihilator_mod_principal 2 Prod.fst Prod.snd y) y' e →
      SquareCornerBounds (exists_annihilator_mod_principal 1 Prod.fst Prod.snd (y.smul hf)) (y'.smul hf) ((hf : ℝ) * e) := by
    intro y y' e h W hW
    have hs := annihilator_smul_apply 2 hf eq_zero_of_rat_mul_integral Prod.fst Prod.snd y W hW
    rw [show hf * 2 = 1 by norm_num [hhf]] at hs
    rw [hs]
    show dist (hf • _) (hf • y'.Y W) ≤ _
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left (h W hW) hf.2
  have hz₁ : SquareCornerBounds (exists_annihilator_mod_principal 1 Prod.fst Prod.snd (y₁.smul hf)) (h_loc_5272.smul hf) (prime_power_residue_family_condition.neg_mul_error_bound sc 3) := fun W hW =>
    (h_loc_2946 hg₁ W hW).trans (by rw [hfr]; linarith [hlo_101 2])
  have hz₂ : SquareCornerBounds (exists_annihilator_mod_principal 1 Prod.fst Prod.snd (y₂.smul hf)) (y₂'.smul hf) (prime_power_residue_family_condition.neg_mul_error_bound sc 3) := fun W hW =>
    (h_loc_2946 hg₂ W hW).trans (by rw [hfr]; linarith [hlo_101 3])
  set D' := dist (h_loc_5272.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) with hD'
  set s := sc.T ^ (1 / 100 : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 2 with hs
  have hs0 : 0 ≤ s := mul_nonneg (Real.rpow_nonneg h_loc_13634 _) (hlo_101 2)
  have h_loc_17854 : dist ((h_loc_5272.smul hf).Y fun o => (Z o, X' o)) ((y₂'.smul hf).Y fun o => (Z o, X' o)) = 1 / 2 * D' := by
    show dist (hf • _) (hf • _) = _
    rw [MetricCone.dist_smul_smul, hfr]
  have h_lt_573 : dist ((y₁.smul hf).Y fun o => (Z o, X' o)) ((y₂.smul hf).Y fun o => (Z o, X' o)) ^ 2 ≤
      dist ((h_loc_5272.smul hf).Y fun o => (Z o, X' o)) ((y₂'.smul hf).Y fun o => (Z o, X' o)) ^ 2 + s / 4 := by
    rw [h_loc_17854]
    show dist (hf • _) (hf • _) ^ 2 ≤ _
    rw [MetricCone.dist_smul_smul, hfr]
    nlinarith [hd]
  have hmid := ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FiniteResidueMeasure_2.square_corner_comparison_1 (hlo_101 3) (by positivity) hz₁ hz₂ h_loc_11117 h_lt_573
  rw [h_loc_17854] at hmid
  have hsum' : SquareCornerBounds (y₀.smul hf) (add (y₁.smul hf) (y₂.smul hf)) ((hf : ℝ) * (3 * prime_power_residue_family_condition.neg_mul_error_bound sc 2)) := fun W hW => by
    show dist (hf • y₀.Y W) (hf • y₁.Y W ⊞₂ hf • y₂.Y W) ≤ _
    rw [← MetricCone.smul_metric_cone_box, MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left (hsum W hW) hf.2
  have hA := SquareCornerBounds.exists_annihilator_mod_principal 2 Prod.fst Prod.snd hsum' _ h_loc_11117
  have h_ne_zero_9 : 0 ≤ D' := dist_nonneg
  have h_loc_7945 : dist ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd (add (y₁.smul hf) (y₂.smul hf))).Y fun o => (Z o, X' o))
      ((add (h_loc_5272.smul hf) (y₂'.smul hf)).Y fun o => (Z o, X' o)) ^ 2 ≤
      s + 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 * √(D' ^ 2 + s) + 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 ^ 2 := by
    refine hmid.trans ?_
    have e1 : √((1 / 2 * D') ^ 2 + s / 4) ≤ √(D' ^ 2 + s) := Real.sqrt_le_sqrt (by nlinarith)
    have e2 := mul_le_mul_of_nonneg_left e1 (by linarith [hlo_101 3] : (0 : ℝ) ≤ 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 3)
    linarith
  have hnum := residue_error_power_bound hT (dA := (hf : ℝ) * (3 * prime_power_residue_family_condition.neg_mul_error_bound sc 2)) (by rw [hfr]; linarith [hlo_101 2])
    dist_nonneg h_ne_zero_9 log_height_le_of_size_bound h_loc_7945
  have h_loc_15713 : dist ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd (y₀.smul hf)).Y fun o => (Z o, X' o))
      ((add (h_loc_5272.smul hf) (y₂'.smul hf)).Y fun o => (Z o, X' o)) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 :=
    (dist_triangle _ _ _).trans (le_trans (add_le_add hA le_rfl) hnum)
  have hpr := ResidueClassMeasures.residue_midpoint_dist_bound h_loc_11117 (y₀ := y₀.smul hf) (y := ζ.toInv_100.smul hf) (ε' := (hf : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 2)
    (δ := (hf : ℝ) ^ 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 3) h_loc_15713
    (fun v wed_100 height_cons_one_le_sum => by
      show matrix_family_bilinear_form (hf • (h_loc_5272.Y fun o => (Z o, X' o)) ⊞₂ hf • (y₂'.Y fun o => (Z o, X' o))) v ≤
        matrix_family_bilinear_form (hf • ζ.Y Z) v + (hf : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 2 * isi_100 v
      have h_loc_7251 : matrix_family_bilinear_form ((h_loc_5272.Y fun o => (Z o, X' o)) ⊞₂ (y₂'.Y fun o => (Z o, X' o))) v ≤
          matrix_family_bilinear_form (ζ.Y Z) v + prime_power_residue_family_condition.neg_mul_error_bound sc 2 * isi_100 v := ResidueClassMeasures.residue_moment_add_scaled H h_loc_16132 h_arg_2282 h_arg_464 hζ h_loc_11117 v wed_100 height_cons_one_le_sum
      exact bilinear_error_smul hf _ _ _ v _ h_loc_7251)
    (by
      show isi_100 (hf • ζ.Y Z) ^ 2 - (hf : ℝ) ^ 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 ≤
        matrix_family_bilinear_form (hf • (y₀.Y fun o => (Z o, X' o))) (hf • ζ.Y Z)
      have hei_109 : isi_100 (ζ.Y Z) ^ 2 - prime_power_residue_family_condition.neg_mul_error_bound sc 3 ≤ matrix_family_bilinear_form (y₀.Y fun o => (Z o, X' o)) (ζ.Y Z) :=
        ResidueClassMeasures.residue_moment_add H hζ₁ hζ₂ hζ h_loc_11117
      exact bilinear_lower_bound_smul hf _ _ _ hei_109)
  change dist (filtration_level_condition_bounded_filtration_map Z (hf • (y₀.Y fun o => (Z o, X' o)))) (hf • ζ.Y Z) ^ 2 ≤
    (prime_power_residue_family_condition.neg_mul_error_bound sc 4 + (hf : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 2) * isi_100 (filtration_level_condition_bounded_filtration_map Z (hf • (y₀.Y fun o => (Z o, X' o)))) +
      (hf : ℝ) ^ 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 at hpr
  rw [bounded_filtration_map_smul_1, MetricCone.dist_smul_smul, MetricCone.gauss_valuation_smul, hfr] at hpr
  set m := filtration_level_condition_bounded_filtration_map Z (y₀.Y fun o => (Z o, X' o)) with hm
  have hl := ResidueClassMeasures.residue_observable_size_le H hζ (hF _ h_loc_11117)
  have hN : isi_100 m ≤ 10 * sc.T ^ (1 / 2000 : ℝ) + dist m (ζ.Y Z) := by
    have := dist_triangle m (ζ.Y Z) 0
    show dist m 0 ≤ _
    change isi_100 (ζ.Y Z) ≤ _ at hl
    change dist (ζ.Y Z) 0 ≤ _ at hl
    linarith
  have hD : dist m (ζ.Y Z) ^ 2 ≤ (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 4 + prime_power_residue_family_condition.neg_mul_error_bound sc 2) * isi_100 m + prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
    nlinarith [hlo_101 2, hlo_101 3, hlo_101 4]
  exact neg_mul_error_absorb hT dist_nonneg hN hD

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6
