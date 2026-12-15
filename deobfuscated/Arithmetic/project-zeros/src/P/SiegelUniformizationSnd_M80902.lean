module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.IndependentFactorEstimate_M13521
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.ResidueLiftApproximation_M51996
public import P.InvariantPairTraceEstimate_M57383
public import P.DistSqEqSymmIntegral_M91955
public import P.InvariantSiegelFamilyExt_M90428
public import P.UniformizedNormSqLe_M92004

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

namespace IndependentSumNormalForm

theorem uniform_fst_add_function_snd {Θ R : Type} [Fintype Θ] [AddGroup Θ] [Fintype R] (h : R → Θ) {Y : characteristic_locus → Θ × R}
    (hY : siegel_uniformization_1 Y) : siegel_uniformization_1 fun o => (Y o).1 + h (Y o).2 := by
  have hp : siegel_uniformization_1 (exi_114 (fun o => (Y o).1) (fun o => (Y o).2)) := hY
  have := (Indep.finite_polynomial_system_estimate (siegel_uniformization_fst_of_prod_1 hp) (uniform_pair_iff.1 hp).2.2 fun c => Equiv.addRight (h c)).1
  simpa using this

theorem siegel_uniformization_snd_1 {Θ R : Type} [Fintype Θ] [Fintype R] {Y : characteristic_locus → Θ × R} (hY : siegel_uniformization_1 Y) :
    siegel_uniformization_1 fun o => (Y o).2 :=
  uniformization_right (E := fun o => (Y o).1) (E' := fun o => (Y o).2) hY

theorem siegel_uniformization_fst {Θ R : Type} [Fintype Θ] [Fintype R] {Y : characteristic_locus → Θ × R} (hY : siegel_uniformization_1 Y) :
    siegel_uniformization_1 fun o => (Y o).1 :=
  siegel_uniformization_fst_of_prod_1 (E := fun o => (Y o).1) (E' := fun o => (Y o).2) hY

end IndependentSumNormalForm

theorem pair_approximation_monotone_estimate {g : ℕ → ℝ → ℝ≥0} (h_le_4758 : ∀ m μ, a m μ ≤ g m μ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : modular_divisibility_data_condition_1 sc) (MatrixParameterBounds : w.InvariantPairApproximation sc Q a) (PrimeToLevelData : w.InvariantPairApproximation sc Q g)
    {Q' : ℕ} [NeZero Q'] (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q') (h_le_7962 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ)) (h_arg_5401 : w.InvariantPairApproximation sc Q' a) {ζ : ResidueCellEstimate w sc q a}
    (hζ : ResidueMomentBounds ζ) {B : characteristic_locus → ZMod Q} {X : characteristic_locus → ZMod q} (hBX : siegel_uniformization_1 fun o => (B o, X o)) :
    dist (ζ.Y X ⊞₂ PrimeToLevelData.Y B) (MatrixParameterBounds.Y (fun o => B o + ((X o).val : ZMod Q)) ⊞₂ PrimeToLevelData.Y B) ≤ neg_mul_error_bound sc 1 := by
  classical
  have h_loc_20097 : (8 : ℝ) ^ 24 ≤ sc.T :=
    ((pow_le_pow_left₀ (by norm_num) (by norm_num : (8 : ℝ) ≤ 10) 24).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 24 ≤ 5000))).trans hT.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_loc_20097
  have adj_101 : 0 < sc.T := by linarith only [pol_110]
  obtain ⟨W, h_le_4685, h_integrable_60⟩ := exists_independent_subset_rank_bound (ZMod Q') hBX.1
  have h_mem_2286 : siegel_uniformization_1 fun o => (W o, (B o, X o)) := uniform_pair_iff.2 ⟨h_le_4685, hBX, h_integrable_60⟩
  have mat_105 : ∀ Y : characteristic_locus → ZMod Q' × (ZMod Q × ZMod q), siegel_uniformization_1 Y →
      siegel_uniformization_1 fun o => (Y o).1 + (((Y o).2.2).val : ZMod Q') + (((Y o).2.1).val : ZMod Q') := by
    intro Y hY
    have h := IndependentSumNormalForm.uniform_fst_add_function_snd (fun r : ZMod Q × ZMod q => ((r.2.val : ZMod Q') + (r.1.val : ZMod Q'))) hY
    simpa only [add_assoc] using h
  have uH : ∀ Y : characteristic_locus → ZMod Q' × (ZMod Q × ZMod q), siegel_uniformization_1 Y →
      siegel_uniformization_1 fun o => (Y o).1 + (((Y o).2.2).val : ZMod Q') := fun Y hY =>
    IndependentSumNormalForm.uniform_fst_add_function_snd (fun r : ZMod Q × ZMod q => (r.2.val : ZMod Q')) hY
  have h_loc_11421 : ∀ Y : characteristic_locus → ZMod Q' × (ZMod Q × ZMod q), siegel_uniformization_1 Y →
      siegel_uniformization_1 fun o => (Y o).2.1 + (((Y o).2.2).val : ZMod Q) := fun Y hY =>
    IndependentSumNormalForm.uniform_fst_add_function_snd (fun x : ZMod q => (x.val : ZMod Q)) (IndependentSumNormalForm.siegel_uniformization_snd_1 hY)
  have h_mem_1032 : ∀ Y : characteristic_locus → ZMod Q' × (ZMod Q × ZMod q), siegel_uniformization_1 Y → siegel_uniformization_1 fun o => (Y o).2.1 := fun Y hY =>
    IndependentSumNormalForm.siegel_uniformization_fst (IndependentSumNormalForm.siegel_uniformization_snd_1 hY)
  have h_loc_7679 : ∀ Y : characteristic_locus → ZMod Q' × (ZMod Q × ZMod q), siegel_uniformization_1 Y → siegel_uniformization_1 fun o => (Y o).2.2 := fun Y hY =>
    IndependentSumNormalForm.siegel_uniformization_snd_1 (IndependentSumNormalForm.siegel_uniformization_snd_1 hY)
  let constraint_indicator_product : Inv_100 w (ZMod Q' × (ZMod Q × ZMod q)) := h_arg_5401.toEquivariantApproximation.toInv_100.exi_108
    (fun y => y.1 + ((y.2.2).val : ZMod Q') + ((y.2.1).val : ZMod Q')) mat_105
  let H1 : Inv_100 w (ZMod Q' × (ZMod Q × ZMod q)) := h_arg_5401.toEquivariantApproximation.toInv_100.exi_108
    (fun y => y.1 + ((y.2.2).val : ZMod Q')) uH
  let h_loc_18282 : Inv_100 w (ZMod Q' × (ZMod Q × ZMod q)) := MatrixParameterBounds.toEquivariantApproximation.toInv_100.exi_108
    (fun y => y.2.1 + ((y.2.2).val : ZMod Q)) h_loc_11421
  let extend_with_witnesses : Inv_100 w (ZMod Q' × (ZMod Q × ZMod q)) := PrimeToLevelData.toEquivariantApproximation.toInv_100.exi_108 (fun y => y.2.1) h_mem_1032
  let rational_matrix_subspace_power_bounds : Inv_100 w (ZMod Q' × (ZMod Q × ZMod q)) := ζ.toInv_100.exi_108 (fun y => y.2.2) h_loc_7679
  have h_loc_6021 : ∀ (ρ : ℝ≥0) (y : Inv_100 w (ZMod Q' × (ZMod Q × ZMod q)))
      (Y : characteristic_locus → ZMod Q' × (ZMod Q × ZMod q)),
      siegel_uniformization_1 Y → bou_100 (fun o => (Y o).2) (y.Y Y) → (exists_annihilator_mod_principal ρ Prod.fst Prod.snd y).Y Y = y.Y Y := by
    intro ρ y Y hY hfix
    have hp : siegel_uniformization_1 (exi_114 (fun o => (Y o).1) (fun o => (Y o).2)) := hY
    exact independent_factor_estimate ρ (fun u v h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) y Y hY
      (uniform_pair_iff.1 hp).2.2 (bounded_parameter_set_zero_2 _) hfix projection_zero (y.mean Y hY) (zero_box_add_1 _).symm
  have h_loc_11215 : ∀ Y : characteristic_locus → ZMod Q' × (ZMod Q × ZMod q), siegel_uniformization_1 Y → bou_100 (fun o => (Y o).2) (h_loc_18282.Y Y) :=
    fun Y hY => bou_100.mono (MatrixParameterBounds.fix _ (h_loc_11421 Y hY)) (observable_relation_comp_1 _ (fun r : ZMod Q × ZMod q => r.1 + (r.2.val : ZMod Q)))
  have h_loc_12800 : ∀ Y : characteristic_locus → ZMod Q' × (ZMod Q × ZMod q), siegel_uniformization_1 Y → bou_100 (fun o => (Y o).2) (extend_with_witnesses.Y Y) :=
    fun Y hY => bou_100.mono (PrimeToLevelData.fix _ (h_mem_1032 Y hY)) (observable_relation_comp_1 _ (fun r : ZMod Q × ZMod q => r.1))
  have h_loc_14398 : ∀ Y : characteristic_locus → ZMod Q' × (ZMod Q × ZMod q), siegel_uniformization_1 Y → bou_100 (fun o => (Y o).2) (rational_matrix_subspace_power_bounds.Y Y) :=
    fun Y hY => bou_100.mono (ζ.fix _ (h_loc_7679 Y hY)) (observable_relation_comp_1 _ (fun r : ZMod Q × ZMod q => r.2))
  have h_loc_23778 : (2 : ℝ) ≤ √sc.T := (Real.le_sqrt (by norm_num) adj_101.le).2 (by nlinarith only [h_loc_20097])
  have h_le_730 : Real.log Q' ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    nlinarith only [h_le_7962, h1, h_loc_23778, Real.mul_self_sqrt adj_101.le]
  have h_loc_19535 : (q : ℝ) * sc.T ^ 10 ≤ Q' :=
    hQ.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ pol_110)) hQ')
  have hA1 : SquareCornerBounds (square_corner_bounds_map 1 Prod.fst constraint_indicator_product) (square_corner_bounds_map 1 Prod.fst h_loc_18282) (2 / sc.T) := by
    intro Y hY
    have h := FiniteResidueMeasure_2.constant_modulus_residue_bound hQ hQ' h_le_7962 hT MatrixParameterBounds h_arg_5401 (W := fun o => (Y o).1)
      (B := fun o => (Y o).2.1) (X := fun o => (Y o).2.2) hY
    show dist (constraint_indicator_product.Y Y ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (Y o).1)
      (h_loc_18282.Y Y ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (Y o).1) ≤ 2 / sc.T
    rw [one_smul]
    exact h
  have hN1 : SquareCornerBounds (exists_annihilator_mod_principal 1 Prod.fst Prod.snd constraint_indicator_product) h_loc_18282 (2 / sc.T) := by
    intro Y hY
    have h := SquareCornerBounds.global_bound_of_projective_image 1 (SquareCornerBounds.square_corner_bounds_map 1 Prod.snd hA1) Y hY
    rw [← h_loc_6021 1 h_loc_18282 Y hY (h_loc_11215 Y hY)]
    exact h
  have hN2 : SquareCornerBounds (exists_annihilator_mod_principal 1 Prod.fst Prod.snd extend_with_witnesses) extend_with_witnesses (2 / sc.T) := by
    intro Y hY
    rw [h_loc_6021 1 extend_with_witnesses Y hY (h_loc_12800 Y hY), dist_self]
    positivity
  have complex_derivative_eq : SquareCornerBounds (square_corner_bounds_map 1 Prod.fst H1) (square_corner_bounds_map 1 Prod.fst rational_matrix_subspace_power_bounds) (1 / sc.T) := by
    intro Y hY
    have hp : siegel_uniformization_1 (exi_114 (fun o => (Y o).1) (fun o => (Y o).2)) := hY
    have h_loc_22594 : siegel_uniformization_1 fun o => ((Y o).1, (Y o).2.2) :=
      uniform_pair_iff.2 ⟨IndependentSumNormalForm.siegel_uniformization_fst hY, h_loc_7679 Y hY, Indep.mono (uniform_pair_iff.1 hp).2.2 (random_variable_relation_refl _)
        (observable_relation_comp_1 _ (fun r : ZMod Q × ZMod q => r.2))⟩
    have h := ζ.cell Q' h_loc_19535 h_le_730 h_arg_5401 (fun o => (Y o).1) (fun o => (Y o).2.2) h_loc_22594
    have h_loc_20222 : valuation_of_directional_difference (fun o => (Y o).1) (exists_uniform_adjoint_residual_bound fun o => (Y o).2.2) = fun o => (Y o).1 + (((Y o).2.2).val : ZMod Q') := by
      funext o
      simp [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound]
    rw [h_loc_20222] at h
    show dist (H1.Y Y ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (Y o).1)
      (rational_matrix_subspace_power_bounds.Y Y ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (Y o).1) ≤ 1 / sc.T
    rw [one_smul]
    exact h
  have size_le_theta_pow : SquareCornerBounds (exists_annihilator_mod_principal 1 Prod.fst Prod.snd H1) rational_matrix_subspace_power_bounds (2 / sc.T) := by
    intro Y hY
    have h := SquareCornerBounds.global_bound_of_projective_image 1 (SquareCornerBounds.square_corner_bounds_map 1 Prod.snd complex_derivative_eq) Y hY
    rw [← h_loc_6021 1 rational_matrix_subspace_power_bounds Y hY (h_loc_14398 Y hY)]
    exact h.trans (div_le_div_of_nonneg_right (by norm_num) adj_101.le)
  have polynomial_relations : SquareCornerBounds (add constraint_indicator_product extend_with_witnesses) (add H1 extend_with_witnesses) (100 / sc.T) := fun Y hY =>
    FiniteResidueMeasure_2.residue_bound_of_modulus_growth h_le_4758 hQ' hT h_arg_5401 PrimeToLevelData (W := fun o => (Y o).1) (B := fun o => (Y o).2.1)
      (X := fun o => (Y o).2.2) hY
  have hM1 := FiniteResidueMeasure_2.square_corner_comparison_1 (y₁ := constraint_indicator_product) (y₂ := extend_with_witnesses) (h_loc_5272 := h_loc_18282) (y₂' := extend_with_witnesses)
    (ε := 2 / sc.T) (s := sc.T ^ (-(3 / 4 : ℝ))) (by positivity) (by positivity) hN1 hN2 h_mem_2286
    (FiniteResidueMeasure_2.invariant_pair_enlarge_modulus h_le_4758 hQ h_loc_21966 hT MatrixParameterBounds PrimeToLevelData hQ' h_le_7962 h_arg_5401 hζ h_mem_2286)
  have hM2 := FiniteResidueMeasure_2.square_corner_comparison_1 (y₁ := H1) (y₂ := extend_with_witnesses) (h_loc_5272 := rational_matrix_subspace_power_bounds) (y₂' := extend_with_witnesses)
    (ε := 2 / sc.T) (s := sc.T ^ (-(3 / 4 : ℝ))) (by positivity) (by positivity) size_le_theta_pow hN2 h_mem_2286
    (FiniteResidueMeasure_2.residue_moment_estimate h_loc_19535 h_le_7962 hT PrimeToLevelData h_arg_5401 hζ h_mem_2286)
  have hS := SquareCornerBounds.exists_annihilator_mod_principal 2 Prod.fst Prod.snd polynomial_relations _ h_mem_2286
  have h_loc_1553 : isi_100 (h_loc_18282.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) :=
    FiniteResidueMeasure_2.uniformized_norm_sq_le hT MatrixParameterBounds (h_loc_11421 _ h_mem_2286)
  have h_le_391 : isi_100 (extend_with_witnesses.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) :=
    FiniteResidueMeasure_2.uniformized_norm_sq_le hT PrimeToLevelData (h_mem_1032 _ h_mem_2286)
  have h_le_8611 : isi_100 (rational_matrix_subspace_power_bounds.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) :=
    FiniteResidueMeasure_2.siegel_coordinate_sq_le hT MatrixParameterBounds hζ (h_loc_7679 _ h_mem_2286)
  have hdn : ∀ x y : w.A.M.F, dist x y ^ 2 ≤ 2 * (isi_100 x ^ 2 + isi_100 y ^ 2) := by
    intro x y
    have h1 := dist_triangle x 0 y
    have h2 : dist (0 : w.A.M.F) y = isi_100 y := dist_comm _ _
    have h0 : dist x 0 = isi_100 x := rfl
    have hx : 0 ≤ isi_100 x := dist_nonneg
    have hy : 0 ≤ isi_100 y := dist_nonneg
    have hd : 0 ≤ dist x y := dist_nonneg
    nlinarith [sq_nonneg (isi_100 x - isi_100 y)]
  set N : ℝ := sc.T ^ (1 / 1000 : ℝ) with h_loc_22791
  set u : ℝ := sc.T ^ (-(1 / 24 : ℝ)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos adj_101 _
  have h_mem_1506 : ∀ k : ℕ, u ^ k = sc.T ^ (-(1 / 24 : ℝ) * k) := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
  have h_loc_22374 : u ^ 24 = sc.T⁻¹ := by rw [h_mem_1506]; norm_num; exact Real.rpow_neg_one _
  have h_loc_5853 : u ^ 18 = sc.T ^ (-(3 / 4 : ℝ)) := by rw [h_mem_1506]; norm_num
  have h_le_8244 : u ^ 8 = neg_mul_error_bound sc 1 := by rw [h_mem_1506, neg_mul_error_bound, pow_one]; norm_num
  have hN1 : 1 ≤ N := Real.one_le_rpow pol_110 (by norm_num)
  have h_le_634 : N * u ≤ 1 := by
    rw [h_loc_22791, hu, ← Real.rpow_add adj_101]
    exact Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
  have h_le_3291 : u ≤ 1 / 8 := by
    by_contra h
    push_neg at h
    have h1 := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (24 : ℕ) ≠ 0)
    rw [h_loc_22374] at h1
    have h2 : sc.T⁻¹ ≤ ((8 : ℝ) ^ 24)⁻¹ := inv_anti₀ (by positivity) h_loc_20097
    have h3 : ((1 : ℝ) / 8) ^ 24 = ((8 : ℝ) ^ 24)⁻¹ := by norm_num
    linarith only [h1, h2, h3]
  have hε : 2 / sc.T = 2 * u ^ 24 := by rw [h_loc_22374, div_eq_mul_inv]
  have h_le_1313 : u ^ 5 ≤ 1 / 24 := (pow_le_pow_left₀ hu0.le h_le_3291 5).trans (by norm_num)
  have h_le_2000 : u ^ 30 ≤ 1 / 16 := (pow_le_pow_left₀ hu0.le h_le_3291 30).trans (by norm_num)
  have h_le_8562 : u ^ 16 ≤ 1 / 200 := (pow_le_pow_left₀ hu0.le h_le_3291 16).trans (by norm_num)
  have h_le_7909 : u ^ 18 ≤ N := le_trans (pow_le_one₀ hu0.le (h_le_3291.trans (by norm_num))) hN1
  have key : ∀ d D : ℝ, 0 ≤ d → D ^ 2 ≤ 8 * N →
      d ^ 2 ≤ sc.T ^ (-(3 / 4 : ℝ)) + 4 * (2 / sc.T) * √(D ^ 2 + sc.T ^ (-(3 / 4 : ℝ))) + 4 * (2 / sc.T) ^ 2 →
      d ≤ 2 * u ^ 9 := by
    intro d D hd hD h
    rw [← h_loc_5853, hε] at h
    have hsq : √(D ^ 2 + u ^ 18) ≤ 3 * N := by
      calc √(D ^ 2 + u ^ 18) ≤ √((3 * N) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hD, h_le_7909, hN1])
        _ = 3 * N := Real.sqrt_sq (by positivity)
    have e1 : 4 * (2 * u ^ 24) * √(D ^ 2 + u ^ 18) ≤ u ^ 18 := by
      calc 4 * (2 * u ^ 24) * √(D ^ 2 + u ^ 18) ≤ 4 * (2 * u ^ 24) * (3 * N) := by gcongr
        _ = 24 * u ^ 5 * u ^ 18 * (N * u) := by ring
        _ ≤ 24 * (1 / 24) * u ^ 18 * 1 := by gcongr
        _ = u ^ 18 := by ring
    have e2 : 4 * (2 * u ^ 24) ^ 2 ≤ u ^ 18 := by
      calc 4 * (2 * u ^ 24) ^ 2 = 16 * u ^ 30 * u ^ 18 := by ring
        _ ≤ 16 * (1 / 16) * u ^ 18 := by gcongr
        _ = u ^ 18 := by ring
    have h3 : d ^ 2 ≤ (2 * u ^ 9) ^ 2 := by nlinarith only [h, e1, e2, pow_pos hu0 18]
    exact (pow_le_pow_iff_left₀ hd (by positivity) two_ne_zero).1 h3
  have hD1 : dist (h_loc_18282.Y fun o => (W o, (B o, X o))) (extend_with_witnesses.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 8 * N := by
    have := hdn (h_loc_18282.Y fun o => (W o, (B o, X o))) (extend_with_witnesses.Y fun o => (W o, (B o, X o)))
    linarith only [this, h_loc_1553, h_le_391]
  have analytic_norm_bound_eq : dist (rational_matrix_subspace_power_bounds.Y fun o => (W o, (B o, X o))) (extend_with_witnesses.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 8 * N := by
    have := hdn (rational_matrix_subspace_power_bounds.Y fun o => (W o, (B o, X o))) (extend_with_witnesses.Y fun o => (W o, (B o, X o)))
    linarith only [this, h_le_8611, h_le_391]
  have shifted_commutator_sandwich_eq_zero := key _ _ dist_nonneg hD1 hM1
  have mul_106 := key _ _ dist_nonneg analytic_norm_bound_eq hM2
  change dist ((add rational_matrix_subspace_power_bounds extend_with_witnesses).Y fun o => (W o, (B o, X o))) ((add h_loc_18282 extend_with_witnesses).Y fun o => (W o, (B o, X o))) ≤ neg_mul_error_bound sc 1
  rw [← h_le_8244]
  have hS' : dist ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd (add H1 extend_with_witnesses)).Y fun o => (W o, (B o, X o)))
      ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd (add constraint_indicator_product extend_with_witnesses)).Y fun o => (W o, (B o, X o))) ≤ 100 * u ^ 24 := by
    rw [dist_comm, h_loc_22374, ← div_eq_mul_inv]
    exact hS
  have ad_inclusion_eq := mul_106
  rw [dist_comm] at ad_inclusion_eq
  calc _ ≤ _ := dist_triangle4 _ ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd (add H1 extend_with_witnesses)).Y fun o => (W o, (B o, X o)))
        ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd (add constraint_indicator_product extend_with_witnesses)).Y fun o => (W o, (B o, X o))) _
    _ ≤ 2 * u ^ 9 + 100 * u ^ 24 + 2 * u ^ 9 := by gcongr
    _ = u ^ 8 * (4 * u + 100 * u ^ 16) := by ring
    _ ≤ u ^ 8 * 1 := by
        gcongr
        nlinarith only [h_le_3291, h_le_8562]
    _ = u ^ 8 := by ring

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
