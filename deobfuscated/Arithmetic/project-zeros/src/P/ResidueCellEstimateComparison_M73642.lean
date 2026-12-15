module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.ZeroMemPolarCone_M19271
public import P.ExistsUniformWeightPowerBound_M38826
public import P.FinsetSumMemCone_M52545
public import P.ApproximationExponentLe_M83637
public import P.SiegelUniformizationCompEquiv_M37323
public import P.BinarySumComm_M19347
public import P.MatrixBoundsOfEntrywiseApprox_M14974
public import P.LieRepresentationOfAdjointGeneration_M73837
public import P.ExistsQuarticDuplicationMatrix_M03816

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ModularMeasure_8

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem residue_cell_estimate_comparison {q' : ℕ} [NeZero q'] (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : modular_divisibility_data_condition_1 sc) (_J : w.InvariantPairApproximation sc Q a) {ζ : ResidueCellEstimate w sc q a} {ζ' : ResidueCellEstimate w sc q' a}
    (hζ : ResidueMomentBounds ζ) (hζ' : ResidueMomentBounds ζ') {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'}
    (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o)) :
    dist (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z)
      (ζ'.Y X' ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ≤ neg_mul_error_bound sc 2 := by
  classical
  obtain ⟨h_loc_22210, he, h_arg_11024⟩ := ultrascale_error_log_bounds hT h_loc_21966
  set W := w.A.toNormalizedMeasureAction with hW
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have integral_base_eq : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ pol_110
  have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
  have h_ne_zero_1227 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_loc_10235 : (q' : ℝ) ≤ q := by nlinarith
  have h_le_6307 : q' ≤ q := by exact_mod_cast h_loc_10235
  have h_loc_1783 : (q : ℝ) ≤ Q := by nlinarith
  have hQ' : (q' : ℝ) * sc.T ^ 10 ≤ Q := le_trans (by nlinarith) hQ
  have h_loc_3603 : Real.log q ≤ Real.log Q := Real.log_le_log tan_101 h_loc_1783
  have h_le_5886 : Real.log (Fintype.card (ZMod Q × ZMod q)) ≤ sc.T := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast NeZero.ne Q) (by exact_mod_cast NeZero.ne q)]
    linarith
  set c : characteristic_locus → ZMod q × ZMod q' := exi_114 Z X' with h_arg_3144
  have hcU : siegel_uniformization_1 c := h_loc_11117
  have int_109 : siegel_uniformization_1 Z := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hcU
  have h_loc_11821 : Indep Z X' := ((uniform_pair_iff).1 hcU).2.2
  obtain ⟨B, hB, hBc⟩ := exists_independent_subset_rank_bound (ZMod Q) hcU.1
  set X : characteristic_locus → ZMod q := fun o => Z o + ((X' o).val : ZMod q) with h_arg_8804
  have h_loc_8274 : observable_relation X c := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [c] at h1 h2
    simp only [X, h1, h2]
  have h_le_5808 : siegel_uniformization_1 X :=
    (Indep.finite_polynomial_system_estimate int_109 h_loc_11821 fun x : ZMod q' => Equiv.addRight ((x.val : ℕ) : ZMod q)).1
  have h_loc_9878 := Indep.finite_polynomial_system_estimate hB hBc fun y : ZMod q × ZMod q' => Equiv.addRight ((y.1.val : ℕ) : ZMod Q)
  set B' : characteristic_locus → ZMod Q := fun o => B o + ((Z o).val : ZMod Q) with h_arg_6835
  have h_loc_17058 : siegel_uniformization_1 B' := h_loc_9878.1
  have h_le_3040 : Indep B' c := h_loc_9878.2
  have h_loc_16525 := Indep.finite_polynomial_system_estimate hB hBc fun y : ZMod q × ZMod q' =>
    Equiv.addRight (((y.1.val : ℕ) : ZMod Q) + ((y.2.val : ℕ) : ZMod Q) -
      (((y.1 + ((y.2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q))
  set B₁ : characteristic_locus → ZMod Q := fun o => B o + (((Z o).val : ZMod Q) + ((X' o).val : ZMod Q) - ((X o).val : ZMod Q))
    with h_arg_7723
  have h_loc_6468 : siegel_uniformization_1 B₁ := h_loc_16525.1
  have h_loc_18651 : Indep B₁ c := h_loc_16525.2
  have hU : valuation_of_directional_difference B₁ (exists_uniform_adjoint_residual_bound X) = valuation_of_directional_difference B' (exists_uniform_adjoint_residual_bound X') := by
    funext o
    simp only [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, B₁, B', Int.cast_natCast]
    ring
  have h_loc_3279 : Indep B₁ Z := Indep.mono h_loc_18651 (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.observable_relation_prime_power_zero_one Z X')
  have h_loc_24924 : Indep B' Z := Indep.mono h_le_3040 (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.observable_relation_prime_power_zero_one Z X')
  have h_loc_21490 := (independent_sum_and_orthogonality (W := W) h_loc_3279).1
  have h_loc_22554 := (independent_sum_and_orthogonality (W := W) h_loc_24924).1
  have sY := Indep.finite_polynomial_system_estimate h_loc_6468 h_loc_3279 fun z : ZMod q => Equiv.addRight ((z.val : ℕ) : ZMod Q)
  set Y₁ : characteristic_locus → ZMod Q × ZMod q := exi_114 (fun o => B₁ o + ((Z o).val : ZMod Q)) Z with h_loc_480
  have h_loc_23840 : siegel_uniformization_1 Y₁ := (uniform_pair_iff).2 ⟨sY.1, int_109, sY.2⟩
  have h_loc_23370 : siegel_uniformization_1 (exi_114 B' Z) := (uniform_pair_iff).2 ⟨h_loc_17058, int_109, h_loc_24924⟩
  have h_loc_14496 : witt_lift_matrix_condition W (exi_114 B₁ Z) = witt_lift_matrix_condition W Y₁ := by
    apply valuation_matrix_eq_of_same_fibers
    · intro ω ω' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Y₁] at h1 h2
      rw [h2] at h1
      show (B₁ ω, Z ω) = (B₁ ω', Z ω')
      rw [add_right_cancel h1, h2]
    · intro ω ω' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      show (B₁ ω + ((Z ω).val : ZMod Q), Z ω) = (B₁ ω' + ((Z ω').val : ZMod Q), Z ω')
      rw [h1, h2]
  set A : Finset (ZMod q) := Finset.univ.filter (fun z : ZMod q => q - q' ≤ z.val) with hA
  have h_loc_11736 : A.card ≤ q' := by
    have := Finset.card_le_card_of_injOn (s := A) (t := Finset.range q') (fun z : ZMod q => z.val - (q - q'))
      (by
        intro z hz
        simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp only [Finset.mem_coe, Finset.mem_range]
        have := ZMod.val_lt z
        omega)
      (by
        intro z hz z' hz' h
        simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
        apply ZMod.val_injective
        simp only at h
        omega)
    simpa using this
  have exi_115 : ∀ ω, Y₁ ω ≠ exi_114 B' Z ω → Z ω ∈ A := by
    intro ω eva_108
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hlt
    rw [not_le] at hlt
    apply eva_108
    have h_lt_1078 : (X' ω).val < q' := ZMod.val_lt _
    have hsum : (Z ω).val + (X' ω).val < q := by omega
    have h_loc_23846 : (X ω).val = (Z ω).val + (X' ω).val := by
      simp only [X]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le h_lt_1078 h_le_6307),
        Nat.mod_eq_of_lt hsum]
    show (B₁ ω + ((Z ω).val : ZMod Q), Z ω) = (B' ω, Z ω)
    refine Prod.ext ?_ rfl
    show B₁ ω + ((Z ω).val : ZMod Q) = B' ω
    simp only [B₁, B', h_loc_23846, Nat.cast_add]
    ring
  have hpr : thi_100 (fun ω => Y₁ ω ≠ exi_114 B' Z ω) ≤ (sc.T ^ 4)⁻¹ := by
    have h4 : (q' : ℝ) ≤ (sc.T ^ 4)⁻¹ * q := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hq
    have h_loc_13737 : (A.card : ℝ) ≤ q' := by exact_mod_cast h_loc_11736
    calc thi_100 (fun ω => Y₁ ω ≠ exi_114 B' Z ω) ≤ thi_100 (fun ω => Z ω ∈ A) := Ari_102.number_field_zeta_condition.ResidueDistributions.event_functional_mono exi_115
      _ ≤ A.card / Fintype.card (ZMod q) := Ari_102.number_field_zeta_condition.ResidueDistributions.event_probability_le_card_ratio int_109 A
      _ ≤ (sc.T ^ 4)⁻¹ := by
        rw [ZMod.card, div_le_iff₀ tan_101]
        linarith
  have h_le_4840 : sc.T ≤ sc.T ^ 4 := le_self_pow₀ pol_110 (by norm_num)
  have hτ2 : (sc.T ^ 4)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h_loc_11946 := dist_le_of_rare_disagreement_1 W h_loc_23840.1 h_loc_23370.1 hpr hτ2 h_le_5886
  have h_le_6279 : exists_uniform_approximation_exponent (sc.T ^ 4)⁻¹ sc.T ≤ 3 * sc.T⁻¹ := by
    apply approximation_exponent_le (by positivity) (by positivity) hτ2
    · rw [inv_pow]
      have := inv_pos.2 (pow_pos adj_101 4)
      linarith
    · apply mul_le_sqrt_of_mul_sq_le_one (by positivity) adj_101.le
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
      exact pow_le_pow_right₀ pol_110 (by norm_num)
  have h_le_5094 : dist (witt_lift_matrix_condition W B₁ ⊞₂ witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W B' ⊞₂ witt_lift_matrix_condition W Z) ≤ 6 / sc.T := by
    rw [← h_loc_21490, ← h_loc_22554, h_loc_14496]
    calc _ ≤ 2 * exists_uniform_approximation_exponent (sc.T ^ 4)⁻¹ sc.T := h_loc_11946
      _ ≤ 2 * (3 * sc.T⁻¹) := by linarith
      _ = 6 / sc.T := by ring
  exact (exists_quartic_duplication_matrix h_loc_22210 he h_arg_11024 hQ hQ' h_le_5886 _J hζ hζ' hcU h_le_5808 h_loc_8274 h_loc_6468 h_loc_18651 h_loc_17058 h_le_3040 hU h_le_5094).trans
    (log_height_error_estimate sc.T hT.1 le_rfl)

theorem intermediate_modulus_approximation {q' r : ℕ} [NeZero q'] [NeZero r] [NeZero (q' * r)]
    (hq : (q' : ℝ) * sc.T ^ 4 ≤ q' * r) (hQ : ((q' * r : ℕ) : ℝ) * sc.T ^ 10 ≤ Q)
    (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : modular_divisibility_data_condition_1 sc) (_J : w.InvariantPairApproximation sc Q a) {ζ : ResidueCellEstimate w sc (q' * r) a}
    {ζ' : ResidueCellEstimate w sc q' a} (hζ : ResidueMomentBounds ζ) (hζ' : ResidueMomentBounds ζ') {V : characteristic_locus → ZMod r} {D : characteristic_locus → ZMod q'}
    (h_loc_10553 : siegel_uniformization_1 fun o => (V o, D o)) :
    dist (ζ.Y (fun o => ((q' * (V o).val + (D o).val : ℕ) : ZMod (q' * r))) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction V)
      (ζ'.Y D ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) ≤ neg_mul_error_bound sc 2 := by
  classical
  obtain ⟨h_loc_22210, he, h_arg_11024⟩ := ultrascale_error_log_bounds hT h_loc_21966
  set W := w.A.toNormalizedMeasureAction with hW
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne r)
  have h_loc_17531 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q')
  have h_le_2560 : ((q' * r : ℕ) : ℝ) = (q' : ℝ) * r := by push_cast; ring
  rw [h_le_2560] at hQ
  have h_loc_14560 : (q' : ℝ) ≤ q' * r := le_mul_of_one_le_right (by linarith) hr1
  have h_loc_15981 : (r : ℝ) ≤ q' * r := le_mul_of_one_le_left (by linarith) h_loc_17531
  have hQ' : (q' : ℝ) * sc.T ^ 10 ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_right h_loc_14560 (by positivity)) hQ
  have h_ne_zero_839 : (r : ℝ) ≤ Q := le_trans (h_loc_15981.trans (le_mul_of_one_le_right (by positivity) h_ne_zero_1243)) hQ
  have exh_100 : Real.log (Fintype.card (ZMod Q × ZMod r)) ≤ sc.T := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast NeZero.ne Q) (by exact_mod_cast NeZero.ne r)]
    have := Real.log_le_log (by linarith) h_ne_zero_839
    linarith
  rw [← h_le_2560] at hQ
  set c : characteristic_locus → ZMod r × ZMod q' := exi_114 V D with h_arg_3144
  have hcU : siegel_uniformization_1 c := h_loc_10553
  have hV : siegel_uniformization_1 V := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hcU
  obtain ⟨B, hB, hBc⟩ := exists_independent_subset_rank_bound (ZMod Q) hcU.1
  have hlt : ∀ (v : ZMod r) (d : ZMod q'), q' * v.val + d.val < q' * r := by
    intro v d
    have h1 := ZMod.val_lt d
    have h2 : v.val + 1 ≤ r := ZMod.val_lt v
    calc q' * v.val + d.val < q' * v.val + q' := by omega
      _ = q' * (v.val + 1) := by ring
      _ ≤ q' * r := Nat.mul_le_mul_left _ h2
  set f : ZMod r × ZMod q' → ZMod (q' * r) := fun y => ((q' * y.1.val + y.2.val : ℕ) : ZMod (q' * r))
    with hf
  have h_loc_2504 : ∀ y, (f y).val = q' * y.1.val + y.2.val := fun y => by
    simp only [f]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt y.1 y.2)]
  have hfinj : Function.Injective f := by
    intro y y' h
    have h_loc_12463 : 0 < q' := Nat.pos_of_ne_zero (NeZero.ne q')
    have e : q' * y.1.val + y.2.val = q' * y'.1.val + y'.2.val := (h_loc_2504 y).symm.trans (h ▸ h_loc_2504 y')
    have antilinear_part_eq : y.2.val = y'.2.val := by
      have e' : y.1.val * q' + y.2.val = y'.1.val * q' + y'.2.val := by rw [mul_comm _ q', mul_comm _ q']; exact e
      have := congrArg (· % q') e'
      rwa [Nat.mul_add_mod_of_lt (ZMod.val_lt _), Nat.mul_add_mod_of_lt (ZMod.val_lt _)] at this
    have complex_linear_part_basis : y.1.val = y'.1.val := by
      have := congrArg (· / q') e
      rwa [Nat.mul_add_div h_loc_12463, Nat.mul_add_div h_loc_12463, Nat.div_eq_of_lt (ZMod.val_lt _),
        Nat.div_eq_of_lt (ZMod.val_lt _), add_zero, add_zero] at this
    exact Prod.ext (ZMod.val_injective _ complex_linear_part_basis) (ZMod.val_injective _ antilinear_part_eq)
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, by simp [ZMod.card, mul_comm]⟩
  set X : characteristic_locus → ZMod (q' * r) := fun o => ((q' * (V o).val + (D o).val : ℕ) : ZMod (q' * r)) with h_arg_8804
  have h_le_5808 : siegel_uniformization_1 X := FiniteMeasureModels.siegel_uniformization_comp_equiv hcU (Equiv.ofBijective f hfbij)
  have h_loc_23846 : ∀ o, (X o).val = q' * (V o).val + (D o).val := fun o => h_loc_2504 (V o, D o)
  have h_loc_8274 : observable_relation X c := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [c] at h1 h2
    simp only [X, h1, h2]
  have h_loc_9878 := Indep.finite_polynomial_system_estimate hB hBc fun y : ZMod r × ZMod q' => Equiv.addRight ((q' * y.1.val : ℕ) : ZMod Q)
  set B' : characteristic_locus → ZMod Q := fun o => B o + ((q' * (V o).val : ℕ) : ZMod Q) with h_arg_6835
  have h_loc_17058 : siegel_uniformization_1 B' := h_loc_9878.1
  have h_le_3040 : Indep B' c := h_loc_9878.2
  have hU : valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X) = valuation_of_directional_difference B' (exists_uniform_adjoint_residual_bound D) := by
    funext o
    show B o + (((X o).val : ℤ) : ZMod Q) = (B o + ((q' * (V o).val : ℕ) : ZMod Q)) + (((D o).val : ℤ) : ZMod Q)
    rw [h_loc_23846 o]
    push_cast
    ring
  have h_loc_16392 : Indep B V := Indep.mono hBc (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.observable_relation_prime_power_zero_one V D)
  have h_loc_19692 : Indep B' V := Indep.mono h_le_3040 (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.observable_relation_prime_power_zero_one V D)
  have hδ : dist (witt_lift_matrix_condition W B ⊞₂ witt_lift_matrix_condition W V) (witt_lift_matrix_condition W B' ⊞₂ witt_lift_matrix_condition W V) ≤ 0 := by
    rw [← (independent_sum_and_orthogonality (W := W) h_loc_16392).1, ← (independent_sum_and_orthogonality (W := W) h_loc_19692).1]
    have hcg : witt_lift_matrix_condition W (exi_114 B V) = witt_lift_matrix_condition W (exi_114 B' V) := by
      apply valuation_matrix_eq_of_same_fibers
      · intro ω ω' h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only [B'] at h1 h2
        rw [h2] at h1
        show (B ω, V ω) = (B ω', V ω')
        rw [add_right_cancel h1, h2]
      · intro ω ω' h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only at h1 h2
        show (B ω + ((q' * (V ω).val : ℕ) : ZMod Q), V ω) = (B ω' + ((q' * (V ω').val : ℕ) : ZMod Q), V ω')
        rw [h1, h2]
    rw [hcg, dist_self]
  exact (exists_quartic_duplication_matrix h_loc_22210 he h_arg_11024 hQ hQ' exh_100 _J hζ hζ' hcU h_le_5808 h_loc_8274 hB hBc h_loc_17058 h_le_3040 hU hδ).trans
    (log_height_error_estimate sc.T hT.1 (by positivity))

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
