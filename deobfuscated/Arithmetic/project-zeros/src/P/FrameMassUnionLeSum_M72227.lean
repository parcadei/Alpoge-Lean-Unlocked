module
public import P.FiniteMeasureScaleBounds_M03453
public import P.ExistsChartForParameterFiber_M97304
public import P.TransformEqIffRestrictionEq_M82399
public import P.InvariantFamilyComparison_M94936
public import P.ExistsUniformPairApproximationBound_M60352
public import P.ScaleEstimateOfCardAndLogBounds_M88786
public import P.SiegelUniformizationFstOfProd_M67785
public import P.AnalyticMatrixBoundsMono_M00916
public import P.FrameMatrixCongr_M62203

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.CutOutInWeight_1

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]

theorem frame_mass_union_le_sum {ι : Type} [Fintype ι] (E : ι → characteristic_locus → Prop) :
    thi_100 (fun ω => ∃ i, E i ω) ≤ ∑ i, thi_100 (E i) := by
  have h : {ω | ∃ i, E i ω} = ⋃ i ∈ (Finset.univ : Finset ι), {ω | E i ω} := by ext ω; simp
  unfold thi_100
  rw [h]
  exact measureReal_biUnion_finset_le _ _

theorem siegel_uniformization_translate {Δ : Type} [Fintype Δ] {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {A : characteristic_locus → ∀ α, ZMod (q α)} {V : characteristic_locus → Δ} (h : siegel_uniformization_1 fun o => (A o, V o))
    (g : Δ → ∀ α, ZMod (q α)) : siegel_uniformization_1 fun o => A o + g (V o) := by
  let e : (∀ α, ZMod (q α)) × Δ ≃ (∀ α, ZMod (q α)) × Δ :=
    { toFun := fun p => (p.1 + g p.2, p.2)
      invFun := fun p => (p.1 - g p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h2 : siegel_uniformization_1 fun o => (A o + g (V o), V o) := siegel_uniformization_1.comp h (PrimeLocalAnalysis.uniform_fibers_of_equiv e)
  exact ((uniform_pair_iff (E := fun o => A o + g (V o)) (E' := V)).1 h2).1

theorem small_rpow_product_le (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) :
    sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := aev_102.1
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h2 : (2 : ℝ) ≤ sc.T ^ (8 / 1000 : ℝ) := by
    have hlo_156 : (10 : ℝ) ^ (5000 * (8 / 1000 : ℝ)) ≤ sc.T ^ (8 / 1000 : ℝ) := by
      rw [Real.rpow_mul (by norm_num)]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hT) (by norm_num)
    have : (10 : ℝ) ^ (5000 * (8 / 1000 : ℝ)) = 10 ^ (40 : ℝ) := by norm_num
    rw [this] at hlo_156
    have hlo_139 : (2 : ℝ) ≤ 10 ^ (40 : ℝ) := by
      have : (10 : ℝ) ^ (40 : ℝ) = 10 ^ (40 : ℕ) := by norm_cast
      rw [this]; norm_num
    linarith
  have e1 : sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) = 2 * sc.T ^ (2 / 1000 : ℝ) := by
    rw [mul_left_comm, ← Real.rpow_add adj_101]; norm_num
  have e2 : sc.T ^ (1 / 100 : ℝ) = sc.T ^ (8 / 1000 : ℝ) * sc.T ^ (2 / 1000 : ℝ) := by
    rw [← Real.rpow_add adj_101]; norm_num
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg adj_101.le _)

theorem admissible_scale_modulus_estimate (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hr : 1 ≤ r)
    (h_le_2761 : (scale_threshold β r : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hM : (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : AdmissibleScale Φ β r → ℕ → ℝ → ℝ≥0} {h_loc_22155 Q₃ Q₂ Q q₁ measure_index_size : ℕ} [NeZero h_loc_22155] [NeZero Q₃] [NeZero Q₂] [NeZero Q]
    [NeZero q₁] [NeZero measure_index_size]
    (J₂ : ∀ x, w.InvariantPairApproximation sc h_loc_22155 (a x)) (finite_index_family_1 : ∀ x, w.InvariantPairApproximation sc Q₃ (a x))
    (ζ : ∀ x, ResidueCellEstimate w sc q₁ (a x)) (hζ : ∀ x, prime_power_residue_family_condition.ResidueMomentBounds (ζ x))
    (h23 : (h_loc_22155 : ℝ) * sc.T ^ 10 ≤ Q₃) (h_le_733 : Real.log Q₃ ≤ sc.T ^ (1 / 1000 : ℝ))
    (h12 : (q₁ : ℝ) * sc.T ^ 10 ≤ h_loc_22155) (h_le_7012 : Real.log h_loc_22155 ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_loc_15614 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_loc_22326 : 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * measure_index_size ≤ q₁) (hQ₂ : (Q : ℝ) * sc.T ^ 4 ≤ Q₂)
    (h_arg_12079 : (measure_index_size : ℝ) ≤ Q) (h_loc_1783 : (Fintype.card (AdmissibleScale Φ β r) : ℝ) * measure_index_size ≤ Q) (v : Fin 3)
    (A : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂) (B' : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q)
    (Z : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size) (hU : siegel_uniformization_1 fun o => (A o, (B' o, Z o))) :
    dist ((change_box_modulus (some (projective_residue_finset v)) Q₂ (Inv_100.wei_100 fun x => (J₂ x).toEquivariantApproximation.toInv_100)).Y A ⊞₂
        ((change_box_modulus (some (projective_residue_finset v)) measure_index_size (Inv_100.wei_100 fun x => (ζ x).toInv_100)).Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B'))
      ((change_box_modulus (some (projective_residue_finset v)) Q₂ (Inv_100.wei_100 fun x => (J₂ x).toEquivariantApproximation.toInv_100)).Y
          (fun o => combine_residue_families_1 (A o) (combine_residue_families_1 (B' o) (Z o))) ⊞₂
        ((change_box_modulus (some (projective_residue_finset v)) measure_index_size (Inv_100.wei_100 fun x => (ζ x).toInv_100)).Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')) ≤
      2 * prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) +
        8 * int_to_lex_product (sc.T ^ (-3 : ℝ)) ((Fintype.card (AdmissibleScale Φ β r) : ℝ) * Real.log h_loc_22155) +
        2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 / (scale_threshold β r : ℝ) +
        2 * int_to_lex_product ((Fintype.card (AdmissibleScale Φ β r) : ℝ) * measure_index_size / Q)
          ((Fintype.card (AdmissibleScale Φ β r) : ℝ) * Real.log h_loc_22155) := by
  classical
  set M : ℝ := (Fintype.card (AdmissibleScale Φ β r) : ℝ) with h_arg_5284
  set ρ : ℝ≥0 := (scale_threshold β r : ℝ≥0) with h_loc_19799
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_19636 : ∀ x, Le (prime_power_residue_family_condition.residue_shift_2 h_loc_22155 q₁) (J₂ x).toEquivariantApproximation.toInv_100 (ζ x).toInv_100 (prime_power_residue_family_condition.neg_mul_error_bound sc 1) := fun x =>
    prime_power_residue_family_condition.invariant_pair_scale_comparison (fun _ _ => le_rfl) (J₂ x) (J₂ x) h23 h_le_733 (finite_index_family_1 x) (hζ x) h12 h_le_7012 aev_102
  have hpi := weighted_product_estimate_1 (act := fun _ => prime_power_residue_family_condition.residue_shift_2 h_loc_22155 q₁) h_loc_19636
  have he1 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_nonneg (by linarith) _
  have h_le_2983 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_nonneg (by linarith) _
  have hsq : Real.sqrt (∑ _x : AdmissibleScale Φ β r, prime_power_residue_family_condition.neg_mul_error_bound sc 1 ^ 2) = prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt M := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq he1, mul_comm]
  rw [hsq] at hpi
  have hbase : Le combine_residue_families_1 (Inv_100.wei_100 fun x => (J₂ x).toEquivariantApproximation.toInv_100) (Inv_100.wei_100 fun x => (ζ x).toInv_100)
      (prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt M) := hpi
  set S : ℝ := M * Real.log h_loc_22155 with h_loc_17124
  have hS : ∑ _x : AdmissibleScale Φ β r, Real.log (h_loc_22155 : ℝ) ≤ S := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have orbit_height := analytic_matrix_bounds_smul_1 ρ (prime_power_residue_family_condition.scale_estimate_of_card_and_log_bounds aev_102 hM (fun _ => h_le_7012) J₂ hS)
  have h_loc_17897 := le_smul hbase ρ
  have h_loc_10529 : Real.log (∏ _x : AdmissibleScale Φ β r, (h_loc_22155 : ℝ)) ≤ S := by
    rw [Finset.prod_const, Real.log_pow, Finset.card_univ]
  have wed_100 : ∀ u : ℤ, some (projective_residue_finset v) = some u → |u| ≤ 2 := by
    intro u hu
    rw [Option.some_inj] at hu
    subst hu
    fin_cases v <;> simp [projective_residue_finset]
  have h_loc_8922 : (coordinates_of_weight_operator β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T := by
    have h1 : (coordinates_of_weight_operator β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) = scale_threshold β r := by
      push_cast [scale_threshold]; ring
    rw [h1]
    exact h_le_2761.trans (Real.rpow_le_self_of_one_le pol_110 (by norm_num))
  have integral_base_eq : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ pol_110
  have h_ne_zero_1243 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ pol_110 (by norm_num)
  have h_loc_13511 : (0 : ℝ) ≤ measure_index_size := Nat.cast_nonneg _
  have h_ne_zero_353 : ∀ _α : AdmissibleScale Φ β r, (measure_index_size : ℝ) * sc.T ^ 4 ≤ Q₂ := fun _ =>
    (mul_le_mul_of_nonneg_right h_arg_12079 (by positivity)).trans hQ₂
  have hq'' : ∀ _α _β : AdmissibleScale Φ β r, 3 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * (measure_index_size : ℝ) * sc.T ^ 4 ≤ q₁ := by
    intro _ _
    refine le_trans ?_ h_loc_22326
    have neg_three_quarters_lt_im : (3 : ℝ) ^ coordinates_of_weight_operator β r ≤ 4 ^ coordinates_of_weight_operator β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hr0 : (0 : ℝ) ≤ coordinates_of_weight_operator β r + 1 := by positivity
    calc 3 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * (measure_index_size : ℝ) * sc.T ^ 4
        = 3 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * (sc.T ^ 4 * measure_index_size) := by ring
      _ ≤ 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * (sc.T ^ 10 * measure_index_size) := by
          gcongr
      _ = 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * measure_index_size := by ring
  have first_period_eq : 0 ≤ M := Nat.cast_nonneg _
  have h_loc_6795 : Real.log (∏ _α : AdmissibleScale Φ β r, (Q₂ : ℝ)) + Real.log (∏ _α : AdmissibleScale Φ β r, (h_loc_22155 : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.prod_const, Real.log_pow, Real.log_pow, Finset.card_univ]
    have hl : Real.log Q₂ + Real.log h_loc_22155 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by linarith
    have hT' : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc ((Fintype.card (AdmissibleScale Φ β r) : ℕ) : ℝ) * Real.log Q₂ + ((Fintype.card (AdmissibleScale Φ β r) : ℕ) : ℝ) * Real.log h_loc_22155
        = M * (Real.log Q₂ + Real.log h_loc_22155) := by rw [h_arg_5284]; ring
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) := by
          have hlo_200 : 0 ≤ Real.log Q₂ + Real.log h_loc_22155 := by
            have a1 : (1 : ℝ) ≤ Q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
            have a2 : (1 : ℝ) ≤ h_loc_22155 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
            have := Real.log_nonneg a1; have := Real.log_nonneg a2; linarith
          exact mul_le_mul hM hl hlo_200 hT'
      _ ≤ sc.T ^ (1 / 100 : ℝ) := small_rpow_product_le aev_102
  have specialize_rename_eq_aeval := complex_period_condition.invariant_family_comparison (Q' := fun _ => Q₂) (q' := fun _ => measure_index_size) aev_102 (some (projective_residue_finset v)) wed_100
    (2 * r : ℝ≥0) h_loc_8922 _ _ h_loc_17897 orbit_height h_loc_10529 h_ne_zero_353 hq'' h_loc_6795 hM
  have exists_normalized_moment_derivative := le_smul specialize_rename_eq_aeval (ρ⁻¹)
  have h_loc_20916 : (Q : ℝ) ≤ Q₂ := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) integral_base_eq) hQ₂
  have h_loc_2990 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)) h_loc_20916).trans h_loc_15614
  have h_loc_15190 : ∀ (γ : ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q) (α : AdmissibleScale Φ β r),
      (|complex_period_condition.lift γ α| : ℝ) * sc.T ^ 4 ≤ ((fun _ => Q₂) α : ℕ) := by
    intro γ α
    have height_cons_one_le_sum : (|complex_period_condition.lift γ α| : ℝ) ≤ Q := by
      simp only [complex_period_condition.lift, Int.cast_natCast]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (ZMod.val_lt (γ α)).le
    exact (mul_le_mul_of_nonneg_right height_cons_one_le_sum (by positivity)).trans hQ₂
  have rat_norm_inv_two_le_one : Real.log (∏ _α : AdmissibleScale Φ β r, (h_loc_22155 : ℝ)) + Real.log (∏ _α : AdmissibleScale Φ β r, (Q₂ : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by linarith [h_loc_6795]
  have hΓ : Real.log (Fintype.card (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hc : Fintype.card (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q) = Q ^ Fintype.card (AdmissibleScale Φ β r) := by
      simp [ScaledFiltrationCompatibility.Box, Fintype.card_pi, ZMod.card]
    rw [hc]
    push_cast
    rw [Real.log_pow]
    have h0 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q))
    have hT' : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc ((Fintype.card (AdmissibleScale Φ β r) : ℕ) : ℝ) * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) :=
          mul_le_mul hM (by linarith) h0 hT'
      _ ≤ sc.T ^ (1 / 100 : ℝ) := small_rpow_product_le aev_102
  have double_block_equiv_1 := complex_period_condition.invariant_family_shift_bound (q' := fun _ => Q₂) aev_102 (some (projective_residue_finset v)) (2 * r : ℝ≥0) h_loc_8922
    (Inv_100.smul ρ (Inv_100.wei_100 fun x => (J₂ x).toEquivariantApproximation.toInv_100)) (fun γ => complex_period_condition.lift γ) h_loc_15190 rat_norm_inv_two_le_one hΓ hM
  have has_deriv_at_linear_mul_difference := le_smul double_block_equiv_1 (ρ⁻¹)
  set x₂ := change_box_modulus (β := β) (some (projective_residue_finset v)) Q₂ (Inv_100.wei_100 fun x => (J₂ x).toEquivariantApproximation.toInv_100) with hx₂
  set joint_or_coordinate_function := change_box_modulus (β := β) (some (projective_residue_finset v)) measure_index_size (Inv_100.wei_100 fun x => (ζ x).toInv_100) with hxo
  set pa : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q) :=
    Inv_100.smul ρ⁻¹ (complex_period_condition.invariant_siegel_family ((coordinates_of_weight_operator β r : ℝ≥0) + (2 * r : ℝ≥0)) fun γ => complex_period_condition.lift γ) with hpa
  have h_loc_21462 : Le combine_residue_families_1 x₂ joint_or_coordinate_function _ := exists_normalized_moment_derivative
  have h_le_8625 : Le (fun Z γ => complex_period_condition.residue_translate Z (complex_period_condition.lift γ)) x₂ pa _ := has_deriv_at_linear_mul_difference
  have hc1 := le_add_right_1
    (action_le_reindex h_loc_21462 (snd_projection_condition (Φ := ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q)))
    (exi_108 Prod.fst (fst_satisfies_prime_condition (Φ := ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size)) pa)
  have h_loc_19040 : SquareCornerBounds (add (exi_108 Prod.fst (fst_satisfies_prime_condition (Φ := ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size)) pa)
      (exi_108 Prod.snd (snd_projection_condition (Φ := ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q)) joint_or_coordinate_function))
      (add (exi_108 Prod.snd (snd_projection_condition (Φ := ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q)) joint_or_coordinate_function)
      (exi_108 Prod.fst (fst_satisfies_prime_condition (Φ := ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size)) pa)) 0 := by
    intro X _
    show dist (_ ⊞₂ _) (_ ⊞₂ _) ≤ 0
    rw [binary_sum_comm, dist_self]
  have nor_101 := le_of_square_corner_bounds (le_add_right_1
    (action_le_reindex h_le_8625 (fst_satisfies_prime_condition (Φ := ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size)))
    (exi_108 Prod.snd (snd_projection_condition (Φ := ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q)) joint_or_coordinate_function)) h_loc_19040
  have hcomp := le_comp_add hc1 nor_101
  have exi_115 := hcomp.2 A (fun o => (B' o, Z o)) hU
  have hlift : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => complex_period_condition.lift (B' o)) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction B' := by
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => by simp only [h]) (fun ω ω' h => ?_)
    funext α
    have h1 := congrFun h α
    simp only [complex_period_condition.lift, Nat.cast_inj] at h1
    exact ZMod.val_injective _ h1
  have h_lt_505 : (ρ : ℝ≥0) ≠ 0 := by
    rw [h_loc_19799]; unfold scale_threshold; positivity
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (add (exi_108 Prod.snd (snd_projection_condition (Φ := ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q)) joint_or_coordinate_function)
      (exi_108 Prod.fst (fst_satisfies_prime_condition (Φ := ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size)) pa)).Y
        (fun o => (B' o, Z o)) = joint_or_coordinate_function.Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B' := by
    show joint_or_coordinate_function.Y (fun o => Z o) ⊞₂ pa.Y (fun o => B' o) = _
    congr 1
    show ρ⁻¹ • (((coordinates_of_weight_operator β r : ℝ≥0) + (2 * r : ℝ≥0)) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => complex_period_condition.lift (B' o)) = _
    have hsum : (coordinates_of_weight_operator β r : ℝ≥0) + (2 * r : ℝ≥0) = ρ := by rw [h_loc_19799]; push_cast [scale_threshold]; ring
    rw [hsum, smul_smul, inv_mul_cancel₀ h_lt_505, one_smul, hlift]
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings] at exi_115
  set V : characteristic_locus → (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q) × (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size) :=
    fun o => (B' o, Z o) with hV
  set X₁ : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂ :=
    fun o => complex_period_condition.residue_translate (combine_residue_families_1 (A o) (Z o)) (complex_period_condition.lift (B' o)) with hX₁
  set X₂ : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂ := fun o => combine_residue_families_1 (A o) (combine_residue_families_1 (B' o) (Z o)) with hX₂
  have h_loc_13590 : siegel_uniformization_1 X₁ := by
    have := siegel_uniformization_translate (A := A) (V := V) hU
      (fun d α => (((d.2 α).val : ℕ) : ZMod Q₂) + (((d.1 α).val : ℤ) : ZMod Q₂))
    convert this using 2 with o
    funext α
    simp only [X₁, V, complex_period_condition.residue_translate, combine_residue_families_1, complex_period_condition.lift, Pi.add_apply]
    ring
  have h_loc_21759 : siegel_uniformization_1 X₂ := by
    have := siegel_uniformization_translate (A := A) (V := V) hU (fun d α => (((combine_residue_families_1 d.1 d.2 α).val : ℕ) : ZMod Q₂))
    convert this using 2 with o
    funext α
    rfl
  have h_loc_10340 : siegel_uniformization_1 V := ((uniform_pair_iff (E := A) (E' := V)).1 hU).2.1
  have h_loc_18213 : ∀ α : AdmissibleScale Φ β r, siegel_uniformization_1 fun o => (B' o α, Z o α) := by
    let e : (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q) × (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size) ≃
        (∀ _ : AdmissibleScale Φ β r, ZMod Q × ZMod measure_index_size) :=
      { toFun := fun p α => (p.1 α, p.2 α)
        invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
        left_inv := fun p => rfl
        right_inv := fun f => rfl }
    have h1 : siegel_uniformization_1 fun o α => (B' o α, Z o α) := siegel_uniformization_1.comp h_loc_10340 (PrimeLocalAnalysis.uniform_fibers_of_equiv e)
    exact ((joint_iff_marginals_and_independence (E := fun α o => (B' o α, Z o α))).1 h1).1
  have hsub : ∀ o, X₁ o ≠ X₂ o → ∃ α, Q ≤ (B' o α).val + (Z o α).val := by
    intro o ho
    by_contra hn
    simp only [not_exists, not_le] at hn
    apply ho
    funext α
    have hz : (Z o α).val < Q := lt_of_lt_of_le (ZMod.val_lt _) (by exact_mod_cast h_arg_12079)
    have h_loc_20426 : (((Z o α).val : ZMod Q)).val = (Z o α).val := ZMod.val_natCast_of_lt hz
    have log_height_add_le_of_finrank_le : (B' o α + ((Z o α).val : ZMod Q)).val = (B' o α).val + (Z o α).val := by
      rw [ZMod.val_add_of_lt (by rw [h_loc_20426]; exact hn α), h_loc_20426]
    simp only [X₁, X₂, complex_period_condition.residue_translate, combine_residue_families_1, complex_period_condition.lift, log_height_add_le_of_finrank_le]
    push_cast
    ring
  have h_loc_1740 : thi_100 (fun o => X₁ o ≠ X₂ o) ≤ M * measure_index_size / Q := by
    calc thi_100 (fun o => X₁ o ≠ X₂ o) ≤ thi_100 (fun o => ∃ α, Q ≤ (B' o α).val + (Z o α).val) :=
          measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ α, thi_100 (fun o => Q ≤ (B' o α).val + (Z o α).val) := frame_mass_union_le_sum _
      _ ≤ ∑ _α : AdmissibleScale Φ β r, (measure_index_size : ℝ) / Q :=
          Finset.sum_le_sum fun α _ => ScaledFiltrationCompatibility.endpoint_order_condition.residue_carry_probability_le _ _ (h_loc_18213 α)
      _ = M * measure_index_size / Q := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_loc_15153 := analytic_matrix_bounds_smul_1 ρ⁻¹ (complex_period_condition.analytic_bounds_coordinate_factor (q' := fun _ => Q₂) (some (projective_residue_finset v)) (2 * r : ℝ≥0)
    (Inv_100.smul ρ (Inv_100.wei_100 fun x => (J₂ x).toEquivariantApproximation.toInv_100)) h_loc_10529)
  have h_ne_zero_368 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_le_4907 : 0 ≤ M * measure_index_size / Q := by positivity
  have hτ1 : M * measure_index_size / Q ≤ 1 := (div_le_one h_ne_zero_368).2 h_loc_1783
  have hm := h_loc_15153 X₁ X₂ h_loc_13590 h_loc_21759 _ h_le_4907 hτ1 h_loc_1740
  have h_le_7878 : ((ρ : ℝ≥0) : ℝ) = (scale_threshold β r : ℝ) := by rw [h_loc_19799]; rfl
  have h_lt_205 : (0 : ℝ) < (scale_threshold β r : ℝ) := by
    have : (0 : ℝ) < ((ρ : ℝ≥0) : ℝ) := by positivity
    rwa [h_le_7878] at this
  have hinv : ((ρ⁻¹ : ℝ≥0) : ℝ) = (scale_threshold β r : ℝ)⁻¹ := by rw [NNReal.coe_inv, h_le_7878]
  have hsum : ((coordinates_of_weight_operator β r : ℝ) + ((2 * (r : ℝ≥0) : ℝ≥0) : ℝ)) = (scale_threshold β r : ℝ) := by
    push_cast [scale_threshold]; ring
  rw [← h_arg_5284] at exi_115
  have hm' : dist (x₂.Y X₁) (x₂.Y X₂) ≤ 2 * int_to_lex_product (M * measure_index_size / Q) S := by
    refine hm.trans (le_of_eq ?_)
    rw [hinv, hsum]
    field_simp
    ring
  have h_loc_15145 : dist (x₂.Y A ⊞₂ (joint_or_coordinate_function.Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B'))
      (x₂.Y X₁ ⊞₂ (joint_or_coordinate_function.Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')) ≤
      2 * prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt M + 8 * int_to_lex_product (sc.T ^ (-3 : ℝ)) S + 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 / (scale_threshold β r : ℝ) := by
    refine exi_115.trans (le_of_eq ?_)
    rw [hinv, h_le_7878]
    field_simp
    ring
  have height_bound_scaled_monomial := dist_translate_scaled_sum (x₂.Y X₁) (joint_or_coordinate_function.Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') (x₂.Y X₂)
    (joint_or_coordinate_function.Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
  rw [dist_self, add_zero] at height_bound_scaled_monomial
  have h_loc_16003 := dist_triangle (x₂.Y A ⊞₂ (joint_or_coordinate_function.Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B'))
    (x₂.Y X₁ ⊞₂ (joint_or_coordinate_function.Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')) (x₂.Y X₂ ⊞₂ (joint_or_coordinate_function.Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B'))
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures
