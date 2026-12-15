module

public import P.SmallRangeSequence_M22798
public import P.DistLeOfRareResidueError_M97387
public import P.FiltrationLevelConditionBoundedFiltrat_M52114
public import P.MatrixFamilyPairingComm_M10674
public import P.ConfigurationMapNormalization_M98452
public import P.NonnegativeFamilyBoundMono_M12532
public import P.UniformFamilyIntegralBound_M08896
public import P.RationalPeriodUniformizationBound_M06866
public import P.NonnegativeFamilyBoundZero_M66618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ}
  (R : EquivariantArithmeticFamily w sc c B)

theorem ceil_pow_le_exp_decay {u : ℝ} (hu : 3 ≤ u) :
    u ^ 4 * (2 * (⌈u⌉₊ : ℝ) * u / u ^ 4) ^ ⌈u⌉₊ ≤ (Real.exp (-u) * u ^ 6) ^ 2 := by
  set k := ⌈u⌉₊ with hk
  have hu0 : 0 < u := by linarith
  have hku : u ≤ k := Nat.le_ceil u
  have val_151 : (k : ℝ) < u + 1 := Nat.ceil_lt_add_one hu0.le
  have intertwine_transformed_operator : Real.exp 2 ≤ 7.39 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have h_lt_71 := Real.exp_pos 2
  set v := 2 * (k : ℝ) * u / u ^ 4 * Real.exp 2 with wed_100
  have height_cons_one_le_sum : 0 ≤ v := by positivity
  have hvu : v * u ^ 2 = 2 * k * Real.exp 2 / u := by
    rw [wed_100]
    field_simp
  have h_loc_17347 : v * u ^ 2 ≤ 20 := by
    rw [hvu, div_le_iff₀ hu0]
    nlinarith
  have hsplit : 2 * (k : ℝ) * u / u ^ 4 = v * Real.exp (-2) := by
    rw [wed_100, mul_assoc (2 * (k : ℝ) * u / u ^ 4), ← Real.exp_add]
    norm_num
  have h_loc_4643 : v ^ k ≤ u ^ 8 := by
    by_cases h_le_6587 : 20 ≤ u ^ 2
    · have hv1 : v ≤ 1 := by nlinarith
      exact (pow_le_one₀ height_cons_one_le_sum hv1).trans (one_le_pow₀ (by linarith))
    · push_neg at h_le_6587
      have h_le_1313 : u ≤ 5 := by nlinarith
      have h_le_7234 : k ≤ 5 := Nat.ceil_le.2 (by exact_mod_cast h_le_1313)
      have h_loc_102 : 0 ≤ u ^ 2 - 9 := by nlinarith
      have h_loc_10463 : v ≤ u := by nlinarith [mul_nonneg height_cons_one_le_sum h_loc_102]
      exact (pow_le_pow_left₀ height_cons_one_le_sum h_loc_10463 k).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have h_le_6272 : Real.exp (-2) ^ k ≤ Real.exp (-2 * u) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hrhs : (Real.exp (-u) * u ^ 6) ^ 2 = Real.exp (-2 * u) * u ^ 12 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    ring_nf
  rw [hsplit, mul_pow, hrhs]
  have h_le_3502 : 0 ≤ v ^ k := pow_nonneg height_cons_one_le_sum k
  have he0 : 0 ≤ Real.exp (-2) ^ k := pow_nonneg (Real.exp_pos _).le k
  have h_lt_332 : 0 ≤ u ^ 4 := by positivity
  calc u ^ 4 * (v ^ k * Real.exp (-2) ^ k) ≤ u ^ 4 * (u ^ 8 * Real.exp (-2 * u)) := by gcongr
    _ = Real.exp (-2 * u) * u ^ 12 := by ring

theorem filtration_entropy_scale_bound {m q : ℕ} [NeZero q] {a : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q)
    {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) (hm : (Fintype.card w.D : ℝ) * m * Real.log sc.Y ≤ sc.T ^ (1 / 4 : ℝ))
    (nor_101 : 2 ≤ c) :
    BoundedProductRing w.toExt (√sc.T) ((sc.e + Real.exp (-(sc.T ^ (1 / 4 : ℝ)))) * sc.T ^ 2) (R.pow_100 a q X) := by
  classical
  have hT := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have he0 := sc.ramification_index_pos
  set u : ℝ := sc.T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg adj_101.le _
  have h_lt_332 : u ^ 4 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have hu3 : 3 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h2 : u ^ 2 < 9 := by nlinarith
    have h4 : u ^ 4 < 81 := by nlinarith [sq_nonneg u]
    linarith
  obtain ⟨-, hIn, hn⟩ := ArithmeticVolume_6.configuration_map_normalization ha
  obtain ⟨-, -, h_loc_22551⟩ := ArithmeticVolume_6.depth_approximation_condition R ha hq hX
  obtain ⟨P, hP, hQ⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists _ h_loc_22551 (by norm_num)
  rw [hn] at hQ
  have hSp : P ∈ w.GermExpressionBound := hIn hP
  have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
  obtain ⟨E, hE⟩ := ArithmeticVolume_6.residue_value_ne_base hc ha hq hX P hP
  have h_loc_22855 : siegel_uniformization_1 (fun o i => E i o) := by convert hE.1
  have hd : dist (w.dist_le_of_rare_residue_error P (R.pow_100 a q X)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E) ≤ sc.e :=
    hQ E (com_125.Field.Quantitative_1.AdelicResidues.prime_power_approximation_mono w hE (show sc.τ / 4 ≤ sc.τ by linarith [sc.tau_pos]))
  obtain ⟨-, -, g, -, -, h_mem_1067⟩ := id ha
  have hst : ∀ i : Unit × (L ≃ₐ[ℚ] L), nonnegative_function_family_bound m (a i.2) := fun i => (h_mem_1067 i.2).1
  have hnm := w.exists_derivation_over_algebraic_extension.uniform_family_integral_bound P h7 hst (ϱ := 1) (fun i μ _ => (h_mem_1067 i.2).2.2 0 μ) h_loc_22855
  have hcard : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) ≤ Fintype.card w.D := by
    have h := FieldDistribution_1.fiber_card_mul_image_card_le (w := w)
    rw [Finset.card_univ] at h
    rw [Fintype.card_prod, Fintype.card_unit, one_mul]
    exact_mod_cast h
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.one_lt.le
  have h_le_5078 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
  have h_le_110 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (sc.exists_computable_growth_exponent P hP).2
  have hsq : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) * m * Real.log ((P : ℕ) : ℝ) ≤ u :=
    le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg m)) h_le_110 h_le_5078 (by positivity)) hm
  have hσ : isi_100 (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E) ≤ √u := by
    refine hnm.trans ?_
    rw [NNReal.coe_one, one_mul]
    exact Real.sqrt_le_sqrt hsq
  have hsub : filtration_integrability_condition (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E) := by
    rw [w.exists_derivation_over_algebraic_extension.integral_span_estimate P h7]
    exact com_125.Field.Quantitative_1.filtration_integrability_map _ fun k => Cone.even_moment_double_factorial_bound (w.exists_derivation_over_algebraic_extension.sys P h7) hst h_loc_22855 k
  set x := w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E with hx
  set a0 : ℝ≥0 := ⟨√sc.T, Real.sqrt_nonneg _⟩ with h_arg_2760
  have ball_subset_of_local_bounds : (a0 : ℝ) = √sc.T := rfl
  have ha0 : 0 < a0 := by
    rw [← NNReal.coe_pos, ball_subset_of_local_bounds]
    exact Real.sqrt_pos.2 adj_101
  have val_151 : 1 ≤ ⌈u⌉₊ := Nat.lt_ceil.2 (by norm_num; linarith)
  have h1 := hsub.dist_sq_approx_le_pow hσ ha0 val_151
  rw [ball_subset_of_local_bounds, Real.sq_sqrt adj_101.le, Real.sq_sqrt hu0, ← h_lt_332] at h1
  have h2 := h1.trans (ceil_pow_le_exp_decay hu3)
  have hc0 : 0 ≤ Real.exp (-u) * u ^ 6 := by positivity
  have htail : dist x (x.prime_weight_bound_of_uniform_estimate a0) ≤ Real.exp (-u) * u ^ 6 := by
    nlinarith [dist_nonneg (x := x) (y := x.prime_weight_bound_of_uniform_estimate a0)]
  set y := R.pow_100 a q X with hy
  have h_loc_11455 : dist y (y.prime_weight_bound_of_uniform_estimate a0) = dist (w.dist_le_of_rare_residue_error P y) ((w.dist_le_of_rare_residue_error P y).prime_weight_bound_of_uniform_estimate a0) := by
    have h1 := Mri_100.dist_truncate_sq a0 y
    have h2 := Mri_100.dist_truncate_sq a0 (w.dist_le_of_rare_residue_error P y)
    rw [w.residue_transform_preserves_level hSp] at h2
    have hsq : dist y (y.prime_weight_bound_of_uniform_estimate a0) ^ 2 = dist (w.dist_le_of_rare_residue_error P y) ((w.dist_le_of_rare_residue_error P y).prime_weight_bound_of_uniform_estimate a0) ^ 2 := by rw [h1, h2]
    have d1 := dist_nonneg (x := y) (y := y.prime_weight_bound_of_uniform_estimate a0)
    have d2 := dist_nonneg (x := w.dist_le_of_rare_residue_error P y) (y := (w.dist_le_of_rare_residue_error P y).prime_weight_bound_of_uniform_estimate a0)
    apply le_antisymm <;> nlinarith
  have hl : dist (x.prime_weight_bound_of_uniform_estimate a0) ((w.dist_le_of_rare_residue_error P y).prime_weight_bound_of_uniform_estimate a0) ≤ sc.e := by
    have := (Mri_100.lipschitz_scaled_projection a0).dist_le_mul x (w.dist_le_of_rare_residue_error P y)
    rw [NNReal.coe_one, one_mul] at this
    exact this.trans ((dist_comm x (w.dist_le_of_rare_residue_error P y)).trans_le hd)
  have h_le_3629 : dist y (y.prime_weight_bound_of_uniform_estimate a0) ≤ 2 * sc.e + Real.exp (-u) * u ^ 6 := by
    rw [h_loc_11455]
    calc dist (w.dist_le_of_rare_residue_error P y) ((w.dist_le_of_rare_residue_error P y).prime_weight_bound_of_uniform_estimate a0)
        ≤ dist (w.dist_le_of_rare_residue_error P y) x + dist x (x.prime_weight_bound_of_uniform_estimate a0) + dist (x.prime_weight_bound_of_uniform_estimate a0) ((w.dist_le_of_rare_residue_error P y).prime_weight_bound_of_uniform_estimate a0) :=
          dist_triangle4 _ _ _ _
      _ ≤ sc.e + Real.exp (-u) * u ^ 6 + sc.e := by gcongr
      _ = 2 * sc.e + Real.exp (-u) * u ^ 6 := by ring
  refine ⟨y.prime_weight_bound_of_uniform_estimate a0, filtration_level_of_weight_bound a0 y, h_le_3629.trans ?_⟩
  rw [← h_lt_332]
  have hx0 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have h_loc_23024 : 1 ≤ u ^ 6 := one_le_pow₀ (by linarith)
  have hu2 : 9 ≤ u ^ 2 := by nlinarith
  have h_le_8244 : 9 * u ^ 6 ≤ u ^ 8 := by
    have h := mul_le_mul_of_nonneg_left hu2 (pow_nonneg hu0 6)
    linarith
  have h_loc_9582 : sc.e * (9 * u ^ 6) ≤ sc.e * u ^ 8 := mul_le_mul_of_nonneg_left h_le_8244 he0.le
  have h_loc_102 : sc.e * 1 ≤ sc.e * u ^ 6 := mul_le_mul_of_nonneg_left h_loc_23024 he0.le
  have hlo_156 : Real.exp (-u) * u ^ 6 ≤ Real.exp (-u) * u ^ 8 := mul_le_mul_of_nonneg_left (by linarith) hx0
  have h_loc_12107 : (u ^ 4) ^ 2 = u ^ 8 := by ring
  rw [h_loc_12107]
  linarith

theorem bounded_product_ring_valuation_matrix {Δ : Type} [Fintype Δ] {Z : characteristic_locus → Δ} (int_109 : Loc Z) (hH : H Z ≤ sc.T ^ (1 / 4 : ℝ))
    (he : Real.exp (-(sc.T ^ (1 / 4 : ℝ))) ≤ sc.e) :
    BoundedProductRing w.toExt (√sc.T) (sc.e * sc.T ^ 2) (witt_lift_matrix_condition w.W Z) := by
  have hT := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  set u : ℝ := sc.T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg adj_101.le _
  have h_lt_332 : u ^ 4 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have hu3 : 3 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h2 : u ^ 2 < 9 := by nlinarith
    have h4 : u ^ 4 < 81 := by nlinarith [sq_nonneg u]
    linarith
  have h_le_6175 := local_value_sq_eq (W := w.W) int_109
  have hσ : isi_100 (witt_lift_matrix_condition w.W Z) ≤ √u := by
    have h2 : isi_100 (witt_lift_matrix_condition w.W Z) ^ 2 ≤ u := by rw [h_le_6175]; exact hH
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h2)
  set a : ℝ≥0 := ⟨√sc.T, Real.sqrt_nonneg _⟩ with ha
  have ball_subset_of_local_bounds : (a : ℝ) = √sc.T := rfl
  have ha0 : 0 < a := by
    rw [← NNReal.coe_pos, ball_subset_of_local_bounds]
    exact Real.sqrt_pos.2 adj_101
  have val_151 : 1 ≤ ⌈u⌉₊ := Nat.lt_ceil.2 (by norm_num; linarith)
  have h1 := (integrable_of_local_condition (W := w.W) int_109).dist_sq_approx_le_pow hσ ha0 val_151
  rw [ball_subset_of_local_bounds, Real.sq_sqrt adj_101.le, Real.sq_sqrt hu0, ← h_lt_332] at h1
  have h2 := h1.trans (ceil_pow_le_exp_decay hu3)
  have hd := dist_nonneg (x := witt_lift_matrix_condition w.W Z) (y := (witt_lift_matrix_condition w.W Z).prime_weight_bound_of_uniform_estimate a)
  have hc0 : 0 ≤ Real.exp (-u) * u ^ 6 := by positivity
  have hfin : Real.exp (-u) * u ^ 6 ≤ sc.e * sc.T ^ 2 := by
    rw [← h_lt_332]
    have h_le_4208 : u ^ 6 ≤ u ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have abv_100 : Real.exp (-u) * u ^ 6 ≤ sc.e * u ^ 6 := mul_le_mul_of_nonneg_right he (by positivity)
    have h_loc_9582 : sc.e * u ^ 6 ≤ sc.e * u ^ 8 := mul_le_mul_of_nonneg_left h_le_4208 sc.ramification_index_pos.le
    have hsq : (u ^ 4) ^ 2 = u ^ 8 := by ring
    rw [hsq]
    linarith
  refine ⟨(witt_lift_matrix_condition w.W Z).prime_weight_bound_of_uniform_estimate a, filtration_level_of_weight_bound a _, ?_⟩
  nlinarith

theorem bounded_product_add {ρ ρ' o o' : ℝ} {y z : w.W.M.F} (hy : BoundedProductRing w.toExt ρ o y) (hz : BoundedProductRing w.toExt ρ' o' z) :
    BoundedProductRing w.toExt (ρ + ρ') (o + o') (y ⊞₂ z) := by
  obtain ⟨y', h_arg_13517, h_loc_14963⟩ := hy
  obtain ⟨z', h_arg_5656, h_diff_64⟩ := hz
  exact ⟨y' ⊞₂ z', h_arg_13517.box h_arg_5656, (dist_translate_scaled_sum y z y' z').trans (add_le_add h_loc_14963 h_diff_64)⟩

theorem bounded_product_smul {ρ o : ℝ} {y : w.W.M.F} {κ : ℝ≥0} (hκ : κ ≤ 1) (hy : BoundedProductRing w.toExt ρ o y) :
    BoundedProductRing w.toExt ρ o (κ • y) := by
  obtain ⟨y', h_arg_13517, h_loc_14963⟩ := hy
  have hm1 : paired_integrals_eq_diagonal (w.W.M.Sub Unit) = 1 := w.W.mass
  have hρ : 0 ≤ ρ := h_arg_13517.nonneg_of_filtration_level hm1
  refine ⟨κ • y', (h_arg_13517.smul κ).mono ?_, ?_⟩
  · have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
    nlinarith [κ.coe_nonneg]
  · rw [MetricCone.dist_smul_smul]
    have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
    have hd := dist_nonneg (x := y) (y := y')
    nlinarith [κ.coe_nonneg]

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
