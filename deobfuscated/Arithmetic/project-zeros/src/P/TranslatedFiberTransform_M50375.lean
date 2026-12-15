module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.IndependentFactorEstimate_M13521
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.TruncatedPairEstimate_M93615
public import P.TruncatedApproximationBound_M27565
public import P.ResidueCellShiftBound_M89852
public import P.UltrascaleErrorBounds_M37316
public import P.TruncatedProfileComparison_M47971
public import P.InvariantSiegelFamilyExt_M90428

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ModularAverages

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}

theorem translated_fiber_transform (n m : ℕ) [NeZero n] [NeZero m] :
    padic_coefficient_condition fun v : ZMod n × ZMod m => v.1 + ((v.2.val : ℕ) : ZMod n) := by
  intro c
  have e : {v : ZMod n × ZMod m // v.1 + ((v.2.val : ℕ) : ZMod n) = c} ≃ ZMod m :=
    { toFun := fun v => v.1.2
      invFun := fun x => ⟨(c - ((x.val : ℕ) : ZMod n), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, rfl⟩
        apply Subtype.ext
        simp
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

theorem valuation_matrix_pair_decomposition {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (θ : ℝ≥0) (ξ : Inv_100 w Γ) (y : Inv_100 w Δ)
    {V : characteristic_locus → Γ × Δ} (hV : siegel_uniformization_1 V) :
    mat_100 w.A.toNormalizedMeasureAction θ (ξ.Y (fun o => (V o).1) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2) ⊞₂
            y.Y (fun o => (V o).2) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1)) =
      ξ.Y (fun o => (V o).1) ⊞₂ y.Y (fun o => (V o).2) := by
  set A : characteristic_locus → Γ := fun o => (V o).1
  set X : characteristic_locus → Δ := fun o => (V o).2
  have h : siegel_uniformization_1 (exi_114 A X) := hV
  obtain ⟨hA, hX, hi⟩ := uniform_pair_iff.1 h
  have add_le_mul_add_div : ∀ (ξ₁ : Inv_100 w Γ) (y₁ p₁ : Inv_100 w Δ),
      ξ₁.Y A ⊞₂ (y₁.Y X ⊞₂ p₁.Y X) = (ξ₁.Y A ⊞₂ y₁.Y X) ⊞₂ p₁.Y X := fun ξ₁ y₁ p₁ =>
    (indep_dist_and_assoc (W := w.A.toNormalizedMeasureAction) hi (mem_polar_cone_of_action_eq_zero (ξ₁.mean A hA)) (ξ₁.fix A hA) (y₁.fix X hX)
      (p₁.fix X hX)).2
  have mul_pow_add_sq_le : ∀ (ξ₁ ξ₂ : Inv_100 w Γ) (y₁ y₂ : Inv_100 w Δ),
      (ξ₁.Y A ⊞₂ ξ₂.Y A) ⊞₂ (y₁.Y X ⊞₂ y₂.Y X) = (ξ₁.Y A ⊞₂ y₁.Y X) ⊞₂ (ξ₂.Y A ⊞₂ y₂.Y X) := by
    intro ξ₁ ξ₂ y₁ y₂
    have hm : (ξ₁.Y A ⊞₂ ξ₂.Y A).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.filtration_sum_projection, ξ₁.mean A hA, ξ₂.mean A hA, add_zero]
    exact ((polar_cone_of_indep (W := w.A.toNormalizedMeasureAction) hi (mem_polar_cone_of_action_eq_zero (ξ₁.mean A hA)) (mem_polar_cone_of_action_eq_zero (ξ₂.mean A hA))
      (mem_polar_cone_of_action_eq_zero hm) (ξ₁.fix A hA) (ξ₂.fix A hA) (y₁.fix X hX) (y₂.fix X hX)).2.2).symm
  have hs := independent_factor_estimate θ (φ := Prod.fst) (ψ := Prod.snd) (fun a b hab => by simpa using hab)
    (Inv_100.box ξ y) V hV hi (ξ.fix A hA) (y.fix X hX) (ξ.mean A hA) (y.mean X hX) rfl
  have hz : ∀ (Γ' : Type) [Fintype Γ'] (U : characteristic_locus → Γ'), (exists_bounded_local_ideal_expansion : Inv_100 w Γ').Y U = 0 := fun _ _ _ => rfl
  have e1 : ξ.Y A ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X ⊞₂ y.Y X ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A =
      (ξ.Y A ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A) ⊞₂ (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X ⊞₂ y.Y X) := by
    have a1 := add_le_mul_add_div ξ (Inv_100.differential_height_data_of_coordinates_2 θ) y
    have a2 := mul_pow_add_sq_le ξ (Inv_100.differential_height_data_of_coordinates_2 θ) (add (Inv_100.differential_height_data_of_coordinates_2 θ) y) exists_bounded_local_ideal_expansion
    simp only [hz, MetricCone.box_zero_eq_top] at a2
    change ξ.Y A ⊞₂ (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X ⊞₂ y.Y X) = (ξ.Y A ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ⊞₂ y.Y X at a1
    change (ξ.Y A ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A) ⊞₂ (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X ⊞₂ y.Y X) =
      (ξ.Y A ⊞₂ (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X ⊞₂ y.Y X)) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A at a2
    rw [← a1, a2]
  have e2 : (ξ.Y A ⊞₂ y.Y X ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X =
      (ξ.Y A ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A) ⊞₂ (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X ⊞₂ y.Y X) := by
    have evr_100 := mul_pow_add_sq_le ξ (Inv_100.differential_height_data_of_coordinates_2 θ) y exists_bounded_local_ideal_expansion
    simp only [hz, MetricCone.box_zero_eq_top] at evr_100
    change (ξ.Y A ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A) ⊞₂ y.Y X = (ξ.Y A ⊞₂ y.Y X) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A at evr_100
    have blm_100 := add_le_mul_add_div (add ξ (Inv_100.differential_height_data_of_coordinates_2 θ)) y (Inv_100.differential_height_data_of_coordinates_2 θ)
    change (ξ.Y A ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A) ⊞₂ (y.Y X ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) =
      ((ξ.Y A ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A) ⊞₂ y.Y X) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X at blm_100
    rw [← evr_100, ← blm_100, MetricCone.binary_sum_comm (y.Y X)]
  change mat_100 w.A.toNormalizedMeasureAction θ (ξ.Y A ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X ⊞₂ y.Y X ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A) = _
  rw [e1, ← e2]
  exact hs

theorem quadratic_error_le_next (hT : (10 : ℝ) ^ 5000 ≤ sc.T) :
    2 * neg_mul_error_bound sc 2 + √(sc.T ^ (1 / 100 : ℝ) * neg_mul_error_bound sc 2 +
      4 * neg_mul_error_bound sc 2 * √((sc.T ^ (1 / 100 : ℝ)) ^ 2 + sc.T ^ (1 / 100 : ℝ) * neg_mul_error_bound sc 2) + 4 * neg_mul_error_bound sc 2 ^ 2) ≤
      neg_mul_error_bound sc 3 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have e2 : neg_mul_error_bound sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold neg_mul_error_bound; norm_num
  have spe_100 : neg_mul_error_bound sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by unfold neg_mul_error_bound; norm_num
  set r : ℝ := sc.T ^ (-(91 / 1800 : ℝ)) with hr
  set k : ℝ := sc.T ^ (1 / 100 : ℝ) with hk
  set ε : ℝ := neg_mul_error_bound sc 2 with hε
  have hr0 : 0 ≤ r := by positivity
  have matrix_comparison_of_local_data : 0 ≤ k := by positivity
  have hε0 : 0 ≤ ε := by rw [e2]; positivity
  have h_le_3024 : k * ε = r ^ 2 := by
    rw [e2, hk, hr, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le, ← Real.rpow_add adj_101]
    norm_num
  have h_lt_963 : ε ≤ r := by
    rw [e2, hr]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hsq : √(k ^ 2 + k * ε) ≤ k + r := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [h_le_3024]
    nlinarith
  have combine_arithmetic_bounds : k * ε + 4 * ε * √(k ^ 2 + k * ε) + 4 * ε ^ 2 ≤ (4 * r) ^ 2 := by
    have h1 : 4 * ε * √(k ^ 2 + k * ε) ≤ 4 * ε * (k + r) := by gcongr
    have h2 : ε * r ≤ r * r := by gcongr
    nlinarith
  have scaled_root_bound : √(k * ε + 4 * ε * √(k ^ 2 + k * ε) + 4 * ε ^ 2) ≤ 4 * r := by
    rw [Real.sqrt_le_left (by positivity)]
    exact combine_arithmetic_bounds
  have abv_100 : (6 : ℝ) ≤ sc.T ^ (657 / 48600 : ℝ) := by
    have a1 : (6 : ℝ) ^ (100 : ℕ) ≤ sc.T := by
      refine le_trans ?_ hT
      calc (6 : ℝ) ^ (100 : ℕ) ≤ 10 ^ (100 : ℕ) := by gcongr; norm_num
        _ ≤ 10 ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have a2 : (6 : ℝ) = ((6 : ℝ) ^ (100 : ℕ)) ^ ((100 : ℕ) : ℝ)⁻¹ :=
      (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
    calc (6 : ℝ) = ((6 : ℝ) ^ (100 : ℕ)) ^ ((100 : ℕ) : ℝ)⁻¹ := a2
      _ ≤ sc.T ^ ((100 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) a1 (by positivity)
      _ ≤ sc.T ^ (657 / 48600 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h3 : 6 * r ≤ neg_mul_error_bound sc 3 := by
    have : neg_mul_error_bound sc 3 = r * sc.T ^ (657 / 48600 : ℝ) := by
      rw [spe_100, hr, ← Real.rpow_add adj_101]; norm_num
    rw [this]
    nlinarith
  calc 2 * ε + √(k * ε + 4 * ε * √(k ^ 2 + k * ε) + 4 * ε ^ 2) ≤ 2 * r + 4 * r := by gcongr
    _ = 6 * r := by ring
    _ ≤ neg_mul_error_bound sc 3 := h3

theorem two_moduli_scale_comparison {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂] {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ : sc.T⁻¹ ≤ θ) (h_le_5931 : θ ≤ 1) (hT : modular_divisibility_data_condition_1 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (MatrixParameterBounds : w.InvariantPairApproximation sc Q a) (coordinate_relation_set : w.InvariantPairApproximation sc Q (fun m μ => min (a m μ) θ)) (h_loc_6438 : w.InvariantPairApproximation sc Q (fun m μ => a m μ - θ))
    (h_arg_12063 : w.InvariantPairApproximation sc Q ((1 / 2 : ℝ≥0) • a)) (h_arg_976 : w.InvariantPairApproximation sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ))))
    (h_arg_11762 : w.InvariantPairApproximation sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ))))
    (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_le_3885 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_arg_9894 : w.InvariantPairApproximation sc Q₂ (fun m μ => min (a m μ) θ))
    {ζ : ResidueCellEstimate w sc q a} {h_arg_13010 : ResidueCellEstimate w sc q (fun m μ => min (a m μ) θ)}
    {h_arg_11793 : ResidueCellEstimate w sc q' (fun m μ => a m μ - θ)} {h_arg_8863 : ResidueCellEstimate w sc q (fun m μ => a m μ - θ)}
    {h_arg_10522 : ResidueCellEstimate w sc q ((1 / 2 : ℝ≥0) • a)} {h_arg_3883 : ResidueCellEstimate w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ)))}
    {h_arg_11529 : ResidueCellEstimate w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ)))}
    (hζ : ResidueMomentBounds ζ) (h_loc_3135 : ResidueMomentBounds h_arg_13010) (h_loc_11328 : ResidueMomentBounds h_arg_11793) (h_arg_10171 : ResidueMomentBounds h_arg_8863) (h_arg_5955 : ResidueMomentBounds h_arg_10522) (h_arg_11413 : ResidueMomentBounds h_arg_3883)
    (h_arg_12076 : ResidueMomentBounds h_arg_11529) {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o)) :
    dist (mat_100 w.A.toNormalizedMeasureAction θ (mat_100 w.A.toNormalizedMeasureAction 2 (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂
        θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X' ⊞₂ (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z ⊞₂ (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') ⊞₂
        θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z))
      (h_arg_13010.Y Z ⊞₂ h_arg_11793.Y X') ≤ neg_mul_error_bound sc 3 := by
  have hm := translated_fiber_transform q q'
  let y₀ : Inv_100 w (ZMod q × ZMod q') :=
    square_corner_bounds_map θ Prod.snd (exi_108 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hm ζ.toInv_100)
  let y₁ : Inv_100 w (ZMod q × ZMod q') :=
    square_corner_bounds_map θ Prod.snd (exi_108 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hm h_arg_13010.toInv_100)
  let y₂ : Inv_100 w (ZMod q × ZMod q') :=
    exi_108 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hm h_arg_8863.toInv_100
  let h_loc_5272 : Inv_100 w (ZMod q × ZMod q') := square_corner_bounds_map θ Prod.snd (exi_108 Prod.fst fst_satisfies_prime_condition h_arg_13010.toInv_100)
  let y₂' : Inv_100 w (ZMod q × ZMod q') := exi_108 Prod.snd snd_projection_condition h_arg_11793.toInv_100
  have hA : SquareCornerBounds y₀ (add y₁ y₂) (2 * neg_mul_error_bound sc 2) := fun V hV =>
    ModularMeasure_6.truncated_pair_estimate hT hQ h_loc_21966 hq MatrixParameterBounds coordinate_relation_set h_loc_6438 h_arg_12063 h_arg_976 h_arg_11762 hζ h_loc_3135 h_arg_10171 h_arg_5955 h_arg_11413 h_arg_12076
      (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
  have h₁ : SquareCornerBounds (exists_annihilator_mod_principal 1 Prod.fst Prod.snd y₁) h_loc_5272 (neg_mul_error_bound sc 2) := fun V hV =>
    ModularMeasure_6.truncated_approximation_bound h_le_5931 hT hQ h_loc_21966 hq coordinate_relation_set hQ₂ h_le_3885 h_arg_9894 h_loc_3135 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
  have h₂ : SquareCornerBounds (exists_annihilator_mod_principal 1 Prod.fst Prod.snd y₂) y₂' (neg_mul_error_bound sc 2) := fun V hV =>
    ModularMeasure_6.residue_cell_shift_bound hT hQ h_loc_21966 hq h_loc_6438 h_arg_10171 h_loc_11328 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
  have adj_101 : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have hε : 0 ≤ neg_mul_error_bound sc 2 := Real.rpow_nonneg adj_101 _
  have matrix_comparison_of_local_data : 0 ≤ sc.T ^ (1 / 100 : ℝ) := Real.rpow_nonneg adj_101 _
  set E : ℝ := 2 * neg_mul_error_bound sc 2 + √(sc.T ^ (1 / 100 : ℝ) * neg_mul_error_bound sc 2 +
      4 * neg_mul_error_bound sc 2 * √((sc.T ^ (1 / 100 : ℝ)) ^ 2 + sc.T ^ (1 / 100 : ℝ) * neg_mul_error_bound sc 2) + 4 * neg_mul_error_bound sc 2 ^ 2) with hE
  have hC : SquareCornerBounds (exists_annihilator_mod_principal 2 Prod.fst Prod.snd y₀) (add h_loc_5272 y₂') E := by
    intro V hV
    have hd : dist (y₁.Y V) (y₂.Y V) ^ 2 ≤ dist (h_loc_5272.Y V) (y₂'.Y V) ^ 2 + sc.T ^ (1 / 100 : ℝ) * neg_mul_error_bound sc 2 :=
      ModularMeasure_6.pair_approximation_truncate hθ h_le_5931 hT hQ h_loc_21966 hq MatrixParameterBounds coordinate_relation_set h_loc_6438 h_arg_12063 hQ₂ h_le_3885 h_arg_9894 h_loc_3135 h_arg_10171 h_loc_11328 h_arg_5955
        (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
    have hmid := FiniteResidueMeasure_2.square_corner_comparison_1 hε (mul_nonneg matrix_comparison_of_local_data hε) h₁ h₂ hV hd
    have hdl : dist (h_loc_5272.Y V) (y₂'.Y V) ≤ sc.T ^ (1 / 100 : ℝ) :=
      ModularMeasure_6.truncated_profile_comparison h_le_5931 hT hQ h_loc_21966 hq coordinate_relation_set h_loc_6438 h_loc_3135 h_loc_11328 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
    have h_le_7747 : dist (h_loc_5272.Y V) (y₂'.Y V) ^ 2 ≤ (sc.T ^ (1 / 100 : ℝ)) ^ 2 := pow_le_pow_left₀ dist_nonneg hdl 2
    have hB := SquareCornerBounds.exists_annihilator_mod_principal 2 Prod.fst Prod.snd hA V hV
    have hsq : dist ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd (add y₁ y₂)).Y V) ((add h_loc_5272 y₂').Y V) ^ 2 ≤
        sc.T ^ (1 / 100 : ℝ) * neg_mul_error_bound sc 2 +
          4 * neg_mul_error_bound sc 2 * √((sc.T ^ (1 / 100 : ℝ)) ^ 2 + sc.T ^ (1 / 100 : ℝ) * neg_mul_error_bound sc 2) + 4 * neg_mul_error_bound sc 2 ^ 2 := by
      refine hmid.trans ?_
      gcongr
    calc dist ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd y₀).Y V) ((add h_loc_5272 y₂').Y V)
        ≤ dist ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd y₀).Y V) ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd (add y₁ y₂)).Y V) +
          dist ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd (add y₁ y₂)).Y V) ((add h_loc_5272 y₂').Y V) := dist_triangle _ _ _
      _ ≤ E := add_le_add hB ((le_abs_self _).trans (Real.abs_le_sqrt hsq))
  have hF := SquareCornerBounds.global_bound_of_projective_image θ (SquareCornerBounds.square_corner_bounds_map θ Prod.fst hC) (fun o => (Z o, X' o)) h_loc_11117
  have key : dist (mat_100 w.A.toNormalizedMeasureAction θ (mat_100 w.A.toNormalizedMeasureAction 2 (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂
        θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X' ⊞₂ (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z ⊞₂ (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') ⊞₂
        θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z))
      ((global_bound_of_projective_image θ (square_corner_bounds_map θ Prod.fst (add h_loc_5272 y₂'))).Y (fun o => (Z o, X' o))) ≤ E := hF
  have hreg : (global_bound_of_projective_image θ (square_corner_bounds_map θ Prod.fst (add h_loc_5272 y₂'))).Y (fun o => (Z o, X' o)) = h_arg_13010.Y Z ⊞₂ h_arg_11793.Y X' :=
    valuation_matrix_pair_decomposition θ h_arg_13010.toInv_100 h_arg_11793.toInv_100 h_loc_11117
  rw [hreg] at key
  exact key.trans (quadratic_error_le_next hT.1)

end ExtendedRiemannHypothesis_1.ModularAverages
