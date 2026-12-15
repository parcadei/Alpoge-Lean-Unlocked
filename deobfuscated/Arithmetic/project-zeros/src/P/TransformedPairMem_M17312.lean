module
public import P.FiniteMeasureScaleBounds_M03453
public import P.WittCompletionMono_M69283
public import P.DistFinsetSumLe_M17271
public import P.InvariantFamilyComparison_M94936
public import P.UniformizationOfBijectiveAction_M14048
public import P.SiegelUniformizationFstOfProd_M67785
public import P.LatticePointZeroOne_M61340
public import P.WittBoundOfCartierImage_M57540
public import P.OperatorCoordinateWeightLeOne_M04210
public import P.DecayLeTwiceError_M12590
public import P.FiniteIndexBoundsMono_M22007

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteProbability_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1
open Ari_102.PrimeLocalAnalysis.FiniteMeasureModels ExtendedRiemannHypothesis_1.FiniteMetricBounds

def finite_measure_condition_27 : Prop :=
  ∃ c : ℕ, ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C → ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {q q₁ q' q₁' measure_index_size : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] [NeZero q₁'] [NeZero measure_index_size]
    {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate} {k₀ : ℤ} {D R o ν lo U δ δ₁ S Λ e base_point_free_affine_embedding_principle S₁ hle_112 z : ℝ} {R₀ R' : ℕ}
    {Θ h_arg_10194 US zc : ℝ},
    FiniteScaleParameters h η β r k₀ → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc →
    ∀ s : matrix_family_prime_weight_condition.RootScaleBounds w sc h η β r Φ q q₁ h_loc_23096 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    FiniteIndexData.SeparatedScaleBounds base_point_free_affine_embedding_principle S₁ hle_112 → Real.log q ≤ z → 1 ≤ z →
    scale_by_seven_fifths h * scale_threshold β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (coordinates_of_weight_operator β r + 1) + C * Real.sqrt (coordinates_of_weight_operator β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * scale_threshold β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (coordinates_of_weight_operator β r + 1) ≤ S₁ → scale_threshold β r * (coordinates_of_weight_operator β r + 1) ^ 2 * D ≤ base_point_free_affine_embedding_principle / 10 ^ 10 →
    FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc δ δ₁ o e Λ →
    (measure_index_size : ℝ) * sc.T ^ 4 ≤ q' → 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * measure_index_size ≤ q₁' → (q₁' : ℝ) ≤ q →
    Real.log (∏ _x : AdmissibleScale Φ β r, (q : ℝ)) ≤ S →
    Real.log (∏ _x : AdmissibleScale Φ β r, (q : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) →
    scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2 + 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ h_loc_21672 : ∀ x : AdmissibleScale Φ β r, ResidueCellEstimate w sc q₁' ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η), (∀ x, prime_power_residue_family_condition.ResidueMomentBounds (h_loc_21672 x)) →
    ∀ ε : ℝ, Le combine_residue_families_1 (admissible_scale_preimage_shear (β := β) s.y) (Inv_100.wei_100 fun x => (h_loc_21672 x).toInv_100) ε →
      Le combine_residue_families_1 (change_siegel_modulus h q' R₀ (admissible_scale_preimage_shear (β := β) s.y)) (change_siegel_modulus h measure_index_size R' (Inv_100.wei_100 fun x => (h_loc_21672 x).toInv_100))
        (ε + (C₀ * prime_power_residue_family_condition.neg_mul_error_bound sc 8 + C₀ * Real.sqrt (coordinates_of_weight_operator β r + 1) * o + C₀ * hle_112 +
          C₀ * (coordinates_of_weight_operator β r + 1) * (e + Λ * com_125.int_to_lex_product (sc.T ^ (-3 : ℝ)) S)) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)))

set_option maxHeartbeats 800000 in
theorem transformed_pair_mem : finite_measure_condition_27 := by
  obtain ⟨isa_101, hA⟩ := exists_admissible_scale_exponent
  obtain ⟨intermediate_field_matrix_condition_8, h_le_5776, intermediate_field_matrix_2⟩ := ExponentialMoments.scaled_box_filtration_bound
  refine ⟨max isa_101 2, 20 * intermediate_field_matrix_condition_8 + 200, ?_⟩
  intro C hC w sc h η β r Φ _ _ q q₁ q' q₁' measure_index_size _ _ _ _ _ h_loc_23096 k₀ D R o ν lo U δ δ₁ S Λ e base_point_free_affine_embedding_principle S₁ hle_112 z R₀ R'
    Θ h_arg_10194 US zc hN hT s hq h_loc_2425 h_loc_4634 hz coordinate_height_bound_one hR₀ h_arg_14022 hS₁ hD h_le_8075 h_loc_22326 h_mem_1130 h_loc_7597 h_loc_16225 h_loc_2808 h_le_4124 h_loc_13186 h_loc_21672 h_mem_989
    ε hε
  have env := h_le_8075.env
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  by_cases first_period_eq : Fintype.card (AdmissibleScale Φ β r) = 0
  · have hE : IsEmpty (AdmissibleScale Φ β r) := Fintype.card_eq_zero_iff.mp first_period_eq
    rw [first_period_eq, Nat.cast_zero, Real.sqrt_zero, mul_zero, add_zero]
    have hsub : ∀ {m : ℕ} (a b : ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => m), a = b := fun a b =>
      funext fun x => hE.elim x
    refine ⟨fun d => ⟨fun a b _ => hsub a b, fun b => ⟨b, hsub _ _⟩⟩, fun A X h_le_5470 => ?_⟩
    have hA' : (fun o => combine_residue_families_1 (A o) (X o)) = A := funext fun o => hsub _ _
    rw [hA', dist_self]
    let E : (ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => q') × ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => measure_index_size)) ≃
        (ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => q) × ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => q₁')) :=
      { toFun := fun _ => (fun x => hE.elim x, fun x => hE.elim x)
        invFun := fun _ => (fun x => hE.elim x, fun x => hE.elim x)
        left_inv := fun p => Prod.ext (hsub _ _) (hsub _ _)
        right_inv := fun p => Prod.ext (hsub _ _) (hsub _ _) }
    have hU := siegel_uniformization_comp_equiv h_le_5470 E
    have h0 := hε.2 (fun o => (E (A o, X o)).1) (fun o => (E (A o, X o)).2) hU
    exact le_trans dist_nonneg h0
  have hM1 : (1 : ℝ) ≤ Fintype.card (AdmissibleScale Φ β r) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr first_period_eq
  have nor_101 : 2 ≤ max isa_101 2 := le_max_right _ _
  have h_ne_zero_1056 := hN.beta_condition
  have h_le_1699 : β ≤ 1 := by linarith [hN.beta_le_one_twentieth]
  have h_le_6772 : (20 : ℝ) ≤ Θ := by
    have : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ h_ne_zero_1056]; linarith [hN.beta_le_one_twentieth]
    linarith [h_le_8075.one_div_beta_le]
  have h_le_2145 : Θ ^ 2 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) nor_101) env.power_le_tensor_height
  have h_le_8536 : Θ ≤ Θ ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have h_le_5903 : 2 * Θ ≤ Θ ^ 2 := by
    have h1 : 2 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : Θ ^ 2 = Θ * Θ := by ring
    linarith
  have h_loc_2794 : sc.T ≤ h := le_trans (le_self_pow₀ pol_110 (by omega)) env.cubic_splitting_bound
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have h_le_4404 : 2 * (r : ℝ) ≤ coordinates_of_weight_operator β r := by
    have h1 : 60 * (r : ℝ) / β ≤ (coordinates_of_weight_operator β r : ℝ) := by unfold coordinates_of_weight_operator; exact Nat.le_ceil _
    have h2 : 60 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ h_ne_zero_1056]
      have := mul_le_mul_of_nonneg_left h_le_1699 (by linarith : (0 : ℝ) ≤ 60 * r)
      linarith
    linarith
  have hρ : (scale_threshold β r : ℝ) = coordinates_of_weight_operator β r + 2 * r := by simp [scale_threshold]
  have h_le_5827 : (1 : ℝ) ≤ scale_threshold β r := by rw [hρ]; linarith
  have h_le_2761 : (coordinates_of_weight_operator β r : ℝ) + 2 * r ≤ sc.T := by linarith [h_le_8075.weight_coordinate_le_theta]
  have h_ne_zero_529 : (0 : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) := Nat.cast_nonneg _
  have h_loc_16679 : scale_by_seven_fifths h = 7 / 5 * h := rfl
  have h_ne_zero_861 : 0 < scale_by_seven_fifths h * (scale_threshold β r : ℝ) := by
    rw [h_loc_16679]; have := hN.h_pos; positivity
  have ht := Real.coe_toNNReal (scale_by_seven_fifths h * (scale_threshold β r : ℝ)) h_ne_zero_861.le
  obtain ⟨t, h_arg_10601⟩ : ∃ t : ℝ≥0, t = Real.toNNReal (scale_by_seven_fifths h * (scale_threshold β r : ℝ)) := ⟨_, rfl⟩
  rw [← h_arg_10601] at ht
  have h_loc_10696 : sc.T ≤ (t : ℝ) := by
    rw [ht, h_loc_16679]
    have h1 := mul_le_mul_of_nonneg_left h_le_5827 hN.h_pos.le
    have h2 : 0 ≤ h * (scale_threshold β r : ℝ) := mul_nonneg hN.h_pos.le (by linarith)
    linarith
  have exc_101 : (0 : ℝ) < (t : ℝ) := by linarith
  have h_ne_zero_1091 : 0 < t := by exact_mod_cast exc_101
  have h_ne_zero_1227 : (0 : ℝ) < q' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q'))
  have h_loc_23665 : (0 : ℝ) < q₁' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁'))
  have h_loc_10235 : (q' : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ 4 ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (by linarith)) (one_le_pow₀ pol_110)
    have h2 := mul_le_mul_of_nonneg_right h1 h_ne_zero_1227.le
    linarith
  have hq3 : 3 ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) * (measure_index_size : ℝ) * sc.T ^ 4 ≤ q₁' := by
    have neg_three_quarters_lt_im : (3 : ℝ) ^ coordinates_of_weight_operator β r ≤ 4 ^ coordinates_of_weight_operator β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h_le_7523 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ pol_110 (by norm_num)
    have h_loc_13511 : (0 : ℝ) ≤ measure_index_size := Nat.cast_nonneg _
    calc 3 ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) * (measure_index_size : ℝ) * sc.T ^ 4
        ≤ 4 ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) * (measure_index_size : ℝ) * sc.T ^ 10 := by gcongr
      _ = 4 ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) * sc.T ^ 10 * measure_index_size := by ring
      _ ≤ q₁' := h_mem_1130
  have h_le_110 : Real.log (∏ _x : AdmissibleScale Φ β r, (q' : ℝ)) ≤ Real.log (∏ _x : AdmissibleScale Φ β r, (q : ℝ)) :=
    Real.log_le_log (by simp only [Finset.prod_const]; positivity)
      (by simp only [Finset.prod_const]; exact pow_le_pow_left₀ h_ne_zero_1227.le h_loc_10235 _)
  have exh_100 := add_le_ultrascale_power hT h_le_110 h_loc_2808
  have h_loc_3603 : Real.log q ≤ sc.T := by linarith [h_le_8075.valuation_bound_of_transcendental_ratio]
  have h_loc_1378 : Real.log q₁' ≤ sc.T := le_trans (Real.log_le_log h_loc_23665 h_loc_7597) h_loc_3603
  have hMod := analytic_matrix_bounds_estimate (β := β) h_le_8075.lambda_nonneg h_le_8075.nonneg_of_box_bound s.mod
  have wed_100 : ∀ i : Fin 3, ∀ u : ℤ, some (projective_residue_finset i) = some u → |u| ≤ 2 := by
    intro i u hu
    cases Option.some.inj hu
    fin_cases i <;> simp [projective_residue_finset]
  have h_loc_994 : ∀ i : Fin 3, Le combine_residue_families_1 (change_box_modulus (β := β) (some (projective_residue_finset i)) q' (admissible_scale_preimage_shear (β := β) s.y))
      (change_box_modulus (β := β) (some (projective_residue_finset i)) measure_index_size (Inv_100.wei_100 fun x => (h_loc_21672 x).toInv_100))
      (ε + ((coordinates_of_weight_operator β r : ℝ) + 1) * e + ((coordinates_of_weight_operator β r : ℝ) + 1) * Λ * com_125.int_to_lex_product (sc.T ^ (-3 : ℝ)) S +
        prime_power_residue_family_condition.neg_mul_error_bound sc 5) := fun i =>
    residue_moduli_comparison hT hN.one_le_rank h_le_2761 _ _ hε hMod h_loc_16225 h_loc_22326 hq3 exh_100 env.step_bound _ (wed_100 i)
  have h_le_6926 : intermediate_field_matrix_condition_8 ≤ C := by linarith
  have h_le_1001 := h_le_8075.offset_nonneg
  have h_loc_20382 : (0 : ℝ) ≤ S₁ := by linarith [h_loc_4634.power_lower_bound]
  have h_loc_7191 := mul_bound_of_le h_le_5776 h_le_6926 (by linarith) (by linarith) h_loc_20382 hS₁
  have hy0 : 0 ≤ C * Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * (o + 1) := by
    have : 0 ≤ C := by linarith
    positivity
  have h_loc_13880 : scale_by_seven_fifths h * (scale_threshold β r : ℝ) *
      (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) *
        ((coordinates_of_weight_operator β r : ℝ) + 1) + C * Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * (o + 1)) + 2 ≤ R₀ := hR₀
  have h_loc_4983 := mul_le_div_of_affine_bound h_le_5776 h_le_6926 h_ne_zero_861 (by linarith) hy0 (Nat.cast_nonneg R₀) h_loc_13880
  rw [← ht] at h_loc_4983
  have h_le_8225 : 0 ≤ hle_112 := le_trans (by have := h_loc_4634.power_lower_bound; positivity) h_loc_4634.inv_scale_le
  have h_le_8698 : 0 ≤ intermediate_field_matrix_condition_8 * (Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * (o + hle_112)) := by positivity
  have h_le_7807 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := Real.rpow_nonneg adj_101.le _
  have h_loc_11378 : ∀ i : Fin 3, wit_102 (change_box_modulus (β := β) (some (projective_residue_finset i)) q' (admissible_scale_preimage_shear (β := β) s.y))
      ((R₀ : ℝ) / (t : ℝ)) (intermediate_field_matrix_condition_8 * (Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * (o + hle_112)) + prime_power_residue_family_condition.neg_mul_error_bound sc 6) := fun i =>
    witt_completion_mono (intermediate_field_matrix_2 hN s.rat h_le_1001 h_loc_4634 hz coordinate_height_bound_one h_loc_7191 hD h_loc_4983 i) (le_add_of_nonneg_right h_le_7807)
  have differential_eq : sc.G ^ 2 ≤ (R' : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ exc_101, ht]
    have h1 : sc.G ^ 2 * (scale_by_seven_fifths h * (scale_threshold β r : ℝ)) = scale_by_seven_fifths h * (scale_threshold β r : ℝ) * sc.G ^ 2 := by ring
    linarith
  have hyR : ∀ i : Fin 3, wit_102 (change_box_modulus (β := β) (some (projective_residue_finset i)) measure_index_size (Inv_100.wei_100 fun x => (h_loc_21672 x).toInv_100))
      ((R' : ℝ) / (t : ℝ)) (intermediate_field_matrix_condition_8 * (Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * (o + hle_112)) + prime_power_residue_family_condition.neg_mul_error_bound sc 6) := fun i =>
    witt_completion_mono (FiniteTypeMeasure_2.finite_index_bounds_mono (hA hN (h_le_8075.mono (le_max_left _ _)) h_loc_1378 h_loc_21672 h_mem_989 i) differential_eq)
      (le_add_of_nonneg_left h_le_8698)
  have h_loc_11649 := FiniteIndexData.indexed_action_comparison projective_residue_finset_injective lattice_point_zero_one (by norm_num) h_ne_zero_1091 h_loc_994 h_loc_11378 hyR
  have hcard : (Fintype.card (AdmissibleScale Φ β r) : ℝ) =
      Fintype.card (Φ × Fin (r + 1)) * ((coordinates_of_weight_operator β r : ℝ) + 1) := by
    simp [AdmissibleScale, Fintype.card_prod, Fintype.card_fin]
  have hm1 : 1 ≤ Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hM1
  have hΦ : (1 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := by
    have h0 : Fintype.card (Φ × Fin (r + 1)) ≠ 0 := by
      intro h0
      have : (Fintype.card (AdmissibleScale Φ β r) : ℝ) = 0 := by rw [hcard, h0]; simp
      exact first_period_eq (by exact_mod_cast this)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  have h_loc_16964 : Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) ≤ Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by
    apply Real.sqrt_le_sqrt
    rw [hcard]
    have := mul_le_mul_of_nonneg_right hΦ (by linarith : (0 : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 1)
    linarith
  have h_le_5977 : ∀ k, k ≤ 8 → prime_power_residue_family_condition.neg_mul_error_bound sc k ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 8 := by
    intro k hk
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    apply Real.rpow_le_rpow_of_exponent_le pol_110
    have : ((1 : ℝ) / 3) ^ 8 ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    linarith
  have h_loc_19350 : 1 / (t : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 8 := by
    have h1 := decay_le_twice_error hT (le_refl (1 : ℝ)) (Real.one_le_rpow pol_110 (by norm_num)) h_loc_10696
    have h2 : 0 ≤ com_125.int_to_lex_product (1 * sc.T ^ (-10 : ℝ)) (sc.T ^ (1 / 2000 : ℝ)) := Real.sqrt_nonneg _
    have h3 : 2 / (t : ℝ) = 2 * (1 / (t : ℝ)) := by ring
    linarith
  have hfin := auxiliary_error_estimate (ε := ε) (κ := com_125.int_to_lex_product (sc.T ^ (-3 : ℝ)) S) (r₁ := (coordinates_of_weight_operator β r : ℝ) + 1)
    (sq := Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1)) (m := Real.sqrt (Fintype.card (AdmissibleScale Φ β r))) (o := o) (hle_112 := hle_112)
    (t := (t : ℝ)) h_le_5776 h_le_8075.nonneg_of_box_bound h_le_8075.lambda_nonneg
    (Real.sqrt_nonneg _) (h_le_5977 5 (by norm_num)) (h_le_5977 6 (by norm_num)) h_loc_19350
    (Real.rpow_nonneg adj_101.le _) (by linarith) (Real.sqrt_nonneg _) h_le_1001 h_le_8225 hm1 h_loc_16964
  subst h_arg_10601
  unfold change_siegel_modulus
  exact FiniteIndexData.family_le_mono h_loc_11649 hfin

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteProbability_1
