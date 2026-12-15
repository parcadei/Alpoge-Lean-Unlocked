module
public import P.FiniteConfigurationPrinciple_M72140
public import P.WittBoundOfCartierImage_M57540
public import P.ConstantSquareCornerBounds_M88703

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

def finite_measure_condition_14 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e base_point_free_affine_embedding_principle S₁ hle_112 z : ℝ} {R₀ : ℕ} {Θ h_arg_10194 US zc : ℝ} {ε : ℝ},
    FiniteScaleParameters h η β r k₀ → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc →
    ∀ s : matrix_family_prime_weight_condition.RootScaleBounds w sc h η β r Φ q q₁ h_loc_23096 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    FiniteIndexData.SeparatedScaleBounds base_point_free_affine_embedding_principle S₁ hle_112 → Real.log q ≤ z → h_arg_10194 ≤ Real.log q → 1 ≤ z →
    scale_by_seven_fifths h * scale_threshold β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (coordinates_of_weight_operator β r + 1) + C * Real.sqrt (coordinates_of_weight_operator β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * scale_threshold β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (coordinates_of_weight_operator β r + 1) ≤ S₁ → scale_threshold β r * (coordinates_of_weight_operator β r + 1) ^ 2 * D ≤ base_point_free_affine_embedding_principle / 10 ^ 10 →
    FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc δ δ₁ o e Λ →
    10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (q' : ℝ) →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.InvariantPairApproximation sc q ((h_loc_23096 α).concatenate_intervals h η),
      SquareCornerBounds s.y (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
      ∀ J' : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc q' ((root_certificate_at_admissible_scale (β := β) h η h_loc_23096 x).concatenate_intervals h η),
        SquareCornerBounds (change_siegel_modulus h q' R₀ (admissible_scale_preimage_shear (β := β) s.y)) (Inv_100.wei_100 fun x => (J' x).toEquivariantApproximation.toInv_100)
          ((C * ε + C * prime_power_residue_family_condition.neg_mul_error_bound sc 7 + C * η * Real.sqrt (r * Θ) + C * Real.sqrt (coordinates_of_weight_operator β r + 1) * o + C * hle_112) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) + C * (Real.sqrt (coordinates_of_weight_operator β r + 1) * (o + hle_112) + 1 / (scale_by_seven_fifths h * scale_threshold β r) + prime_power_residue_family_condition.neg_mul_error_bound sc 7))

set_option maxHeartbeats 800000 in
theorem finite_partition_measure_estimate : finite_measure_condition_14 := by
  obtain ⟨c₁, C₁, hI⟩ := finite_configuration_principle
  obtain ⟨C₂, hC₂, hL⟩ := ExponentialMoments.scaled_box_filtration_bound
  refine ⟨max c₁ 2000, 4 * C₂ + max C₁ 0 + 10, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ h_loc_23096 k₀ D R o ν lo U δ δ₁ S Λ e base_point_free_affine_embedding_principle S₁ hle_112 z R₀ Θ h_arg_10194 US zc ε
    hN hT s hq h_loc_2425 h_loc_4634 hz h_le_3691 coordinate_height_bound_one hR₀ h_arg_14022 hS₁ hD h_loc_2635 h_loc_4191 J hε J'
  set C : ℝ := 4 * C₂ + max C₁ 0 + 10 with hC
  have h_le_6892 : C₁ ≤ C := by have := le_max_left C₁ 0; linarith
  have h_le_4832 : C₂ ≤ C := by have := le_max_right C₁ 0; linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_loc_14483 := h_loc_2635.env
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
  have h_le_3732 : 1 ≤ h := le_trans (one_le_pow₀ pol_110) h_loc_14483.cubic_splitting_bound
  have hρ : (scale_threshold β r : ℝ) = coordinates_of_weight_operator β r + 2 * r := by unfold scale_threshold; push_cast; ring
  have h_le_5827 : (1 : ℝ) ≤ scale_threshold β r := by rw [hρ]; have := (Nat.cast_nonneg (coordinates_of_weight_operator β r) : (0 : ℝ) ≤ _); linarith
  have ht : (0 : ℝ) < scale_by_seven_fifths h * scale_threshold β r := mul_pos (by unfold scale_by_seven_fifths; linarith) (by linarith)
  set t : ℝ≥0 := Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) with h_arg_6956
  have h_le_6537 : (t : ℝ) = scale_by_seven_fifths h * scale_threshold β r := Real.coe_toNNReal _ ht.le
  have h_lt_269 : 0 < t := Real.toNNReal_pos.mpr ht
  have exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition projective_residue_finset (0, 1) := ⟨by simp, fun v => by fin_cases v <;> norm_num [projective_residue_finset]⟩
  obtain ⟨X₀, -, -, h_le_5730, -⟩ := finsupp_dual_coordinate_relation (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have h_le_2164 : 0 ≤ ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) := le_trans dist_nonneg (hε X₀ h_le_5730)
  have ho : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := s.rat X₀ h_le_5730
    exact le_trans dist_nonneg hu
  have hδr : 0 ≤ hle_112 := le_trans (by have := h_loc_4634.power_lower_bound; positivity) h_loc_4634.inv_scale_le
  have hW : (Fintype.card (AdmissibleScale Φ β r) : ℝ) = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * (coordinates_of_weight_operator β r + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)) (Fin (coordinates_of_weight_operator β r + 1)), Fintype.card_fin]; push_cast; ring
  have h_loc_10296 : Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) =
      Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt (coordinates_of_weight_operator β r + 1) := by
    rw [hW, Real.sqrt_mul (Nat.cast_nonneg _)]
  have h_le_3964 : 0 ≤ ε * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by
    rw [h_loc_10296, ← mul_assoc]; exact mul_nonneg h_le_2164 (Real.sqrt_nonneg _)
  have hwt : ∀ l : Fin (coordinates_of_weight_operator β r + 1), (operator_coordinate_weight β r l : ℝ) ≤ 1 := by
    intro l
    have : operator_coordinate_weight β r l ≤ 1 := by
      unfold operator_coordinate_weight
      refine div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast (show coordinates_of_weight_operator β r - (l : ℕ) + r ≤ scale_threshold β r by unfold scale_threshold; omega)
    exact_mod_cast this
  have h_loc_21868 : Real.sqrt (∑ l : Fin (coordinates_of_weight_operator β r + 1),
      ((operator_coordinate_weight β r l : ℝ) * (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1))))) ^ 2) ≤
      ε * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨h_le_3964, ?_⟩
    calc ∑ l : Fin (coordinates_of_weight_operator β r + 1), ((operator_coordinate_weight β r l : ℝ) * (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1))))) ^ 2
        ≤ ∑ _l : Fin (coordinates_of_weight_operator β r + 1), (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) ^ 2 := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _)
            (pow_le_one₀ (NNReal.coe_nonneg _) (hwt l))
      _ = (ε * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), hW]
          push_cast; ring
  have hw : SquareCornerBounds (admissible_scale_preimage_shear (β := β) s.y) (admissible_scale_preimage_shear (β := β) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100))
      (ε * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))) := by
    have h0 : SquareCornerBounds (admissible_scale_preimage_shear (β := β) s.y) (admissible_scale_preimage_shear (β := β) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)) _ :=
      SquareCornerBounds.exi_108 _ (SquareCornerBounds.wei_100 fun l : Fin (coordinates_of_weight_operator β r + 1) => SquareCornerBounds.smul (operator_coordinate_weight β r l) hε)
    intro X hX
    exact (h0 X hX).trans h_loc_21868
  have h_lt_505 : (scale_threshold β r : ℝ) ≠ 0 := by linarith
  have h_loc_1720 : ∀ i : Fin 3, SquareCornerBounds (change_box_modulus (β := β) (some (projective_residue_finset i)) q' (admissible_scale_preimage_shear (β := β) s.y))
      (change_box_modulus (β := β) (some (projective_residue_finset i)) q' (admissible_scale_preimage_shear (β := β) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)))
      (ε * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))) := by
    intro i
    have h3 := SquareCornerBounds.smul ((scale_threshold β r : ℝ≥0)⁻¹)
      (complex_period_condition.square_corner_comparison (q' := fun _ : AdmissibleScale Φ β r => q') (some (projective_residue_finset i)) (2 * r : ℝ≥0)
        (SquareCornerBounds.smul (scale_threshold β r : ℝ≥0) hw))
    intro X hX
    refine (h3 X hX).trans (le_of_eq ?_)
    push_cast
    exact inv_mul_cancel_left₀ h_lt_505 _
  set R₀' : ℕ := max R₀ (⌈scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2⌉₊ + 2) with h_loc_13880
  have h_loc_6735 : R₀ ≤ R₀' := le_max_left _ _
  have h_loc_16353 : 100 ≤ h * sc.T := by nlinarith
  have differential_eq : (h * sc.T) ^ 2 ≤ sc.G :=
    le_trans (pow_le_pow_right₀ (by linarith) (by have := le_max_right c₁ 2000; omega)) h_loc_14483.bound_eq_trans
  have h_le_50 : 100 * (h * sc.T) ≤ sc.G :=
    calc 100 * (h * sc.T) ≤ (h * sc.T) * (h * sc.T) :=
          mul_le_mul_of_nonneg_right h_loc_16353 (by linarith)
      _ = (h * sc.T) ^ 2 := by ring
      _ ≤ sc.G := differential_eq
  have continuous_matrix_eq : 1 ≤ sc.G := by linarith
  have h_loc_1937 : (r : ℝ) ≤ coordinates_of_weight_operator β r := by
    unfold coordinates_of_weight_operator
    refine le_trans ?_ (Nat.le_ceil _)
    rw [le_div_iff₀ hN.beta_condition]
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have := mul_le_mul_of_nonneg_left hN.beta_le_one_twentieth hr0
    linarith
  have h_le_5806 : 1 ≤ Θ := le_trans (by linarith) h_loc_2635.weight_coordinate_le_theta
  have theta_pow_le_scale_1 : Θ ≤ sc.T :=
    le_trans (le_self_pow₀ h_le_5806 (by have := le_max_right c₁ 2000; omega)) h_loc_14483.power_le_tensor_height
  have h_loc_20616 : Θ ^ (2000 : ℕ) ≤ sc.T :=
    le_trans (pow_le_pow_right₀ h_le_5806 (le_max_right c₁ 2000)) h_loc_14483.power_le_tensor_height
  have h_le_1600 : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h0 : 0 ≤ Θ := by linarith
    have e : (1 / 2000 : ℝ) = ((2000 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [e]
    calc Θ = (Θ ^ (2000 : ℕ)) ^ (((2000 : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast h0 (by norm_num)).symm
      _ ≤ sc.T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h_loc_20616 (by positivity)
  have h_le_3710 : 2 * Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 := h_loc_2635.hundred_le_u_of_scale_separation
    have h2 := h_loc_2635.log_margin_le
    have h3 := h_loc_2635.small_scale_le
    have h4 := h_loc_2635.valuation_bound_of_transcendental_ratio
    have h5 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
    linarith
  have h_loc_21011 : scale_by_seven_fifths h * scale_threshold β r ≤ 5 * (h * sc.T) := by
    rw [hρ]; unfold scale_by_seven_fifths
    have hx : (coordinates_of_weight_operator β r : ℝ) + 2 * r ≤ 3 * sc.T := by linarith [h_loc_2635.weight_coordinate_le_theta]
    have := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ h)
    linarith
  have hR1 : scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2 + 2 ≤ (R₀' : ℝ) := by
    rw [h_loc_13880, Nat.cast_max]
    refine le_max_of_le_right ?_
    push_cast
    linarith [Nat.le_ceil (scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2)]
  have h_le_389 : (R₀' : ℝ) ≤ sc.G ^ 4 := by
    rw [h_loc_13880, Nat.cast_max]
    have integral_extension_eq : sc.G ≤ sc.G ^ 4 := le_self_pow₀ continuous_matrix_eq (by norm_num)
    refine max_le (by linarith) ?_
    push_cast
    have hx0 : 0 ≤ scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2 := by positivity
    have := Nat.ceil_lt_add_one hx0
    have ha : scale_by_seven_fifths h * scale_threshold β r ≤ sc.G := by linarith
    have hx1 : scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    have lift_compatibility_1 : sc.G ≤ sc.G ^ 3 := le_self_pow₀ continuous_matrix_eq (by norm_num)
    have h_le_8177 : 2 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have spe_100 : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
    have finite_prime_condition_of_max_valuation_diff : sc.G * sc.G ^ 3 = sc.G ^ 4 := by ring
    linarith
  set A : ℝ := R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁ with hA
  have hs1 : 0 ≤ Real.sqrt (coordinates_of_weight_operator β r + 1) := Real.sqrt_nonneg _
  have h_loc_3724 : (0 : ℝ) ≤ coordinates_of_weight_operator β r + 1 := by positivity
  have h_loc_14959 : C₂ * scale_threshold β r * A * (coordinates_of_weight_operator β r + 1) ≤ S₁ := by
    have hS1 := h_loc_4634.power_lower_bound
    rcases le_or_gt 0 A with h_ne_zero_861 | h_ne_zero_861
    · have analytic_geometry : 0 ≤ C := by linarith [le_max_right C₁ 0]
      have h2 : 0 ≤ scale_threshold β r * A * (coordinates_of_weight_operator β r + 1) := by
        have : (0 : ℝ) ≤ scale_threshold  β r := by linarith
        exact mul_nonneg (mul_nonneg this h_ne_zero_861) h_loc_3724
      have := mul_le_mul_of_nonneg_right h_le_4832 h2
      linarith
    · have h_loc_12009 : (0 : ℝ) < scale_threshold β r := by linarith
      have := mul_le_mul_of_nonneg_right
        (mul_neg_of_pos_of_neg (mul_pos hC₂       h_loc_12009) h_ne_zero_861).le h_loc_3724
      linarith
  have h_loc_15205 : C₂ * A * (coordinates_of_weight_operator β r + 1) ≤ (R₀ : ℝ) / (t : ℝ) := by
    rw [h_le_6537, le_div_iff₀ ht]
    have hB : 0 ≤ C * Real.sqrt (coordinates_of_weight_operator β r + 1) * (o + 1) := by
      have : 0 ≤ C := by linarith
      positivity
    rcases le_or_gt 0 A with h_ne_zero_861 | h_ne_zero_861
    · have h2 : 0 ≤ A * (coordinates_of_weight_operator β r + 1) := mul_nonneg h_ne_zero_861 h_loc_3724
      have k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_4832 h2) ht.le
      have mul_106 := mul_nonneg ht.le hB
      linarith
    · have k := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_neg_of_pos_of_neg hC₂ h_ne_zero_861).le h_loc_3724) ht.le
      have : 0 ≤ (R₀ : ℝ) := Nat.cast_nonneg _
      linarith
  have combine_arithmetic_bounds := fun i => hL (q' := q') hN s.rat ho h_loc_4634 hz coordinate_height_bound_one h_loc_14959 hD h_loc_15205 i
  have hc1 : SquareCornerBounds (change_siegel_modulus h q' R₀ (admissible_scale_preimage_shear (β := β) s.y)) (change_siegel_modulus h q' R₀' (admissible_scale_preimage_shear (β := β) s.y))
      (4 * (C₂ * (Real.sqrt (coordinates_of_weight_operator β r + 1) * (o + hle_112))) + 4 / t) :=
    invariant_family_complexity projective_residue_finset_injective exists_ad_nilpotent_eigenvector_of_row_pairings (by norm_num) h_lt_269 h_loc_6735 _ combine_arithmetic_bounds
  have nor_101 : SquareCornerBounds (change_siegel_modulus h q' R₀' (admissible_scale_preimage_shear (β := β) s.y))
      (change_siegel_modulus h q' R₀' (admissible_scale_preimage_shear (β := β) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)))
      (ε * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) + 2 / t) :=
    SquareCornerBounds.has_100 projective_residue_finset_injective exists_ad_nilpotent_eigenvector_of_row_pairings (by norm_num) h_lt_269 R₀' h_loc_1720
  have h_loc_12159 : FiniteMeasureScaleBounds c₁ Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 :=
    { h_loc_2635 with
      env := ScaledFiltrationCompatibility.RationalMatrixAlgebraConditions.mono (le_max_left c₁ 2000) h_loc_2635.env
      delta_nonneg_1 := le_rfl
      delta_nonneg_2 := le_rfl
      offset_nonneg := le_rfl
      nonneg_of_box_bound := le_rfl
      lambda_nonneg := le_rfl }
  have h_le_4261 : sc.T ^ C₁ ≤ (q' : ℝ) := le_trans (Real.rpow_le_rpow_of_exponent_le pol_110 h_le_6892) h_loc_2425
  have hUS : Real.log q ≤ US := by
    have h1 := h_loc_2635.hundred_le_u_of_scale_separation
    have h2 := h_loc_2635.log_margin_le
    have h3 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
    have h4 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
    linarith only [hz, h1, h2, h3, h4]
  have hc3 := hI (Q := q) (Q' := q') (R₀ := R₀') hN h_loc_12159 s.le_mul_successive_sub s.bound_eq s.index_compatibility s.index_eq_1 hq h_le_4261
    h_le_3691 hUS h_loc_4191 h_le_3710 hR1 h_le_389 J J'
  intro X hX
  have d1 := hc1 X hX
  have d2 := nor_101 X hX
  have d3 := hc3 X hX
  clear hc1 nor_101 hc3 combine_arithmetic_bounds h_loc_1720 hw hε hI hL h_loc_12159
  have analytic_geometry : 0 ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
  have h_loc_18332 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have h_ne_zero_245 : 0 ≤ Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := Real.sqrt_nonneg _
  have h_loc_22427 : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.inv_sq_pos.le (Real.sqrt_nonneg _)
  have hinv : 0 < 1 / (scale_by_seven_fifths h * scale_threshold β r) := one_div_pos.mpr ht
  have dt := dist_triangle4 ((change_siegel_modulus h q' R₀ (admissible_scale_preimage_shear (β := β) s.y)).Y X)
    ((change_siegel_modulus h q' R₀' (admissible_scale_preimage_shear (β := β) s.y)).Y X)
    ((change_siegel_modulus h q' R₀' (admissible_scale_preimage_shear (β := β) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100))).Y X)
    ((Inv_100.wei_100 fun x => (J' x).toEquivariantApproximation.toInv_100).Y X)
  rw [h_le_6537] at d1 d2
  have shifted_commutator_sandwich_eq_zero : 4 * (C₂ * (Real.sqrt (coordinates_of_weight_operator β r + 1) * (o + hle_112))) ≤ C * (Real.sqrt (coordinates_of_weight_operator β r + 1) * (o + hle_112)) := by
    have hX : 0 ≤ Real.sqrt (coordinates_of_weight_operator β r + 1) * (o + hle_112) := by positivity
    have h4 : 4 * C₂ ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
    have := mul_le_mul_of_nonneg_right h4 hX
    linarith only [this]
  have mul_106 : C₁ * (1 / (scale_by_seven_fifths h * scale_threshold β r)) + 6 * (1 / (scale_by_seven_fifths h * scale_threshold β r)) ≤ C * (1 / (scale_by_seven_fifths h * scale_threshold β r)) := by
    have abv_100 : C₁ + 6 ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
    have := mul_le_mul_of_nonneg_right abv_100 hinv.le
    linarith only [this]
  have definable_exists_finite_coefficient_data : 4 / (scale_by_seven_fifths h * scale_threshold β r) = 4 * (1 / (scale_by_seven_fifths h * scale_threshold β r)) := by ring
  have definable_formula_exists_arrays : 2 / (scale_by_seven_fifths h * scale_threshold β r) = 2 * (1 / (scale_by_seven_fifths h * scale_threshold β r)) := by ring
  have centralizer_commute_image : C₁ / (scale_by_seven_fifths h * scale_threshold β r) = C₁ * (1 / (scale_by_seven_fifths h * scale_threshold β r)) := by ring
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ε * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) ≤ C * ε * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by
    rw [mul_assoc]
    have h_le_2613 : 1 ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
    have := mul_le_mul_of_nonneg_right h_le_2613 h_le_3964
    linarith only [this]
  have scaled_product_le_scaled_sq : C₁ * prime_power_residue_family_condition.neg_mul_error_bound sc 7 ≤ C * prime_power_residue_family_condition.neg_mul_error_bound sc 7 := mul_le_mul_of_nonneg_right h_le_6892 h_loc_18332
  have connected_invariant_open_comparison : C₁ * η * Real.sqrt (r * Θ) ≤ C * η * Real.sqrt (r * Θ) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right h_le_6892 h_loc_22427
  have card_orthogonal_set_le : 0 ≤ (C * Real.sqrt (coordinates_of_weight_operator β r + 1) * o + C * hle_112) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by
    positivity
  have differential_generating_system_seven : (C₁ * prime_power_residue_family_condition.neg_mul_error_bound sc 7 + C₁ * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) ≤
      (C * prime_power_residue_family_condition.neg_mul_error_bound sc 7 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) :=
    mul_le_mul_of_nonneg_right (by linarith only [scaled_product_le_scaled_sq, connected_invariant_open_comparison]) h_ne_zero_245
  calc dist _ _ ≤ _ := dt
    _ ≤ _ := add_le_add (add_le_add d1 d2) d3
    _ ≤ _ := by linarith only [shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, card_orthogonal_set_le, differential_generating_system_seven, definable_exists_finite_coefficient_data, definable_formula_exists_arrays, centralizer_commute_image, h_loc_18332, hinv, analytic_geometry, h_ne_zero_245, h_le_3964, h_loc_22427, h_le_6892]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1
