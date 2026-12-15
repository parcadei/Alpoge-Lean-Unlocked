module

public import P.CutOutOverFieldEq_M66266
public import P.LogNatCastTwoPow_M38649
public import P.ExistsUniformModularConstants_M87104
public import P.SqrtScaleErrorBound_M02481
public import P.RootWeightBounds_M47732
public import P.UltrascaleModularBounds_M00699
public import P.ResidueConditionMono_M52460
public import P.RootCertificateAffineRelations_M94009
public import P.FamilyCoordinateLeRank_M49100
public import P.CeilIntervalBounds_M49566
public import P.LinearGrowthBound_M80905
public import P.WeightedProductBound_M70508

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

set_option maxHeartbeats 800000 in
theorem exists_log_scale_constants (hH : galois_field_measure_condition) : ∃ h_arg_3977 C₀ : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∀ β h_arg_738 : ℝ, 0 < β → 0 < h_arg_738 →
    ∃ (C : ℝ) (c : ℕ), 1 ≤ C ∧
    ∀ {B x h_arg_11094 Θ : ℝ} {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      [Nonempty Φ] {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate} {k₀ : ℤ} {eq eq₁ : ℕ} {E D R o ν U δ δ₁ h_arg_9828 : ℝ},
    1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η (Fintype.card (AdmissibleScale Φ β r)) → FiniteScaleParameters h η β r k₀ →
    (coordinates_of_weight_operator β r : ℝ) ≤ h_arg_11094 → 1 / β ≤ h_arg_11094 → Real.exp (-(k₀ * η)) ≤ h_arg_11094 →
    ∀ s : matrix_family_prime_weight_condition.RootScaleBounds w sc h η β r Φ (2 ^ eq) (2 ^ eq₁) h_loc_23096 k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
    ∀ ζ : ∀ α : Φ × Fin (r + 1), ResidueCellEstimate w sc (2 ^ eq) ((h_loc_23096 α).concatenate_intervals h η), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
    SquareCornerBounds s.y (Inv_100.wei_100 fun α => (ζ α).toInv_100) (h_arg_9828 * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
    sc.T ^ (1 / 1000 : ℝ) / 8 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 4 → 0 ≤ R → R ≤ Θ →
    0 ≤ o → o ≤ sc.T ^ (-(13 / 20 : ℝ)) → r ≤ sc.n → (eq : ℝ) * Real.log 2 ≤ h_arg_11094 →
    0 ≤ δ → δ ≤ 1 / 100 → 0 ≤ δ₁ → δ₁ ≤ 1 / 100 → 0 ≤ h_arg_9828 → h_arg_9828 ≤ 1 →
    0 ≤ E → E ≤ (sc.n : ℝ) ^ 3 → 0 ≤ D → D ≤ h * Θ →
    D ≤ h * (∑ α, RootEnumerationCertificate.wt (h_loc_23096 α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
      h_arg_738 * h * Fintype.card (Φ × Fin (r + 1)) * (E + sc.n ^ 2) →
    0 ≤ ν → ν ≤ Real.sqrt (h_arg_738 * r * Fintype.card (Φ × Fin (r + 1))) →
    eq₁ ≤ eq → (eq : ℝ) - eq₁ ≤ h_arg_738 * sc.n →
    3 * sc.n * Real.log sc.Y + (h_arg_738 + 20) * sc.n + 4 * coordinates_of_weight_operator β r ≤ eq * Real.log 2 →
    (h_arg_9828 + Real.sqrt η) * sc.n * (eq : ℝ) ^ 2 ≤ (sc.n : ℝ) ^ 2 →
    Nonempty (RationalBoxApproximation w sc h η (fun p : AdmissibleScale Φ β r × Fin ⌈Θ ^ 450⌉₊ => root_certificate_of_scale_2 (β := β) h η p.1)
      (fun _ => 2 ^ (eq₁ - 3 * coordinates_of_weight_operator β r - 9 * sc.n))
      (h * (∑ p : AdmissibleScale Φ β r × Fin ⌈Θ ^ 450⌉₊, RootEnumerationCertificate.wt (root_certificate_of_scale_2 (β := β) h η p.1) η r 0 (matrix_sequence_bound_1.integer_scale η)) *
          ((eq₁ - 3 * coordinates_of_weight_operator β r - 9 * sc.n : ℕ) * Real.log 2) +
        C * h * Fintype.card (AdmissibleScale Φ β r × Fin ⌈Θ ^ 450⌉₊) * (E + sc.n ^ 2))
      (Θ ^ 2100) (Θ ^ 300 * (o + sc.T ^ (-(9 / 10 : ℝ))))
      (Real.sqrt (C * sc.n * (δ + δ₁ + Real.sqrt η)))) := by
  obtain ⟨h_arg_12463, h_arg_1103, C₁, hC₁, h_loc_11894⟩ := exists_uniform_scale_constants_2 hH
  obtain ⟨h_arg_14243, h_arg_8158, hsplit⟩ := exists_galois_modulus_exponent hH
  obtain ⟨h_arg_10857, h_arg_14323, C₃, h_loc_13037, h_loc_14014⟩ := exists_uniform_modular_constants hH
  obtain ⟨h_arg_10018, h_arg_1342, C₄, -, product_index_transfer⟩ := exists_uniform_ultrascale_constants hH
  obtain ⟨h_arg_1047, h_arg_4526, hsup⟩ := scale_step_index_bound hH
  refine ⟨h_arg_12463 + h_arg_14243 + h_arg_10857 + h_arg_10018 + h_arg_1047, h_arg_1103 + h_arg_8158 + h_arg_14323 + h_arg_1342 + h_arg_4526, fun ce hce β h_arg_738 hβ h_arg_9136 => ?_⟩
  obtain ⟨c₁, h_loc_11894⟩ := h_loc_11894 ce (by omega)
  obtain ⟨c₂, hsplit⟩ := hsplit ce (by omega)
  obtain ⟨c₃, h_loc_14014⟩ := h_loc_14014 ce (by omega)
  obtain ⟨c₄, product_index_transfer⟩ := product_index_transfer ce (by omega)
  obtain ⟨h_loc_8047, hsup⟩ := hsup ce (by omega)
  have hA : 0 ≤ 60 / β + 1 := by positivity
  have h_le_5776 : 0 ≤ (6 * (60 / β + 1) + 11 + 2 * h_arg_738) + C₁ * ((60 / β + 1) + 2) * (h_arg_738 + 1) + 2 +
      C₃ * (1 + (C₁ + 2)) := by
    have : 0 ≤ C₁ * ((60 / β + 1) + 2) * (h_arg_738 + 1) := by
      have : (0 : ℝ) ≤ C₁ := by linarith
      positivity
    have : 0 ≤ C₃ * (1 + (C₁ + 2)) := by nlinarith
    linarith
  refine ⟨((6 * (60 / β + 1) + 11 + 2 * h_arg_738) + C₁ * ((60 / β + 1) + 2) * (h_arg_738 + 1) + 2 +
      C₃ * (1 + (C₁ + 2))) + 600, c₁ + 6 * c₂ + 18 * c₃ + 700 * c₄ + h_loc_8047 + 2000000 + ⌈C₁⌉₊ + ⌈C₃⌉₊,
    by linarith, ?_⟩
  intro B x h_arg_11094 Θ w sc h η r Φ _ _ _ h_loc_23096 k₀ eq eq₁ E D R o ν U δ δ₁ h_arg_9828 hx hS hN h_loc_1937 h_arg_9368 hX s ζ hζ h_loc_19040 dedekind_valuation double_le_scaled_pow
    hlo_118 h_loc_5105 h_le_1001 ho hrn h_arg_2805 prime_bound_le hδ h_le_1655 hδ₁ hε0 congruent_one_pow h_loc_1940 hE hD0 h_loc_10102 hD h_loc_5653 hν h_arg_3235 hdiff hlo h_loc_7038
  set c := c₁ + 6 * c₂ + 18 * c₃ + 700 * c₄ + h_loc_8047 + 2000000 + ⌈C₁⌉₊ + ⌈C₃⌉₊ with h_arg_12545
  set intermediate_field_matrix_condition_8 := (6 * (60 / β + 1) + 11 + 2 * h_arg_738) + C₁ * ((60 / β + 1) + 2) * (h_arg_738 + 1) + 2 +
      C₃ * (1 + (C₁ + 2)) with intermediate_field_matrix_2
  set N := ⌈Θ ^ 450⌉₊ with h_loc_22791
  set θ := (iterated_measure_bound β r).toNNReal with h_arg_9025
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have h_le_881 : h_arg_11094 ≤ Θ := hS.theta_lower_bound
  have hlt_103 : 0 < η := hS.inv_sq_pos
  have h_le_3447 : η ≤ 1 / 10000 := hS.step.error_le_inv_two_pow
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_parameter
  have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_loc_12238 : (r : ℝ) ≤ sc.n := by exact_mod_cast hrn
  have ha0 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  have h_lt_325 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have coefficient_norm_4 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_le_3732 : 1 ≤ h := (one_le_pow₀ pol_110).trans hS.exists_normal_closure_valuations.scale_pow_le_2
  have log_height_linear_family : 0 ≤ h := by linarith
  have h_le_1542 : 0 ≤ h_arg_738 * sc.n := mul_nonneg h_arg_9136.le form_nonneg_of_mem
  have h_le_3172 : 1 ≤ Real.log (h * sc.T) := LogExp_1.log_and_pow_le_of_threshold h_le_3732 hT
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have uniform_point_valuation_bound : (c : ℝ) ≤ sc.n := by
    calc (c : ℝ) = c * 1 := (mul_one _).symm
      _ ≤ c * Real.log (h * sc.T) := mul_le_mul_of_nonneg_left h_le_3172 hc0
      _ ≤ sc.n := hS.mul_log_height_le_dim
  have nor_101 : (2000000 : ℝ) ≤ c := by exact_mod_cast (show 2000000 ≤ c by omega)
  have h_loc_12903 : C₁ ≤ sc.n :=
    ((Nat.le_ceil C₁).trans (by exact_mod_cast (show ⌈C₁⌉₊ ≤ c by omega))).trans uniform_point_valuation_bound
  have h_le_2315 : C₃ ≤ sc.n :=
    ((Nat.le_ceil C₃).trans (by exact_mod_cast (show ⌈C₃⌉₊ ≤ c by omega))).trans uniform_point_valuation_bound
  have h_loc_6340 : Θ ^ c ≤ sc.T := hS.step.pow_le
  have h_le_2591 : Θ ^ 9 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    RealSequenceBounds_1.theta_pow_le_rpow h_le_5806 h_loc_6340 (by norm_num) (by push_cast; linarith)
  have h_le_3593 : Θ ^ 460 ≤ sc.T ^ (1 / 2000 : ℝ) :=
    RealSequenceBounds_1.theta_pow_le_rpow h_le_5806 h_loc_6340 (by norm_num) (by push_cast; linarith)
  have h_le_8193 : Θ ^ 228 ≤ sc.T ^ (3 / 20 : ℝ) :=
    RealSequenceBounds_1.theta_pow_le_rpow h_le_5806 h_loc_6340 (by norm_num) (by push_cast; linarith)
  obtain ⟨h_le_2560, h_loc_5084⟩ := RealSequenceBounds_1.ceil_interval_bounds (Θ := Θ) (by linarith)
  have ten_101 : ∀ a b : ℕ, a ≤ b → Θ ^ a ≤ Θ ^ b := fun a b hab => pow_le_pow_right₀ h_le_5806 hab
  have h_le_1350 : 2 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) h_le_3767
  have exc_101 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg adj_101.le _
  have h_loc_15201 : (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ Θ := hS.step.names
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h_le_1119 : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have h_le_4414 := Real.sqrt_nonneg η
  obtain ⟨hsq, h_le_310⟩ := LogExp_1.sqrt_error_le_neg_rpow hlt_103 h_le_3447
  have h_ne_zero_1125 : 0 ≤ δ + Real.sqrt η := by linarith
  have h_le_2104 : 0 ≤ 8 * δ₁ + Real.sqrt η := by linarith
  have h_le_5861 : 0 ≤ 2 * (δ + Real.sqrt η) + η := by linarith
  have h_le_6436 : 0 ≤ 2 * (8 * δ₁ + Real.sqrt η) + η := by linarith
  have h_lt_227 : 0 ≤ (sc.T)⁻¹ := inv_nonneg.mpr adj_101.le
  have analytic_polynomial_condition_of_special_linear : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg adj_101.le _
  have h_loc_12293 : 0 ≤ sc.T ^ (-(13 / 20 : ℝ)) := Real.rpow_nonneg adj_101.le _
  have period_series_value : ScaleStepHypotheses ce c₁ h_arg_1103 B x h_arg_11094 Θ sc h η (Fintype.card (AdmissibleScale Φ β r)) :=
    ScaleStepHypotheses.mono hx (by omega) (by omega) le_rfl hS
  have h_loc_10483 : ScaleStepHypotheses ce h_loc_8047 h_arg_4526 B x h_arg_11094 Θ sc h η (Fintype.card (AdmissibleScale Φ β r)) :=
    ScaleStepHypotheses.mono hx (by omega) (by omega) le_rfl hS
  have h_loc_15545 : ((2 * Fintype.card (AdmissibleScale Φ β r) : ℕ) : ℝ) ≤ Θ ^ 6 := by
    push_cast; linarith [ten_101 2 6 (by norm_num)]
  have h_loc_19640 : ((2 * Fintype.card (AdmissibleScale Φ β r) : ℕ) : ℝ) ≤ Θ ^ 18 := by
    push_cast; linarith [ten_101 2 18 (by norm_num)]
  have h_loc_14161 : ((Fintype.card (AdmissibleScale Φ β r × Fin N) : ℕ) : ℝ) ≤ Θ ^ 700 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast
    calc (Fintype.card (AdmissibleScale Φ β r) : ℝ) * N ≤ Θ * Θ ^ 451 := mul_le_mul h_loc_15201 h_le_2560 lie_103 h_le_3767
      _ = Θ ^ 452 := by ring
      _ ≤ Θ ^ 700 := ten_101 _ _ (by norm_num)
  have h_loc_886 : ScaleStepHypotheses ce c₂ h_arg_8158 B x h_arg_11094 (Θ ^ 6) sc h η (2 * Fintype.card (AdmissibleScale Φ β r)) :=
    ScaleStepHypotheses.pow hx (by norm_num) h_loc_15545 (ScaleStepHypotheses.mono (c := c) hx (by omega) (by omega) le_rfl hS)
  have h_loc_6269 : ScaleStepHypotheses ce c₃ h_arg_14323 B x h_arg_11094 (Θ ^ 18) sc h η (2 * Fintype.card (AdmissibleScale Φ β r)) :=
    ScaleStepHypotheses.pow hx (by norm_num) h_loc_19640 (ScaleStepHypotheses.mono (c := c) hx (by omega) (by omega) le_rfl hS)
  have h_loc_17798 : ScaleStepHypotheses ce c₄ h_arg_1342 B x h_arg_11094 (Θ ^ 700) sc h η (Fintype.card (AdmissibleScale Φ β r × Fin N)) :=
    ScaleStepHypotheses.pow hx (by norm_num) h_loc_14161 (ScaleStepHypotheses.mono (c := c) hx (by omega) (by omega) le_rfl hS)
  obtain ⟨h_loc_13369, h_loc_22310, h_mem_1629, h_mem_1589, h_arg_2062, h_arg_3277, hUt⟩ := LogExp_1.two_thirds_power_comparison hΘ h_le_2591 dedekind_valuation double_le_scaled_pow
  obtain ⟨-, hsupp⟩ := hsup (w := w) (m := r) hx h_loc_10483 hN.initial_index_nonpos hX hrn hUt
  have hX1 : 1 ≤ Real.exp (-(k₀ * η)) := by
    apply Real.one_le_exp
    have : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hN.initial_index_nonpos
    exact neg_nonneg.mpr (mul_nonpos_iff.mpr (Or.inr ⟨this, hlt_103.le⟩))
  have h_loc_4558 : 0 ≤ Real.log (8 * Real.exp (-(k₀ * η))) := Real.log_nonneg (by linarith)
  have h_le_5151 : (sc.n : ℝ) ≤ 3 * sc.n * Real.log sc.Y := by
    have : (0 : ℝ) ≤ r * Real.log (8 * Real.exp (-(k₀ * η))) := mul_nonneg hr0 h_loc_4558
    linarith
  have h_loc_1040 : (eq₁ : ℝ) ≤ eq := by exact_mod_cast h_arg_3235
  have heqL : (eq : ℝ) * Real.log 2 ≤ eq := mul_le_of_le_one_right (Nat.cast_nonneg _) coefficient_norm_4
  have h_ne_zero_639 : 20 * (sc.n : ℝ) ≤ h_arg_11094 := by linarith
  have h_loc_5066 : 20 * (sc.n : ℝ) ≤ eq := by linarith
  have h_le_3622 : h_arg_738 * sc.n ≤ h_arg_11094 := by linarith
  have log_height_nat_cast_le_finrank_mul : 4 * coordinates_of_weight_operator β r + 20 * sc.n ≤ eq₁ := by
    have : ((4 * coordinates_of_weight_operator β r + 20 * sc.n : ℕ) : ℝ) ≤ eq₁ := by push_cast; linarith
    exact_mod_cast this
  have h_loc_18212 : ((eq₁ - 3 * coordinates_of_weight_operator β r - 8 * sc.n : ℕ) : ℝ) = eq₁ - 3 * coordinates_of_weight_operator β r - 8 * sc.n := by
    have := congrArg (fun m : ℕ => (m : ℝ))
      (show eq₁ - 3 * coordinates_of_weight_operator β r - 8 * sc.n + 3 * coordinates_of_weight_operator β r + 8 * sc.n = eq₁ by omega)
    push_cast at this; linarith
  have h_loc_9337 : ((eq - 3 * coordinates_of_weight_operator β r - 2 * sc.n : ℕ) : ℝ) = eq - 3 * coordinates_of_weight_operator β r - 2 * sc.n := by
    have := congrArg (fun m : ℕ => (m : ℝ))
      (show eq - 3 * coordinates_of_weight_operator β r - 2 * sc.n + 3 * coordinates_of_weight_operator β r + 2 * sc.n = eq by omega)
    push_cast at this; linarith
  have h_loc_17429 : ((eq₁ - 3 * coordinates_of_weight_operator β r - 9 * sc.n : ℕ) : ℝ) = eq₁ - 3 * coordinates_of_weight_operator β r - 9 * sc.n := by
    have := congrArg (fun m : ℕ => (m : ℝ))
      (show eq₁ - 3 * coordinates_of_weight_operator β r - 9 * sc.n + 3 * coordinates_of_weight_operator β r + 9 * sc.n = eq₁ by omega)
    push_cast at this; linarith
  have h_le_1746 : 3 * sc.n * Real.log sc.Y ≤ ((eq₁ - 3 * coordinates_of_weight_operator β r - 8 * sc.n : ℕ) : ℝ) * Real.log 2 := by
    rw [h_loc_18212]; exact LogExp_1.le_mul_of_difference_bound h_lt_325 coefficient_norm_4 h_le_1542 form_nonneg_of_mem ha0 hdiff hlo
  have h_le_941 : r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤
      ((eq₁ - 3 * coordinates_of_weight_operator β r - 8 * sc.n : ℕ) : ℝ) * Real.log 2 := hsupp.trans h_le_1746
  have hmono : ∀ a b : ℕ, a ≤ b → (a : ℝ) * Real.log 2 ≤ b * Real.log 2 := fun a b hab =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hab) h_lt_325.le
  have h_le_6839 : r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤
      ((eq₁ - 3 * coordinates_of_weight_operator β r - 4 * sc.n : ℕ) : ℝ) * Real.log 2 := h_le_941.trans (hmono _ _ (by omega))
  have h_le_5439 : 3 * sc.n * Real.log sc.Y ≤ ((eq - 3 * coordinates_of_weight_operator β r - 4 * sc.n : ℕ) : ℝ) * Real.log 2 :=
    h_le_1746.trans (hmono _ _ (by omega))
  have h_le_394 : 3 * sc.n * Real.log sc.Y ≤ ((eq - 3 * coordinates_of_weight_operator β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2 :=
    h_le_5439.trans (hmono _ _ (by omega))
  have h_le_5057 : ((eq - 3 * coordinates_of_weight_operator β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2 ≤ h_arg_11094 := (hmono _ _ (by omega)).trans h_arg_2805
  have h_loc_15366 : ((eq - 3 * coordinates_of_weight_operator β r - 4 * sc.n : ℕ) : ℝ) * Real.log 2 ≤ h_arg_11094 := (hmono _ _ (by omega)).trans h_arg_2805
  have h_lt_236 : C₁ * h_arg_9828 ≤ 1 / 400 := LogExp_1.mul_error_le_inv_four_hundred hε0 h_le_4414 hn1 h_loc_5066 h_loc_12903 h_loc_7038
  have h_le_4119 : 0 ≤ C₁ * h_arg_9828 + Real.sqrt η := add_nonneg (mul_nonneg (by linarith) hε0) h_le_4414
  have hε₁ : C₁ * h_arg_9828 + Real.sqrt η ≤ 1 := by linarith
  have h_le_6546 : 0 ≤ C₁ * h_arg_9828 + Real.sqrt η + η := by linarith
  have hε₂ : C₁ * h_arg_9828 + Real.sqrt η + η ≤ 1 / 2 := by linarith
  have hδ₂ : 2 * (δ + Real.sqrt η) + η ≤ 1 := by linarith
  have h_le_3062 : 2 * (8 * δ₁ + Real.sqrt η) + η ≤ 1 := by linarith
  have ho' : o ≤ sc.T ^ (-(1 / 2 : ℝ)) := ho.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
  obtain ⟨ho₁, ho₂, h_arg_6788, h_finite_66⟩ := LogExp_1.scale_error_le_inv_sqrt hΘ pol_110 h_le_8193 h_le_1001 ho (Real.sqrt_nonneg _) h_loc_5084
  obtain ⟨h_loc_22178, h_loc_16840, hΛ, he₀⟩ := LogExp_1.weighted_product_bound_2 hΘ pol_110 h_le_3593 lie_103 h_le_2560 (Real.sqrt_nonneg _) h_loc_5084
  have h_le_3427 : ν ^ 2 ≤ Fintype.card (Φ × Fin (r + 1)) * (h_arg_738 * r) := by
    have h0 : 0 ≤ h_arg_738 * r * Fintype.card (Φ × Fin (r + 1)) :=
      mul_nonneg (mul_nonneg h_arg_9136.le hr0) (Nat.cast_nonneg _)
    have := pow_le_pow_left₀ h_loc_5653 hν 2
    rw [Real.sq_sqrt h0] at this
    linarith
  have h_loc_16208 : h_arg_738 * r ≤ Θ := by
    have := mul_le_mul_of_nonneg_left h_loc_12238 h_arg_9136.le
    linarith
  obtain ⟨u, h_loc_23147⟩ := h_loc_11894 (e' := eq - 3 * coordinates_of_weight_operator β r - 2 * sc.n) (e₂ := eq₁ - 3 * coordinates_of_weight_operator β r - 4 * sc.n) (h_arg_120 := h_arg_738 * r)
    hx period_series_value hN h_loc_1937 h_arg_9368 hX s h_loc_13369 h_loc_22310 hlo_118 h_loc_5105 hD0 h_loc_10102 h_le_1001 ho' hrn h_arg_2805 prime_bound_le (by linarith) h_le_1655 (by linarith) h_loc_5653
    h_le_3427 h_loc_16208 (by omega) (by omega) (by omega) h_le_6839
  have blo_104 := h_loc_23147 h_le_394 ζ hζ h_arg_9828 hε0 congruent_one_pow h_loc_19040
  have h_mem_156 : matrix_sequence_bound_1.integer_scale η ≤ integer_threshold η :=
    Int.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) hlt_103.le)
  have h_loc_852 : ∀ P : RootEnumerationCertificate, P.AffineRelationSystem r 0 (matrix_sequence_bound_1.integer_scale η) → P.AffineRelationSystem r k₀ (integer_threshold η) := fun P hP =>
    ⟨hP.1, hP.2.1, hP.2.2.1, fun j k hjk =>
      ⟨le_trans hN.initial_index_nonpos (hP.2.2.2 j k hjk).1, lt_of_lt_of_le (hP.2.2.2 j k hjk).2 h_mem_156⟩⟩
  have h_loc_15679 : ∀ x : AdmissibleScale Φ β r, (root_certificate_at_admissible_scale (β := β) h η h_loc_23096 x).AffineRelationSystem r 0 (matrix_sequence_bound_1.integer_scale η) := sequence_decay_bound hN (affine_relation_at_zero hN s)
  have h_loc_5868 : ∀ x : AdmissibleScale Φ β r, (root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η x).AffineRelationSystem r 0 (matrix_sequence_bound_1.integer_scale η) :=
    root_certificate_of_admissible_scale hN
  have h_loc_19076 : ∀ x : AdmissibleScale Φ β r, (root_certificate_at_admissible_scale (β := β) h η h_loc_23096 x).AffineRelationSystem r k₀ (integer_threshold η) := fun x => h_loc_852 _ (h_loc_15679 x)
  have h_loc_5452 : ∀ x : AdmissibleScale Φ β r, (root_enumeration_of_admissible_scale (Φ := Φ) (β := β) (r := r) h η k₀ x).AffineRelationSystem r k₀ (integer_threshold η) := fun x =>
    ExtendedRiemannHypothesis_1.CutOutInWeight_1.window_affine_relations hN x.1.2 (Nat.lt_succ_iff.mp x.2.isLt)
  have h_loc_23368 : ∀ x : AdmissibleScale Φ β r, (root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η x).AffineRelationSystem r k₀ (integer_threshold η) := fun x =>
    ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.root_certificate_of_nonpos hN.h_pos hN.inv_sq_pos hN.beta_condition hN.beta_le_one_twentieth hN.one_le_rank hN.initial_index_nonpos x
  have h_ne_zero_1249 : 0 ≤ iterated_measure_bound β r := by linarith [(iterated_measure_bound_mem_interval hN).1]
  have h_loc_4871 : (θ : ℝ) = iterated_measure_bound β r := by rw [h_arg_9025]; exact Real.coe_toNNReal _ h_ne_zero_1249
  have h_le_4015 : (sc.T)⁻¹ ≤ (θ : ℝ) := by
    rw [h_loc_4871]
    have : (sc.T)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith [(iterated_measure_bound_mem_interval hN).1]
  have h_le_5931 : (θ : ℝ) ≤ 1 := by rw [h_loc_4871]; exact (iterated_measure_bound_mem_interval hN).2
  have hS0 : 0 ≤ ∑ l, (operator_coordinate_weight β r l : ℝ) := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have h_le_2235 : ∑ l, (operator_coordinate_weight β r l : ℝ) ≤ coordinates_of_weight_operator β r + 1 := coordinate_weight_le_add_one hN
  have h_le_6999 : C₁ ≤ Θ := by linarith
  have h_loc_19426 : (scale_threshold β r : ℝ) = coordinates_of_weight_operator β r + 2 * r := by simp [scale_threshold]
  obtain ⟨h_le_7410, h_arg_4833⟩ := LogExp_1.log_estimate_of_parameter_bounds (S := ∑ l, (operator_coordinate_weight β r l : ℝ)) (W := (Fintype.card (AdmissibleScale Φ β r) : ℝ))
    (ρ := (scale_threshold β r : ℝ)) (X := h_arg_738 * r + 1) hΘ hS0 (by linarith) hD0 h_loc_10102 (by linarith) h_le_6999 log_height_linear_family
    (Nat.cast_nonneg _) h_loc_15201 (Nat.cast_nonneg _) (by linarith)
    (add_nonneg (mul_nonneg h_arg_9136.le hr0) zero_le_one) (by linarith)
  have h_le_6526 : (∑ l, (operator_coordinate_weight β r l : ℝ)) * D + C₁ * h * Fintype.card (AdmissibleScale Φ β r) * scale_threshold β r * (h_arg_738 * r + 1) ≤
      h * Θ ^ 6 := by linarith
  obtain ⟨subgroup_image_eq_orbit⟩ := hsplit (K := root_certificate_at_admissible_scale (β := β) h η h_loc_23096) (P' := root_enumeration_of_admissible_scale (Φ := Φ) (β := β) (r := r) h η k₀)
    (P := root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η) (m := r) (e := eq - 3 * coordinates_of_weight_operator β r - 2 * sc.n)
    (ex := eq - 3 * coordinates_of_weight_operator β r - 4 * sc.n) (e₂ := eq₁ - 3 * coordinates_of_weight_operator β r - 4 * sc.n) (e₃ := eq₁ - 3 * coordinates_of_weight_operator β r - 8 * sc.n)
    (ε := C₁ * h_arg_9828 + Real.sqrt η) (U := U - 3 * Θ) (R := Θ ^ 6) θ u.u hx h_loc_886 hN.initial_index_nonpos hX hrn h_loc_19076 h_loc_5452 h_loc_23368 h_le_4015
    h_le_5931 (admissible_scale_root_certificate hN s) (admissible_measure_apply hN) h_mem_1629 h_mem_1589 (by positivity) le_rfl h_le_7410 h_le_6526
    (add_nonneg (mul_nonneg h_le_3767 h_le_1001) analytic_polynomial_condition_of_special_linear) ho₁ h_le_5057 h_ne_zero_1125 (by linarith) h_le_2104 (by linarith) h_le_4119 hε₁ h_le_394
    (by omega) (by omega) (by omega) (by omega) h_le_941 blo_104 u.rat u.abv u.upper u.mod
  have h_le_8191 : (Θ ^ 6) ^ 3 ≤ Θ ^ 18 := by rw [← pow_mul]
  have h_loc_679 : (∑ l, (operator_coordinate_weight β r l : ℝ)) * D + C₁ * h * Fintype.card (AdmissibleScale Φ β r) * scale_threshold β r * (h_arg_738 * r + 1) + h ≤
      h * Θ ^ 18 := h_arg_4833.trans (mul_le_mul_of_nonneg_left (ten_101 6 18 (by norm_num)) log_height_linear_family)
  have h_le_4754 : (Θ ^ 18) ^ 25 ≤ (N : ℝ) := by rw [← pow_mul]; exact Nat.le_ceil _
  have h_loc_5346 : (22 : ℝ) ≤ Θ ^ 18 := by linarith [le_self_pow₀ h_le_5806 (show 18 ≠ 0 by norm_num)]
  have h_loc_21124 : (sc.T)⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  obtain ⟨v, h_arg_10376, h_arg_14423, h_arg_6382, h_arg_8030⟩ := h_loc_14014 N hx h_loc_6269 h_arg_2062 h_arg_3277 (by positivity) h_le_8191 (by linarith) h_loc_679
    (add_nonneg (add_nonneg (mul_nonneg h_le_3767 h_le_1001) analytic_polynomial_condition_of_special_linear) analytic_polynomial_condition_of_special_linear) ho₂ hrn h_le_5057 h_le_5861 hδ₂ h_le_6436 h_le_3062 h_le_6546 hε₂ h_loc_15679 h_loc_5868 (by norm_num) h_loc_5346 h_lt_227 h_loc_21124
    (by omega) h_le_5439 h_le_4754 h_loc_22178 subgroup_image_eq_orbit
  set D₃ : ℝ := (N : ℝ) * ((∑ l, (operator_coordinate_weight β r l : ℝ)) * D + C₁ * h * Fintype.card (AdmissibleScale Φ β r) * scale_threshold β r *
      (h_arg_738 * r + 1) + h - h * (∑ α, RootEnumerationCertificate.wt (scale_root_certificates_1 θ (root_certificate_at_admissible_scale (β := β) h η h_loc_23096) α) η r 0 (matrix_sequence_bound_1.integer_scale η)) *
      ((eq - 3 * coordinates_of_weight_operator β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) +
      C₃ * h * Fintype.card (AdmissibleScale Φ β r) * N * ((sc.n : ℝ) ^ 2 + (C₁ * h_arg_9828 + Real.sqrt η + η) * sc.n *
        (((eq - 3 * coordinates_of_weight_operator β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) ^ 2) with h_arg_12114
  have hv' : cartier_image_condition v ((Θ ^ 18) ^ 13 * Real.sqrt N) (max D₃ 0)
      (Real.sqrt N * (Θ * o + sc.T ^ (-(9 / 10 : ℝ)) + sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ))) :=
    cartier_image_condition_mono h_arg_10376 le_rfl (le_max_left _ _) le_rfl
  have h_le_1632 : η ≤ 1 / 10 ^ 4 := le_of_le_of_eq h_le_3447 (by norm_num)
  have h_le_1566 : 0 ≤ ∑ x, RootEnumerationCertificate.wt (scale_root_certificates_1 θ (root_certificate_at_admissible_scale (β := β) h η h_loc_23096) x) η r 0 (matrix_sequence_bound_1.integer_scale η) :=
    Finset.sum_nonneg fun x _ => (root_weight_bounds hlt_103 h_le_1632 ((affine_relation_scale_family θ h_loc_15679 x).2.1)).1
  have h_le_5153 : 0 ≤ ∑ x, RootEnumerationCertificate.wt (root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (matrix_sequence_bound_1.integer_scale η) :=
    Finset.sum_nonneg fun x _ => (root_weight_bounds hlt_103 h_le_1632 ((h_loc_5868 x).2.1)).1
  have h_le_7764 : 0 ≤ ((eq - 3 * coordinates_of_weight_operator β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) h_lt_325.le
  have h_le_1466 : max D₃ 0 ≤ h * Θ ^ 700 := by
    refine max_le ?_ (mul_nonneg log_height_linear_family (by positivity))
    exact LogExp_1.polynomial_error_bound hΘ lie_103 h_le_2560 h_arg_4833
      (mul_nonneg (mul_nonneg (mul_nonneg log_height_linear_family h_le_1566) (Nat.cast_nonneg _)) h_lt_325.le) (by linarith) (by linarith) log_height_linear_family
      (Nat.cast_nonneg _) h_loc_15201 form_nonneg_of_mem (by linarith) h_le_6546 (by linarith) h_le_7764 (by linarith)
  have h_loc_20014 : ∀ p : AdmissibleScale Φ β r × Fin N, (root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η p.1).AffineRelationSystem r 0 (matrix_sequence_bound_1.integer_scale η) :=
    fun p => root_certificate_of_admissible_scale hN p.1
  haveI : Nonempty (Fin N) := ⟨⟨0, h_le_1119⟩⟩
  obtain ⟨st⟩ := product_index_transfer (P := fun p : AdmissibleScale Φ β r × Fin N => root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η p.1) (m := r)
    (e₃ := eq₁ - 3 * coordinates_of_weight_operator β r - 8 * sc.n) (e'' := eq₁ - 3 * coordinates_of_weight_operator β r - 9 * sc.n) v hx h_loc_17798 h_arg_2062 h_arg_3277 (by positivity) h_loc_16840
    (le_max_right _ _) h_le_1466 (add_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (add_nonneg (mul_nonneg h_le_3767 h_le_1001) analytic_polynomial_condition_of_special_linear) analytic_polynomial_condition_of_special_linear)) analytic_polynomial_condition_of_special_linear) h_arg_6788 hrn h_loc_15366 h_le_5861 hδ₂ h_le_6436 h_le_3062 h_loc_20014
    hv' h_arg_6382 h_arg_8030 (by positivity) hΛ (mul_nonneg (by positivity) h_lt_227) he₀ h_arg_14423 (by omega) (by omega) (by omega)
  have hM1 : (1 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := by exact_mod_cast Fintype.card_pos
  have h_loc_2935 : (Fintype.card (AdmissibleScale Φ β r) : ℝ) = Fintype.card (Φ × Fin (r + 1)) * ((coordinates_of_weight_operator β r : ℝ) + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)), Fintype.card_fin]; push_cast; ring
  have h_loc_10490 : ∑ x, RootEnumerationCertificate.wt (scale_root_certificates_1 θ (root_certificate_at_admissible_scale (β := β) h η h_loc_23096) x) η r 0 (matrix_sequence_bound_1.integer_scale η) ≤
      Fintype.card (Φ × Fin (r + 1)) * ((coordinates_of_weight_operator β r : ℝ) + 1) * r := by
    rw [← h_loc_2935]
    calc _ ≤ ∑ _x : AdmissibleScale Φ β r, (r : ℝ) :=
          Finset.sum_le_sum fun x _ => (root_weight_bounds hlt_103 h_le_1632 ((affine_relation_scale_family θ h_loc_15679 x).2.1)).2
      _ = _ := by simp
  have h_loc_16939 : ∑ x, RootEnumerationCertificate.wt (root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (matrix_sequence_bound_1.integer_scale η) ≤
      Fintype.card (Φ × Fin (r + 1)) * ((coordinates_of_weight_operator β r : ℝ) + 1) * r := by
    rw [← h_loc_2935]
    calc _ ≤ ∑ _x : AdmissibleScale Φ β r, (r : ℝ) :=
          Finset.sum_le_sum fun x _ => (root_weight_bounds hlt_103 h_le_1632 ((h_loc_5868 x).2.1)).2
      _ = _ := by simp
  have h_mem_603 : (∑ l, (operator_coordinate_weight β r l : ℝ)) * (∑ α, RootEnumerationCertificate.wt (h_loc_23096 α) η r 0 ⌈Real.log 1.9 / η⌉) =
      ∑ x : AdmissibleScale Φ β r, RootEnumerationCertificate.wt (root_certificate_at_admissible_scale (β := β) h η h_loc_23096 x) η r 0 (matrix_sequence_bound_1.integer_scale η) := by
    rw [admissible_root_weight_bound hN h_loc_23096]
    congr 1
    exact Finset.sum_congr rfl fun α _ => (root_weight_at_log_scale hN s α).symm
  have h_loc_16348 : (coordinates_of_weight_operator β r : ℝ) ≤ (60 / β + 1) * sc.n := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 60 * (r : ℝ) / β from div_nonneg (by positivity) hβ.le)
    have h2 : 60 * (r : ℝ) / β ≤ 60 / β * sc.n := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) hβ.le
    have h3 : (coordinates_of_weight_operator β r : ℝ) = (⌈60 * (r : ℝ) / β⌉₊ : ℝ) := rfl
    rw [h3]; linarith
  have h_loc_3683 : (C₁ * h_arg_9828 + Real.sqrt η + η) * sc.n * (((eq - 3 * coordinates_of_weight_operator β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) ^ 2 ≤
      (C₁ + 2) * (sc.n : ℝ) ^ 2 := by
    have frame_residual : 1 * Real.sqrt η ≤ (C₁ + 1) * Real.sqrt η := mul_le_mul_of_nonneg_right (by linarith) h_le_4414
    have mixed_anticommutator_eq_scaled_delta : C₁ * h_arg_9828 + Real.sqrt η + η ≤ (C₁ + 2) * (h_arg_9828 + Real.sqrt η) := by linarith
    have y2 : (((eq - 3 * coordinates_of_weight_operator β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) ^ 2 ≤ (eq : ℝ) ^ 2 :=
      pow_le_pow_left₀ h_le_7764 ((hmono _ _ (by omega)).trans heqL) 2
    calc _ ≤ (C₁ + 2) * (h_arg_9828 + Real.sqrt η) * sc.n * (eq : ℝ) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right mixed_anticommutator_eq_scaled_delta form_nonneg_of_mem) y2 (sq_nonneg _)
            (mul_nonneg (mul_nonneg (by linarith) (by linarith)) form_nonneg_of_mem)
      _ = (C₁ + 2) * ((h_arg_9828 + Real.sqrt η) * sc.n * (eq : ℝ) ^ 2) := by ring
      _ ≤ (C₁ + 2) * (sc.n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h_loc_7038 (by linarith)
  have hle_105 := BasicProperties.linear_growth_bound (h := h) (N := (N : ℝ)) (M := (Fintype.card (Φ × Fin (r + 1)) : ℝ))
    (n := (sc.n : ℝ)) (r := (r : ℝ)) (r' := (coordinates_of_weight_operator β r : ℝ)) (ρ := (scale_threshold β r : ℝ)) (h_arg_738 := h_arg_738) (C₁ := C₁) (C₃ := C₃)
    (E := E) (D := D) (ε := C₁ * h_arg_9828 + Real.sqrt η + η) (L := Real.log 2) (A := 60 / β + 1) (K₁ := C₁ + 2)
    (eq := (eq : ℝ)) (eA := ((eq₁ - 3 * coordinates_of_weight_operator β r - 9 * sc.n : ℕ) : ℝ)) (e' := ((eq - 3 * coordinates_of_weight_operator β r - 2 * sc.n : ℕ) : ℝ))
    log_height_linear_family (by exact_mod_cast h_le_1119) hM1 hn1 hr0 h_loc_12238 ha0 hA h_loc_16348 h_loc_19426 h_arg_9136.le (by linarith) (by linarith) h_loc_1940 h_lt_325.le
    coefficient_norm_4 hD hS0 h_le_2235 h_mem_603 (iterated_measure_root_certificate hN s) h_le_1566 h_loc_10490 h_le_5153 h_loc_16939 (by rw [h_loc_9337]; linarith)
    (by rw [h_loc_9337]; linarith) (by rw [h_loc_17429]; linarith) (by rw [h_loc_17429]; linarith) (by linarith) h_loc_3683
  have h_le_4305 : D₃ + h ≤ h * ((N : ℝ) * ∑ x, RootEnumerationCertificate.wt (root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (matrix_sequence_bound_1.integer_scale η)) *
      (((eq₁ - 3 * coordinates_of_weight_operator β r - 9 * sc.n : ℕ) : ℝ) * Real.log 2) +
      intermediate_field_matrix_condition_8 * h * (Fintype.card (Φ × Fin (r + 1)) * ((coordinates_of_weight_operator β r : ℝ) + 1) * N) * (E + (sc.n : ℝ) ^ 2) := by
    rw [h_arg_12114, h_loc_2935]; exact hle_105
  have h_loc_11782 : ∑ p : AdmissibleScale Φ β r × Fin N, RootEnumerationCertificate.wt (root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η p.1) η r 0 (matrix_sequence_bound_1.integer_scale η) =
      (N : ℝ) * ∑ x, RootEnumerationCertificate.wt (root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (matrix_sequence_bound_1.integer_scale η) := by
    rw [Fintype.sum_prod_type]; simp [Finset.mul_sum]
  have h_loc_18486 : ((Fintype.card (AdmissibleScale Φ β r × Fin N) : ℕ) : ℝ) =
      Fintype.card (Φ × Fin (r + 1)) * ((coordinates_of_weight_operator β r : ℝ) + 1) * N := by
    rw [Fintype.card_prod (AdmissibleScale Φ β r), Fintype.card_fin]; push_cast; rw [h_loc_2935]
  refine (RationalBoxApproximation.mono ?_ ?_ ?_ ?_ st).elim fun s' _ => ⟨s'⟩
  · rw [h_loc_11782, h_loc_18486]
    refine LogExp_1.max_add_step_bound log_height_linear_family ?_ ?_ h_loc_1940 hn1 h_le_5776 h_le_4305
    · exact mul_nonneg (mul_nonneg log_height_linear_family (mul_nonneg lie_103 h_le_5153)) (mul_nonneg (Nat.cast_nonneg _) h_lt_325.le)
    · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 (by linarith))
        (by exact_mod_cast h_le_1119)
  · rw [← pow_mul]
  · exact h_finite_66
  · exact LogExp_1.dist_le_of_approx_minimizers form_nonneg_of_mem prime_bound_le h_le_1655 h_le_4414 h_le_310 (by linarith)

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1
