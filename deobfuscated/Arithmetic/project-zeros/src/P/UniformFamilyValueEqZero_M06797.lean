module

public import P.FiniteMeasureScaleBounds_M03453
public import P.ExistsChartForParameterFiber_M97304
public import P.ExistsIndependentSubsetRankBound_M26152
public import P.DiscreteScaleBounds_M85479
public import P.FiniteCoordinateStabilizerFinite_M94947
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.DistResidueMapLe_M30227

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteMeasure_2

theorem pow_mul_log_le_twice {t S : ℝ} (ht : 10 ^ 9 ≤ t) (hS : t ^ 8 ≤ S) :
    t ^ 7 * Real.log S ≤ 2 * S := by
  have exc_101 : 0 < t := by linarith
  have h_loc_19350 : 0 < t ^ 8 := by positivity
  have hS0 : 0 < S := lt_of_lt_of_le h_loc_19350 hS
  have hsq : 16 ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by norm_num) exc_101.le]; linarith
  have h_loc_23497 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_loc_6864 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    rw [Real.log_sqrt exc_101.le]; ring
  have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt exc_101.le
  have h_loc_9582 : 8 * Real.log t ≤ t := by nlinarith
  have hsplit : Real.log S = Real.log (S / t ^ 8) + 8 * Real.log t := by
    rw [Real.log_div hS0.ne' h_loc_19350.ne', Real.log_pow]; push_cast; ring
  have hq : Real.log (S / t ^ 8) ≤ S / t ^ 8 := by
    have := Real.log_le_sub_one_of_pos (div_pos hS0 h_loc_19350); linarith
  have h1 : t ^ 7 * (S / t ^ 8) ≤ S := by
    have e : t ^ 7 * (S / t ^ 8) = S / t := by field_simp
    rw [e]; exact div_le_self hS0.le (by linarith)
  have h2 : t ^ 7 * (8 * Real.log t) ≤ t ^ 8 := by
    have e : t ^ 8 = t ^ 7 * t := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left h_loc_9582 (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ t ^ 7)
  rw [hsplit, mul_add]
  linarith

theorem finite_scale_error_bound {a ρ rr R D' o base_point_free_affine_embedding_principle S₁ δ L P s σ W t : ℝ} (ha : 0 ≤ a) (hρ : ρ = a + 2 * rr)
    (h_loc_5812 : 1 ≤ rr) (hR : 0 ≤ R) (hD' : 0 ≤ D') (ho : 0 ≤ o) (hSR : 0 ≤ base_point_free_affine_embedding_principle)
    (prime_bound_le : 0 ≤ δ) (hδ1 : δ ≤ 1) (hL : 1 ≤ L) (hP0 : 0 ≤ P) (hK : S₁ * P ≤ 2 * base_point_free_affine_embedding_principle) (hs : 1 ≤ s)
    (h_le_6533 : 0 ≤ σ) (hσ : σ ≤ s * (a + 1)) (ht : 0 ≤ t)
    (h_loc_3471 : 10 ^ 12 * ρ * (R + 1 + s * L) * (a + 1) ≤ S₁) (h_loc_1639 : ρ * (a + 1) ^ 2 * D' ≤ base_point_free_affine_embedding_principle / 10 ^ 10)
    (hW : W ≤ a + 1) :
    (a + 1) * (R + 1) ≤ S₁ ∧ (a + 1) * D' + (a + 1) * P ≤ base_point_free_affine_embedding_principle ∧ ρ ≤ S₁ ∧
    W * D' + (a + 1) * P ≤ base_point_free_affine_embedding_principle / 10 ^ 9 ∧
    ρ * ((a + 1) * (R + δ)) + δ ≤ 2 * (ρ * (R + 1 + s * L) * (a + 1)) ∧
    ρ * (W * D' + (a + 1) * P) + P ≤ base_point_free_affine_embedding_principle / 10 ^ 10 + 4 * base_point_free_affine_embedding_principle / 10 ^ 12 ∧ σ ≤ S₁ ∧
    2 * (ρ * (R + 1 + s * L) * (a + 1)) + 20 * (ρ + 1) * σ * (3 * L) + a + 2 ≤
      123 * (ρ * (R + 1 + s * L) * (a + 1)) ∧
    123 * (ρ * (R + 1 + s * L) * (a + 1)) ≤ S₁ ∧
    base_point_free_affine_embedding_principle / 10 ^ 10 + 4 * base_point_free_affine_embedding_principle / 10 ^ 12 + (a + 2) * P ≤ base_point_free_affine_embedding_principle / 10 ^ 9 ∧ ρ⁻¹ ≤ S₁ ∧
    ρ⁻¹ * (123 * (ρ * (R + 1 + s * L) * (a + 1))) + δ ≤ 10 ^ 12 * (R + 1 + s * L) * (a + 1) ∧
    ρ⁻¹ * (base_point_free_affine_embedding_principle / 10 ^ 10 + 4 * base_point_free_affine_embedding_principle / 10 ^ 12 + (a + 2) * P) + P ≤ base_point_free_affine_embedding_principle / 10 ^ 8 ∧
    ρ⁻¹ * (ρ * (t * o + δ) + δ + (2 * ρ + a + 3) * δ) + δ ≤ 10 ^ 12 * (t * o + δ) := by
  have hsL : 1 ≤ s * L := by nlinarith
  have hB1 : 1 ≤ R + 1 + s * L := by linarith
  have harnack_imaginary_part : 1 ≤ a + 1 := by linarith
  have h_le_2977 : 2 ≤ ρ := by linarith
  have h_subset_79 : a + 2 ≤ ρ := by linarith
  have h_lt_505 : 0 < ρ := by linarith
  have h_le_3452 : 0 ≤ ρ * a := mul_nonneg h_lt_505.le ha
  have hV1 : 2 ≤ ρ * (a + 1) := by linarith
  have pB : 0 ≤ ρ * (a + 1) * (R + 1 + s * L - 1) := mul_nonneg (by linarith) (by linarith)
  have hVU : ρ * (a + 1) ≤ ρ * (R + 1 + s * L) * (a + 1) := by linarith
  have h_le_3214 : ρ * (a + 1) ≤ S₁ / 10 ^ 12 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have h_loc_17346 : ρ * (a + 1) * P ≤ 2 * base_point_free_affine_embedding_principle / 10 ^ 12 := by
    have h1 := mul_le_mul_of_nonneg_right h_le_3214 hP0
    have h2 : S₁ / 10 ^ 12 * P = S₁ * P / 10 ^ 12 := by ring
    have h3 : S₁ * P / 10 ^ 12 ≤ 2 * base_point_free_affine_embedding_principle / 10 ^ 12 := div_le_div_of_nonneg_right hK (by norm_num)
    linarith
  have h_le_3870 : 0 ≤ a * P := mul_nonneg ha hP0
  have h_loc_18871 : (a + 1) * P ≤ ρ * (a + 1) * P := by
    have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ ρ - 1) (by linarith : (0:ℝ) ≤ a + 1)) hP0
    linarith
  have h_le_1732 : (a + 1) * D' ≤ ρ * (a + 1) ^ 2 * D' := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ ρ * (a + 1) - 1) (mul_nonneg (by linarith : (0:ℝ) ≤ a + 1) hD')
    linarith
  have h_loc_7224 : W * D' ≤ (a + 1) * D' := mul_le_mul_of_nonneg_right hW hD'
  have hc1 : (a + 1) * (R + 1) ≤ ρ * (R + 1 + s * L) * (a + 1) := by
    have p1 := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ a + 1) (by linarith : (0:ℝ) ≤ ρ - 1))
      (by linarith : (0:ℝ) ≤ R + 1 + s * L)
    have p2 := mul_nonneg (by linarith : (0:ℝ) ≤ a + 1) (by linarith : (0:ℝ) ≤ s * L)
    linarith
  have h_ne_zero_788 : σ ≤ s * L * (a + 1) := by
    have := mul_le_mul_of_nonneg_left hL (by nlinarith : (0:ℝ) ≤ s * (a + 1)); linarith
  have h_loc_13210 : σ * L ≤ (R + 1 + s * L) * (a + 1) := by
    have h1 := mul_le_mul_of_nonneg_right hσ (by linarith : (0:ℝ) ≤ L)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : s * L ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1)
    linarith
  have h_le_6021 : 1 ≤ (R + 1 + s * L) * (a + 1) := one_le_mul_of_one_le_of_one_le hB1 harnack_imaginary_part
  have h_ne_zero_707 : σ ≤ ρ * (R + 1 + s * L) * (a + 1) := by
    have := mul_le_mul_of_nonneg_right (by linarith : s * L ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1)
    have p := mul_nonneg (by linarith : (0:ℝ) ≤ ρ - 1)
      (mul_nonneg (by linarith : (0:ℝ) ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1))
    linarith
  have hE : 20 * (ρ + 1) * σ * (3 * L) ≤ 120 * (ρ * (R + 1 + s * L) * (a + 1)) := by
    have h1 := mul_le_mul_of_nonneg_left h_loc_13210 (by linarith : (0:ℝ) ≤ 60 * (ρ + 1))
    have h2 := mul_le_mul_of_nonneg_right (by linarith : ρ + 1 ≤ 2 * ρ)
      (mul_nonneg (by linarith : (0:ℝ) ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1))
    linarith
  have h_loc_9364 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h_le_2808 : 0 ≤ ρ⁻¹ := inv_nonneg.2 h_lt_505.le
  have h_le_4328 : (a + 2) * P ≤ ρ * (a + 1) * P := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ ρ * (a + 1) - (a + 2)) hP0; linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_, by linarith, by linarith,
    by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (by linarith : R + δ ≤ R + 1) (by linarith : (0:ℝ) ≤ ρ * (a + 1))
    have h2 := mul_nonneg (by linarith : (0:ℝ) ≤ ρ * (a + 1)) (by linarith : (0:ℝ) ≤ s * L)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left 
      (by linarith : W * D' + (a + 1) * P ≤ (a + 1) * D' + (a + 1) * P) h_lt_505.le
    have h2 := mul_nonneg (mul_nonneg h_lt_505.le (by linarith : (0:ℝ) ≤ a + 1)) (mul_nonneg ha hD')
    linarith
  · have e : ρ⁻¹ * (123 * (ρ * (R + 1 + s * L) * (a + 1))) = 123 * ((R + 1 + s * L) * (a + 1)) := by
      field_simp
    rw [e]; linarith
  · have h1 : ρ⁻¹ * (base_point_free_affine_embedding_principle / 10 ^ 10 + 4 * base_point_free_affine_embedding_principle / 10 ^ 12 + (a + 2) * P) ≤
        base_point_free_affine_embedding_principle / 10 ^ 10 + 4 * base_point_free_affine_embedding_principle / 10 ^ 12 + (a + 2) * P :=
      mul_le_of_le_one_left (by positivity) h_loc_9364
    linarith
  · have h1 : ρ⁻¹ * (ρ * (t * o + δ) + δ + (2 * ρ + a + 3) * δ) ≤ t * o + 8 * δ := by
      rw [inv_mul_le_iff₀ h_lt_505]
      have := mul_le_mul_of_nonneg_right (by linarith : a + 4 ≤ 5 * ρ) prime_bound_le
      linarith
    have := mul_nonneg ht ho
    linarith

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem box_residue_approximation {w : com_125.FlatUltrafilterModel} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ]
    {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {q q' : ℕ} [NeZero q] [NeZero q']
    (y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q)) {R D o base_point_free_affine_embedding_principle S₁ hle_112 z : ℝ}
    (hN : FiniteScaleParameters h η β r k₀) (hr : FiniteIndexData.SeparatedScaleBounds base_point_free_affine_embedding_principle S₁ hle_112) (hy : cartier_image_condition y R D o) (hq : Real.log q ≤ z)
    (hz : 1 ≤ z)
    (hS : 10 ^ 12 * scale_threshold β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) *
      (coordinates_of_weight_operator β r + 1) ≤ S₁)
    (hD : scale_threshold β r * (coordinates_of_weight_operator β r + 1) ^ 2 * D ≤ base_point_free_affine_embedding_principle / 10 ^ 10) (i : Fin 3) :
    cartier_image_condition (change_box_modulus (β := β) (some (projective_residue_finset i)) q' (admissible_scale_preimage_shear (β := β) y))
      (10 ^ 12 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (coordinates_of_weight_operator β r + 1))
      (base_point_free_affine_embedding_principle / 10 ^ 8) (10 ^ 12 * (Real.sqrt (coordinates_of_weight_operator β r + 1) * o + hle_112)) := by
  obtain ⟨X₀, -, -, h_le_5730, -⟩ := finsupp_dual_coordinate_relation (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q) ∅
  obtain ⟨y₀, hy₀, hd₀⟩ := hy X₀ h_le_5730
  have hlo_118 : 0 ≤ R := SiegelGeneratorStep.IsRat.radius_nonneg_of_is_rat hy₀
  have h_le_1001 : 0 ≤ o := dist_nonneg.trans hd₀
  have h_loc_19426 : (scale_threshold β r : ℝ) = coordinates_of_weight_operator β r + 2 * r := by unfold scale_threshold; push_cast; ring
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
  have ha0 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  have hS₁ := hr.power_lower_bound
  have h_loc_20382 : 0 < S₁ := by linarith
  have hSR : (100 : ℝ) ≤ base_point_free_affine_embedding_principle := hr.bound_refl
  have hL : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le h_loc_20382]; have := Real.exp_one_lt_d9; linarith
  have h_le_3579 : 0 ≤ Real.log base_point_free_affine_embedding_principle := Real.log_nonneg (by linarith)
  have hP0 : 0 ≤ S₁ ^ 6 * Real.log base_point_free_affine_embedding_principle := by positivity
  have hK : S₁ * (S₁ ^ 6 * Real.log base_point_free_affine_embedding_principle) ≤ 2 * base_point_free_affine_embedding_principle := by
    have := pow_mul_log_le_twice hS₁ hr.log_identity
    linarith [show S₁ * (S₁ ^ 6 * Real.log base_point_free_affine_embedding_principle) = S₁ ^ 7 * Real.log base_point_free_affine_embedding_principle by ring]
  have hδ1 := hr.inv_le_one_1
  have prime_bound_le : 0 < hle_112 := lt_of_lt_of_le (by positivity) hr.inv_scale_le
  have hM1 : (1 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := by exact_mod_cast Fintype.card_pos
  have h_loc_5860 : 1 ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z := by nlinarith
  have hs : 1 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) := Real.one_le_sqrt.2 h_loc_5860
  have hcard : (Fintype.card (AdmissibleScale Φ β r) : ℝ) * z =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z * ((coordinates_of_weight_operator β r : ℝ) + 1) := by
    simp only [AdmissibleScale, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hσ1 : 1 ≤ Real.sqrt ((Fintype.card (AdmissibleScale Φ β r) : ℝ) * z) := by
    rw [Real.one_le_sqrt, hcard]; nlinarith
  have hσ : Real.sqrt ((Fintype.card (AdmissibleScale Φ β r) : ℝ) * z) ≤
      Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * ((coordinates_of_weight_operator β r : ℝ) + 1) := by
    have e : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * ((coordinates_of_weight_operator β r : ℝ) + 1) =
        Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z * ((coordinates_of_weight_operator β r : ℝ) + 1) ^ 2) := by
      rw [Real.sqrt_mul' _ (sq_nonneg ((coordinates_of_weight_operator β r : ℝ) + 1)), Real.sqrt_sq (by linarith)]
    rw [e, hcard]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith))
  have hW : ∑ l, (operator_coordinate_weight β r l : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 1 := by
    have h1 : ∀ l ∈ (Finset.univ : Finset (Fin (coordinates_of_weight_operator β r + 1))), (operator_coordinate_weight β r l : ℝ) ≤ 1 := by
      intro l _
      unfold operator_coordinate_weight
      rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
      refine div_le_one_of_le₀ (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
      unfold scale_threshold; omega
    have := Finset.sum_le_card_nsmul _ _ _ h1
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hy' : cartier_image_condition y R (max D 0) o := cartier_image_condition_mono hy le_rfl (le_max_left _ _) le_rfl
  have h_ne_zero_9 : 0 ≤ max D 0 := le_max_right _ _
  have h_loc_1639 : (scale_threshold β r : ℝ) * ((coordinates_of_weight_operator β r : ℝ) + 1) ^ 2 * max D 0 ≤ base_point_free_affine_embedding_principle / 10 ^ 10 := by
    rcases le_total D 0 with hD0 | hD0
    · rw [max_eq_right hD0]; simp; positivity
    · rw [max_eq_left hD0]; exact hD
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation, polynomial_reduction_of_finite_count, polynomial_criterion_of_valuation_bounds, polynomial_elimination_of_local_criteria, rational_representation_exists, polynomial_degree_hypothesis_holds, hle_128, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ :=
    finite_scale_error_bound (W := ∑ l, (operator_coordinate_weight β r l : ℝ)) (t := Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1)) ha0 h_loc_19426 hr1 hlo_118 h_ne_zero_9
      h_le_1001 (by linarith) prime_bound_le.le hδ1 hL hP0 hK hs (Real.sqrt_nonneg _) hσ (Real.sqrt_nonneg _) hS h_loc_1639 hW
  have h_lt_341 := mul_le_mul_of_nonneg_left (by linarith : R + hle_112 ≤ R + 1)
    (by linarith : (0 : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 1)
  have h1 := FiniteMeasureSums_2.weight_index_dimension_bound (β := β) hr (by linarith [c1]) (by linarith [c2]) hy'
  have h2 := cartier_image_smul hr (scale_threshold β r : ℝ≥0) (by rw [NNReal.coe_natCast]; exact curve_point_vanishing_of_fiber_hypotheses) (by linarith [c1])
    (by linarith [curve_point_bound_of_auxiliary_bounds]) h1
  rw [NNReal.coe_natCast] at h2
  have h_lt_1297 := cartier_image_condition_mono (R' := 2 * ((scale_threshold β r : ℝ) * (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * Real.log S₁) * ((coordinates_of_weight_operator β r : ℝ) + 1)))
    (D' := base_point_free_affine_embedding_principle / 10 ^ 10 + 4 * base_point_free_affine_embedding_principle / 10 ^ 12) h2 (by linarith [valuation_extension_of_approximation])
    (by linarith [polynomial_reduction_of_finite_count]) le_rfl
  have e2 : (((2 * r : ℝ≥0)) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
  have hH : Real.log (∏ _α : AdmissibleScale Φ β r, (q : ℝ)) ≤ (Real.sqrt ((Fintype.card (AdmissibleScale Φ β r) : ℝ) * z)) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
  have h_le_6533 : 0 < Real.sqrt ((Fintype.card (AdmissibleScale Φ β r) : ℝ) * z) := by linarith
  have hlg : 1 + Real.log (Real.sqrt ((Fintype.card (AdmissibleScale Φ β r) : ℝ) * z) / hle_112) ≤ 3 * Real.log S₁ := by
    rw [Real.log_div h_le_6533.ne' prime_bound_le.ne']
    have h1 : Real.log (Real.sqrt ((Fintype.card (AdmissibleScale Φ β r) : ℝ) * z)) ≤ Real.log S₁ := Real.log_le_log h_le_6533 polynomial_criterion_of_valuation_bounds
    have h2 : Real.log (1 / S₁) ≤ Real.log hle_112 := Real.log_le_log (by positivity) hr.inv_scale_le
    rw [one_div, Real.log_inv] at h2
    linarith
  have hm := mul_le_mul_of_nonneg_left hlg
    (by positivity : (0 : ℝ) ≤ 20 * ((scale_threshold β r : ℝ) + 1) * Real.sqrt ((Fintype.card (AdmissibleScale Φ β r) : ℝ) * z))
  have h3 := complex_period_condition.finite_weight_family_estimate (q := fun _ : AdmissibleScale Φ β r => q) (q' := fun _ : AdmissibleScale Φ β r => q') hr
    (some (projective_residue_finset i)) (2 * r : ℝ≥0) (by rw [e2, ← h_loc_19426]; exact curve_point_vanishing_of_fiber_hypotheses) hσ1 polynomial_criterion_of_valuation_bounds hH
    (by rw [e2, ← h_loc_19426]; linarith [polynomial_elimination_of_local_criteria, rational_representation_exists]) (by linarith [polynomial_degree_hypothesis_holds]) h_lt_1297
  rw [e2, ← h_loc_19426] at h3
  have h_le_2638 := cartier_image_condition_mono (R' := 123 * ((scale_threshold β r : ℝ) * (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * Real.log S₁) *
      ((coordinates_of_weight_operator β r : ℝ) + 1)))
    (D' := base_point_free_affine_embedding_principle / 10 ^ 10 + 4 * base_point_free_affine_embedding_principle / 10 ^ 12 + ((coordinates_of_weight_operator β r : ℝ) + 2) * (S₁ ^ 6 * Real.log base_point_free_affine_embedding_principle)) h3
    (by linarith [polynomial_elimination_of_local_criteria]) (by linarith) le_rfl
  have h4 := cartier_image_smul hr ((scale_threshold β r : ℝ≥0)⁻¹) (by rw [NNReal.coe_inv, NNReal.coe_natCast]; exact hle_128)
    (by linarith [rational_representation_exists]) (by linarith [polynomial_degree_hypothesis_holds]) h_le_2638
  rw [NNReal.coe_inv, NNReal.coe_natCast] at h4
  exact cartier_image_condition_mono h4 (by linarith [f1]) (by linarith [f2]) (by linarith [map_ring_bifiltration_exp_mul_exp])

theorem uniform_family_value_eq_zero {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] [Subsingleton Γ] (F : Inv_100 w Γ)
    (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) : F.Y X = 0 := by
  have hm := F.mean X hX
  have hf : bou_100 (fun _ : characteristic_locus => ()) (F.Y X) := fun g _ => F.fix X hX g (Subsingleton.elim _ _)
  have h1 : filtration_level_condition_bounded_filtration_map (fun _ : characteristic_locus => ()) (F.Y X) = F.Y X :=
    FiniteWeights_9.projection_eq_of_optimality (box_cone_and_is_closed_of_bounded_parameters _).1 (box_cone_and_is_closed_of_bounded_parameters _).2 hf (fun v _ => le_rfl) (pairing_self_eq_norm_sq _).ge
  rw [bounded_filtration_map_const] at h1
  rw [← h1]
  exact (mem_polar_cone_iff_pairing_eq_zero _).1 (mem_polar_cone_of_eq_zero w.A.prod hm)

theorem box_residue_estimate {w : com_125.FlatUltrafilterModel} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [IsEmpty Φ]
    {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {q q' : ℕ} [NeZero q] [NeZero q']
    (y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q)) {R D o base_point_free_affine_embedding_principle S₁ hle_112 z : ℝ}
    (hN : FiniteScaleParameters h η β r k₀) (hr : FiniteIndexData.SeparatedScaleBounds base_point_free_affine_embedding_principle S₁ hle_112) (hy : cartier_image_condition y R D o)
    (hD : scale_threshold β r * (coordinates_of_weight_operator β r + 1) ^ 2 * D ≤ base_point_free_affine_embedding_principle / 10 ^ 10) (i : Fin 3) :
    cartier_image_condition (change_box_modulus (β := β) (some (projective_residue_finset i)) q' (admissible_scale_preimage_shear (β := β) y))
      (10 ^ 12 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (coordinates_of_weight_operator β r + 1))
      (base_point_free_affine_embedding_principle / 10 ^ 8) (10 ^ 12 * (Real.sqrt (coordinates_of_weight_operator β r + 1) * o + hle_112)) := by
  obtain ⟨X₀, -, -, h_le_5730, -⟩ := finsupp_dual_coordinate_relation (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q) ∅
  obtain ⟨y₀, hy₀, hd₀⟩ := hy X₀ h_le_5730
  have hlo_118 : 0 ≤ R := SiegelGeneratorStep.IsRat.radius_nonneg_of_is_rat hy₀
  have h_le_1001 : 0 ≤ o := dist_nonneg.trans hd₀
  have e0 : y.Y X₀ = 0 := uniform_family_value_eq_zero y X₀ h_le_5730
  intro X hX
  rw [uniform_family_value_eq_zero _ X hX]
  have hA : w.WeightedFiberEstimate 0 R D o := ⟨y₀, hy₀, by rw [← e0]; exact hd₀⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
  have ha0 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  have hρ : (2 : ℝ) ≤ scale_threshold β r := by
    have : (scale_threshold β r : ℝ) = coordinates_of_weight_operator β r + 2 * r := by unfold scale_threshold; push_cast; ring
    linarith
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith [hr.power_lower_bound])
  have hsL : 0 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * Real.log S₁ :=
    mul_nonneg (Real.sqrt_nonneg _) hL
  have hSR : (0 : ℝ) ≤ base_point_free_affine_embedding_principle := by linarith [hr.bound_refl]
  refine FlatUltrafilterModel.WeightedFiberEstimate.mono _ hA ?_ ?_ ?_
  · have p := mul_nonneg (by linarith : (0 : ℝ) ≤ R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) *
      Real.log S₁) ha0
    nlinarith
  · rcases le_total D 0 with hD0 | hD0
    · have : (0 : ℝ) ≤ base_point_free_affine_embedding_principle / 10 ^ 8 := by positivity
      linarith
    · have h1 : (1 : ℝ) ≤ (scale_threshold β r : ℝ) * ((coordinates_of_weight_operator β r : ℝ) + 1) ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 hD0
      have h3 : base_point_free_affine_embedding_principle / 10 ^ 10 ≤ base_point_free_affine_embedding_principle / 10 ^ 8 := by
        apply div_le_div_of_nonneg_left hSR (by norm_num) (by norm_num)
      linarith
  · have ht : 1 ≤ Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith)
    have h1 := mul_le_mul_of_nonneg_right ht h_le_1001
    linarith [hr.inv_scale_le, show (0 : ℝ) < 1 / S₁ by have := hr.power_lower_bound; positivity]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteMeasure_2
