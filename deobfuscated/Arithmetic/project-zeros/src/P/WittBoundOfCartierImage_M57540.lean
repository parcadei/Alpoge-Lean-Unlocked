module
public import P.CoordinatesOfWeightOperator_M75473
public import P.ExistsChartForParameterFiber_M97304
public import P.ExistsIndependentSubsetRankBound_M26152
public import P.BoundOfScaledParameter_M61208
import P.DiscreteScaleBounds_M85479
import P.FiniteCoordinateStabilizerFinite_M94947

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.ExponentialMoments

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

theorem witt_bound_of_cartier_image {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {y : Inv_100 w Γ} {R D o : ℝ} (h : cartier_image_condition y R D o) :
    wit_102 y R o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.range, hd⟩

theorem exists_intermediate_error_scale {base_point_free_affine_embedding_principle S₁ δ : ℝ} (hr : SeparatedScaleBounds base_point_free_affine_embedding_principle S₁ δ) (B P E : ℝ) (hP : 0 ≤ P) :
    ∃ S S₂ : ℝ, SeparatedScaleBounds S S₂ δ ∧ S₁ ≤ S₂ ∧ B ≤ S₂ ∧
      P * E + P * (S₂ ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by
  set S₂ : ℝ := max S₁ B with hS₂
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.power_lower_bound
  have h1 : S₁ ≤ S₂ := le_max_left _ _
  have h_le_3434 : 1 ≤ S₂ := by linarith
  set A : ℝ := 10 ^ 10 * P * max E 0 + 2 * 10 ^ 10 * P * S₂ ^ 6 + S₂ ^ 4 + 10 ^ 6 with hA
  have h_loc_1940 : 0 ≤ max E 0 := le_max_right _ _
  have h_le_3721 : 0 ≤ S₂ ^ 6 := by positivity
  have h_ne_zero_828 : 0 ≤ P * max E 0 := mul_nonneg hP h_loc_1940
  have h_loc_14536 : 0 ≤ P * S₂ ^ 6 := mul_nonneg hP h_le_3721
  have h_le_8763 : (10 : ℝ) ^ 6 ≤ A := by rw [hA]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ S₂) 4]
  have hA1 : 1 ≤ A := by linarith
  have matrix_differential_eq : S₂ ^ 4 ≤ A := by rw [hA]; nlinarith
  have h_le_701 : S₂ ≤ S₂ ^ 4 := by
    calc S₂ = S₂ ^ 1 := (pow_one _).symm
      _ ≤ S₂ ^ 4 := pow_le_pow_right₀ h_le_3434 (by norm_num)
  refine ⟨A ^ 2, S₂, ⟨?_, ?_, ?_, ?_, ?_, hr.inv_le_one_1, ?_⟩, h1, le_max_right _ _, ?_⟩
  · nlinarith
  · linarith
  · nlinarith
  · have : S₂ ^ 8 = (S₂ ^ 4) ^ 2 := by ring
    rw [this]
    exact pow_le_pow_left₀ (by positivity) matrix_differential_eq 2
  · calc 1 / S₂ ≤ 1 / S₁ := one_div_le_one_div_of_le (by linarith) h1
      _ ≤ δ := hr.inv_scale_le
  · obtain ⟨ω, -, -, hω, -⟩ := com_125.exists_bounded_prime_filtration (x := max (10 ^ 6) ((A ^ 2) ^ 140)) (le_max_left _ _)
    exact ⟨ω, le_trans (le_max_right _ _) hω⟩
  · have h_le_7367 : Real.log A ≤ A := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < A)
      linarith
    have exh_100 : Real.log (A ^ 2) ≤ 2 * A := by
      rw [Real.log_pow]; push_cast; linarith
    have hle_124 : 0 ≤ Real.log (A ^ 2) := Real.log_nonneg (by nlinarith)
    have e1 : P * E ≤ P * max E 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hP
    have e2 : P * (S₂ ^ 6 * Real.log (A ^ 2)) ≤ (P * S₂ ^ 6) * (2 * A) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left exh_100 h_loc_14536
    have spe_100 : 10 ^ 10 * (P * max E 0) ≤ A := by rw [hA]; nlinarith
    have finite_prime_condition_of_max_valuation_diff : 2 * 10 ^ 10 * (P * S₂ ^ 6) ≤ A := by rw [hA]; nlinarith
    have integral_polynomial_hypothesis_of_aux_conditions : 10 ^ 10 * (P * max E 0) ≤ A ^ 2 := by nlinarith
    have eval_zero_combination_eq_sq : 10 ^ 10 * ((P * S₂ ^ 6) * (2 * A)) ≤ A ^ 2 := by nlinarith
    nlinarith

theorem coordinate_weight_le_add_one (β : ℝ) (r : ℕ) : ∑ l : Fin (coordinates_of_weight_operator β r + 1), (operator_coordinate_weight β r l : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 1 := by
  have h1 : ∀ l : Fin (coordinates_of_weight_operator β r + 1), (operator_coordinate_weight β r l : ℝ) ≤ 1 := by
    intro l
    have hρ : (0 : ℝ) < (scale_threshold β r : ℝ) ∨ (scale_threshold β r : ℝ) = 0 := by
      rcases Nat.eq_zero_or_pos (scale_threshold β r) with h | h
      · right; simp [h]
      · left; exact_mod_cast h
    unfold operator_coordinate_weight
    push_cast
    rcases hρ with hρ | hρ
    · rw [div_le_one hρ]
      have : (coordinates_of_weight_operator β r - (l : ℕ) + r : ℕ) ≤ scale_threshold β r := by unfold scale_threshold; omega
      exact_mod_cast this
    · rw [hρ, div_zero]; norm_num
  calc ∑ l : Fin (coordinates_of_weight_operator β r + 1), (operator_coordinate_weight β r l : ℝ) ≤ ∑ _l : Fin (coordinates_of_weight_operator β r + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun l _ => h1 l
    _ = (coordinates_of_weight_operator β r : ℝ) + 1 := by simp

theorem eq_zero_of_constant_parameter {w : com_125.FlatUltrafilterModel} {Γ : Type} (c : Γ) {p : w.A.M.F} (hm : p.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hf : bou_100 (fun _ : characteristic_locus => c) p) : p = 0 := by
  have h1 : filtration_level_condition_bounded_filtration_map (fun _ : characteristic_locus => c) p = p :=
    FiniteWeights_9.projection_eq_of_optimality (box_cone_and_is_closed_of_bounded_parameters _).1 (box_cone_and_is_closed_of_bounded_parameters _).2 hf (fun v _ => le_rfl) (pairing_self_eq_norm_sq _).ge
  rw [bounded_filtration_map_const] at h1
  rw [← h1]
  exact (mem_polar_cone_iff_pairing_eq_zero _).1 (mem_polar_cone_of_eq_zero w.A.prod hm)

theorem valuation_filtration_estimate {w : com_125.FlatUltrafilterModel} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    [IsEmpty Φ] {q q' : ℕ} [NeZero q] [NeZero q'] {y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q)}
    {R D o base_point_free_affine_embedding_principle S₁ hle_112 z valuation_filtration_piece : ℝ} (hy : cartier_image_condition y R D o) (ho : 0 ≤ o) (h_loc_4634 : FiniteIndexData.SeparatedScaleBounds base_point_free_affine_embedding_principle S₁ hle_112)
    (h_loc_15205 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (coordinates_of_weight_operator β r + 1) ≤ valuation_filtration_piece)
    (v : marked_geometric_fiber) : wit_102 (change_box_modulus (β := β) v q' (admissible_scale_preimage_shear (β := β) y)) valuation_filtration_piece (200 * (Real.sqrt (coordinates_of_weight_operator β r + 1) * (o + hle_112))) := by
  obtain ⟨X₀, -, -, h_le_5730, -⟩ := finsupp_dual_coordinate_relation (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have hlo_118 : 0 ≤ R := by
    obtain ⟨u, hu, -⟩ := hy X₀ h_le_5730
    exact Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep.IsRat.radius_nonneg_of_is_rat hu
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := h_loc_4634.power_lower_bound
  have hδ : 0 ≤ hle_112 := le_trans (by positivity) h_loc_4634.inv_scale_le
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have hs : 0 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) := Real.sqrt_nonneg _
  have hW : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  have h_loc_6735 : R ≤ valuation_filtration_piece := by
    have e1 : 0 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁ := mul_nonneg hs hL
    have e2 : R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁ ≤
        200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (coordinates_of_weight_operator β r + 1) := by
      have spe_100 : 0 ≤ R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁ := by linarith
      have finite_prime_condition_of_max_valuation_diff : (1 : ℝ) ≤ 200 * ((coordinates_of_weight_operator β r : ℝ) + 1) := by linarith
      nlinarith
    linarith
  have h_loc_10754 : o ≤ 200 * (Real.sqrt (coordinates_of_weight_operator β r + 1) * (o + hle_112)) := by
    have hn : 1 ≤ Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) := by rw [Real.one_le_sqrt]; linarith
    have e1 : o + hle_112 ≤ Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * (o + hle_112) := le_mul_of_one_le_left (by linarith) hn
    linarith
  have hy' := FiniteIndexData.cartier_image_condition_mono hy h_loc_6735 le_rfl h_loc_10754
  have hy0 : y.Y X₀ = 0 := by
    have hX : X₀ = fun _ => default := funext fun _ => Subsingleton.elim _ _
    have hm := y.mean X₀ h_le_5730
    have hf := y.fix X₀ h_le_5730
    rw [hX] at hm hf ⊢
    exact eq_zero_of_constant_parameter _ hm hf
  intro X hX
  have hlo_200 : (change_box_modulus (β := β) v q' (admissible_scale_preimage_shear (β := β) y)).Y X = 0 := by
    have h_loc_8274 : X = fun _ => default := funext fun _ => Subsingleton.elim _ _
    have hm := (change_box_modulus (β := β) v q' (admissible_scale_preimage_shear (β := β) y)).mean X hX
    have hf := (change_box_modulus (β := β) v q' (admissible_scale_preimage_shear (β := β) y)).fix X hX
    rw [h_loc_8274] at hm hf ⊢
    exact eq_zero_of_constant_parameter _ hm hf
  obtain ⟨u, hu, hd⟩ := hy' X₀ h_le_5730
  refine ⟨u, hu.range, ?_⟩
  rw [hlo_200, ← hy0]
  exact hd

theorem analytic_residue_family_bound {w : com_125.FlatUltrafilterModel} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] [Nonempty Φ] {q q' : ℕ} [NeZero q] [NeZero q'] {k₀ : ℤ}
    {y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q)} {R D o base_point_free_affine_embedding_principle S₁ hle_112 z valuation_filtration_piece : ℝ}
    (hN : FiniteScaleParameters h η β r k₀) (hy : cartier_image_condition y R D o) (ho : 0 ≤ o) (h_loc_4634 : FiniteIndexData.SeparatedScaleBounds base_point_free_affine_embedding_principle S₁ hle_112)
    (hz : Real.log q ≤ z) (coordinate_height_bound_one : 1 ≤ z)
    (hS : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (coordinates_of_weight_operator β r + 1) ≤ S₁)
    (h_loc_15205 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (coordinates_of_weight_operator β r + 1) ≤ valuation_filtration_piece)
    (i : Fin 3) : wit_102 (change_box_modulus (β := β) (some (projective_residue_finset i)) q' (admissible_scale_preimage_shear (β := β) y)) valuation_filtration_piece
      (200 * (Real.sqrt (coordinates_of_weight_operator β r + 1) * (o + hle_112))) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
  have h_ne_zero_699 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  have hρ : ((scale_threshold β r : ℕ) : ℝ) = coordinates_of_weight_operator β r + 2 * r := by unfold scale_threshold; push_cast; ring
  have h_le_5827 : (1 : ℝ) ≤ scale_threshold β r := by rw [hρ]; linarith
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := h_loc_4634.power_lower_bound
  have h_loc_20382 : 0 < S₁ := by linarith
  have hδ : 0 < hle_112 := lt_of_lt_of_le (by positivity) h_loc_4634.inv_scale_le
  have hδ1 : hle_112 ≤ 1 := h_loc_4634.inv_le_one_1
  have h_le_3439 : 1 ≤ hle_112 * S₁ := by
    have := h_loc_4634.inv_scale_le
    rw [div_le_iff₀ h_loc_20382] at this
    linarith
  have coefficient_norm_4 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le h_loc_20382]
    have := Real.exp_one_lt_d9
    linarith
  have hM1 : (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) := by
    have : 0 < Fintype.card (Φ × Fin (r + 1)) := Fintype.card_pos
    exact_mod_cast this
  obtain ⟨X₀, -, -, h_le_5730, -⟩ := finsupp_dual_coordinate_relation (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have hlo_118 : 0 ≤ R := by
    obtain ⟨u, hu, -⟩ := hy X₀ h_le_5730
    exact Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep.IsRat.radius_nonneg_of_is_rat hu
  have h_loc_2935 : (Fintype.card (AdmissibleScale Φ β r) : ℝ) = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((coordinates_of_weight_operator β r : ℝ) + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)) (Fin (coordinates_of_weight_operator β r + 1)), Fintype.card_fin]; push_cast; ring
  obtain ⟨M, h_arg_5284⟩ : ∃ M : ℝ, M = (Fintype.card (Φ × Fin (r + 1)) : ℝ) := ⟨_, rfl⟩
  rw [← h_arg_5284] at hS h_loc_15205 hM1 h_loc_2935
  obtain ⟨s, h_arg_579⟩ : ∃ s : ℝ, s = Real.sqrt (M * z) := ⟨_, rfl⟩
  rw [← h_arg_579] at hS h_loc_15205
  have det_eq_weight_two_minor : s ^ 2 = M * z := by rw [h_arg_579]; exact Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := by rw [h_arg_579]; exact Real.sqrt_nonneg _
  obtain ⟨σ, h_arg_14565⟩ : ∃ σ : ℝ, σ = Real.sqrt (M * ((coordinates_of_weight_operator β r : ℝ) + 1) * z) := ⟨_, rfl⟩
  have h_le_6235 : 1 ≤ M * ((coordinates_of_weight_operator β r : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hM1 (by linarith)
  have hσ2 : σ ^ 2 = M * ((coordinates_of_weight_operator β r : ℝ) + 1) * z := by rw [h_arg_14565]; exact Real.sq_sqrt (by positivity)
  have hσ1 : 1 ≤ σ := by rw [h_arg_14565, Real.one_le_sqrt]; exact one_le_mul_of_one_le_of_one_le h_le_6235 coordinate_height_bound_one
  have h_ne_zero_788 : σ ≤ s * ((coordinates_of_weight_operator β r : ℝ) + 1) := by
    have h_loc_5860 : 0 ≤ M * z := by positivity
    have e1 : σ ^ 2 ≤ (s * ((coordinates_of_weight_operator β r : ℝ) + 1)) ^ 2 := by
      rw [hσ2, mul_pow, det_eq_weight_two_minor]
      have e2 : ((coordinates_of_weight_operator β r : ℝ) + 1) ≤ ((coordinates_of_weight_operator β r : ℝ) + 1) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left e2 h_loc_5860
      linarith
    have h_le_6533 : 0 ≤ σ := by linarith
    have exc_101 : 0 ≤ s * ((coordinates_of_weight_operator β r : ℝ) + 1) := by positivity
    nlinarith
  have h_le_7203 : s * ((coordinates_of_weight_operator β r : ℝ) + 1) ≤ S₁ := by
    have e0 : s ≤ s * Real.log S₁ := le_mul_of_one_le_right hs0 coefficient_norm_4
    have e : s * ((coordinates_of_weight_operator β r : ℝ) + 1) ≤ 200 * (R + 1 + s * Real.log S₁) * ((coordinates_of_weight_operator β r : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h_loc_10511 : σ ≤ S₁ := le_trans h_ne_zero_788 h_le_7203
  have h_ne_zero_134 : 0 ≤ Real.log (σ / hle_112) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hℓ : Real.log (σ / hle_112) ≤ 2 * Real.log S₁ := by
    have h1 : σ / hle_112 ≤ S₁ ^ 2 := by
      rw [div_le_iff₀ hδ]
      have e : S₁ ≤ S₁ * (hle_112 * S₁) := le_mul_of_one_le_right h_loc_20382.le h_le_3439
      have e' : S₁ * (hle_112 * S₁) = S₁ ^ 2 * hle_112 := by ring
      linarith
    calc Real.log (σ / hle_112) ≤ Real.log (S₁ ^ 2) := Real.log_le_log (div_pos (by linarith) hδ) h1
      _ = 2 * Real.log S₁ := by rw [Real.log_pow]; push_cast; ring
  obtain ⟨S, S₂, h_le_389, -, h_arg_9033, h_loc_19600⟩ := exists_intermediate_error_scale h_loc_4634
    ((scale_threshold β r : ℝ) * (((coordinates_of_weight_operator β r : ℝ) + 1) * (R + 1)) + 1 +
      20 * ((scale_threshold β r : ℝ) + 1) * σ * (1 + Real.log (σ / hle_112)) + coordinates_of_weight_operator β r + 2 + scale_threshold β r + σ)
    (((scale_threshold β r : ℝ) + 1) * ((coordinates_of_weight_operator β r : ℝ) + 1 + 1) * ((coordinates_of_weight_operator β r : ℝ) + 4)) (max D 0) (by positivity)
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, trace_matrix_mul_vec_eq_zero⟩ := weight_bound_of_scale_domination hρ hr1 h_ne_zero_699 hlo_118 hδ1 hσ1 h_ne_zero_134 h_arg_9033
  have hS0 : 0 ≤ S := by have := h_le_389.bound_refl; linarith
  have h_le_4210 : 0 ≤ S₂ ^ 6 := by have := h_le_389.power_lower_bound; positivity
  have h_le_6265 : 0 ≤ Real.log S := Real.log_nonneg (by have := h_le_389.bound_refl; linarith)
  obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ := weighted_product_error_bound (a := S₂ ^ 6) (b := Real.log S) h_le_5827 h_ne_zero_699 (le_max_left D 0)
    (le_max_right D 0) h_le_4210 h_le_6265 hS0 h_loc_19600
  have h1 := FiniteMeasureSums_2.weight_index_dimension_bound (β := β) h_le_389 f1 g1 hy
  have hsum := coordinate_weight_le_add_one β r
  have h_loc_544 : 0 ≤ ∑ l : Fin (coordinates_of_weight_operator β r + 1), (operator_coordinate_weight β r l : ℝ) :=
    Finset.sum_nonneg fun l _ => NNReal.coe_nonneg _
  have h_mem_1693 : (∑ l : Fin (coordinates_of_weight_operator β r + 1), (operator_coordinate_weight β r l : ℝ)) * D + ((coordinates_of_weight_operator β r : ℝ) + 1) * S₂ ^ 6 * Real.log S ≤
      ((coordinates_of_weight_operator β r : ℝ) + 1) * max D 0 + ((coordinates_of_weight_operator β r : ℝ) + 1) * S₂ ^ 6 * Real.log S := by
    have : (∑ l : Fin (coordinates_of_weight_operator β r + 1), (operator_coordinate_weight β r l : ℝ)) * D ≤ ((coordinates_of_weight_operator β r : ℝ) + 1) * max D 0 :=
      calc (∑ l : Fin (coordinates_of_weight_operator β r + 1), (operator_coordinate_weight β r l : ℝ)) * D
          ≤ (∑ l : Fin (coordinates_of_weight_operator β r + 1), (operator_coordinate_weight β r l : ℝ)) * max D 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) h_loc_544
        _ ≤ ((coordinates_of_weight_operator β r : ℝ) + 1) * max D 0 := mul_le_mul_of_nonneg_right hsum (le_max_right _ _)
    linarith
  have h_loc_21736 := FiniteIndexData.cartier_image_condition_mono h1 le_rfl h_mem_1693 le_rfl
  have h2 := FiniteIndexData.cartier_image_smul h_le_389 (scale_threshold β r : ℝ≥0) (by rw [NNReal.coe_natCast]; exact map_ring_bifiltration_exp_mul_exp) f2 g2 h_loc_21736
  simp only [NNReal.coe_natCast] at h2
  have hH : Real.log (∏ _α : AdmissibleScale Φ β r, (q : ℝ)) ≤ σ ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hσ2, h_loc_2935]
    have tan_101 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ M * ((coordinates_of_weight_operator β r : ℝ) + 1))
    linarith
  have h3 := complex_period_condition.finite_weight_family_estimate (Φ := Φ × Fin (r + 1)) (r := coordinates_of_weight_operator β r) (q := fun _ => q) (q' := fun _ => q')
    h_le_389 (some (projective_residue_finset i)) (2 * r : ℝ≥0) (by push_cast; exact lie_bracket_matrix_intertwine) hσ1 bracket_eq_zero_of_fixed hH
    (by push_cast; linarith [bracket_map_of_fixed_vector]) (by linarith [lift_compatibility_of_intertwining]) h2
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast] at h3
  have h4 := FiniteIndexData.cartier_image_smul h_le_389 ((scale_threshold β r : ℝ≥0)⁻¹) (by rw [NNReal.coe_inv, NNReal.coe_natCast]; exact trace_matrix_mul_vec_eq_zero)
    (by linarith [bracket_map_of_fixed_vector]) (by linarith [lift_compatibility_of_intertwining]) h3
  have h5 := FiniteIndexData.cartier_image_condition_mono h4 (R' := valuation_filtration_piece) (D' := _) (o' := 200 * (Real.sqrt (coordinates_of_weight_operator β r + 1) * (o + hle_112)))
    (by
      rw [NNReal.coe_inv, NNReal.coe_natCast, hρ]
      exact linear_scale_error_estimate h_ne_zero_699 hr1 hlo_118 hδ1 hσ1 h_ne_zero_788 h_ne_zero_134 hℓ coefficient_norm_4 hs0 h_loc_15205)
    le_rfl
    (by
      rw [NNReal.coe_inv, NNReal.coe_natCast, hρ]
      exact sqrt_weight_error_bound h_ne_zero_699 hr1 ho hδ.le)
  exact witt_bound_of_cartier_image h5

theorem scaled_box_filtration_bound : ∃ C : ℝ, 0 < C ∧ ∀ {w : com_125.FlatUltrafilterModel} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {q q' : ℕ} [NeZero q] [NeZero q'] {k₀ : ℤ}
    {y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q)} {R D o base_point_free_affine_embedding_principle S₁ hle_112 z valuation_filtration_piece : ℝ},
    FiniteScaleParameters h η β r k₀ → cartier_image_condition y R D o → 0 ≤ o → FiniteIndexData.SeparatedScaleBounds base_point_free_affine_embedding_principle S₁ hle_112 → Real.log q ≤ z → 1 ≤ z →
    C * scale_threshold β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (coordinates_of_weight_operator β r + 1) ≤ S₁ →
    scale_threshold β r * (coordinates_of_weight_operator β r + 1) ^ 2 * D ≤ base_point_free_affine_embedding_principle / 10 ^ 10 →
    C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (coordinates_of_weight_operator β r + 1) ≤ valuation_filtration_piece →
    ∀ i : Fin 3, wit_102 (change_box_modulus (β := β) (some (projective_residue_finset i)) q' (admissible_scale_preimage_shear (β := β) y)) valuation_filtration_piece
      (C * (Real.sqrt (coordinates_of_weight_operator β r + 1) * (o + hle_112))) := by
  refine ⟨200, by norm_num, ?_⟩
  intro w h η β r Φ _ _ q q' _ _ k₀ y R D o base_point_free_affine_embedding_principle S₁ hle_112 z valuation_filtration_piece hN hy ho h_loc_4634 hz coordinate_height_bound_one hS _ h_loc_15205 i
  obtain ⟨X₀, -, -, h_le_5730, -⟩ := finsupp_dual_coordinate_relation (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have hlo_118 : 0 ≤ R := by
    obtain ⟨u, hu, -⟩ := hy X₀ h_le_5730
    exact Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep.IsRat.radius_nonneg_of_is_rat hu
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
  have h_ne_zero_699 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  have hρ : ((scale_threshold β r : ℕ) : ℝ) = coordinates_of_weight_operator β r + 2 * r := by unfold scale_threshold; push_cast; ring
  have h_le_5827 : (1 : ℝ) ≤ scale_threshold β r := by rw [hρ]; linarith
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith [h_loc_4634.power_lower_bound])
  have hsq : Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) ≤
      Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) := Real.sqrt_le_sqrt (by linarith)
  have hS0 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) *
      (coordinates_of_weight_operator β r + 1) ≤ S₁ :=
    bound_of_scaled_parameter h_le_5827 hsq (Real.sqrt_nonneg _) hL hlo_118 h_ne_zero_699 hS
  have h_le_3319 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) *
      (coordinates_of_weight_operator β r + 1) ≤ valuation_filtration_piece :=
    bound_of_scaled_parameter (ρ := 1) le_rfl hsq (Real.sqrt_nonneg _) hL hlo_118 h_ne_zero_699 (by linarith [h_loc_15205])
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  · exact valuation_filtration_estimate hy ho h_loc_4634 h_le_3319 _
  · exact analytic_residue_family_bound hN hy ho h_loc_4634 hz coordinate_height_bound_one hS0 h_le_3319 i

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.ExponentialMoments
