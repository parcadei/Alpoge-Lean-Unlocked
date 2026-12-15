module

public import P.FiniteMeasureScaleBounds_M03453
public import P.ExistsChartForParameterFiber_M97304
public import P.ExistsIndependentSubsetRankBound_M26152
public import P.DiscreteScaleBounds_M85479

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

private theorem cartier_parameters_nonneg {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] [Nonempty Γ] {y : Inv_100 w Γ}
    {R D o : ℝ} (h : cartier_image_condition y R D o) : 0 ≤ R ∧ 0 ≤ o := by
  obtain ⟨E, J, -, hE, -⟩ := Ari_102.PrimeLocalAnalysis.finsupp_dual_coordinate_relation Γ ∅
  obtain ⟨x, hx, hd⟩ := h E hE
  exact ⟨Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep.IsRat.radius_nonneg_of_is_rat hx, le_trans dist_nonneg hd⟩

private theorem separated_scale_log_bound {S S₁ δ : ℝ} (hr : FiniteIndexData.SeparatedScaleBounds S S₁ δ) : S₁ ^ 7 * Real.log S ≤ 8 * S := by
  have hS : 0 < S := by linarith [hr.bound_refl]
  have hS₁ : 0 ≤ S₁ := by linarith [hr.power_lower_bound]
  have h_loc_19350 : Real.exp (Real.log S / 8) ^ 8 = S := by
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show (8 : ℝ) * (Real.log S / 8) = Real.log S by ring, Real.exp_log hS]
  have exc_101 : 0 ≤ Real.exp (Real.log S / 8) := (Real.exp_pos _).le
  have exh_100 : Real.log S ≤ 8 * Real.exp (Real.log S / 8) := by
    have := Real.add_one_le_exp (Real.log S / 8)
    linarith
  have h_le_6133 : S₁ ≤ Real.exp (Real.log S / 8) := by
    have h_loc_9582 : S₁ ^ 8 ≤ Real.exp (Real.log S / 8) ^ 8 := by rw [h_loc_19350]; exact hr.log_identity
    exact (pow_le_pow_iff_left₀ hS₁ exc_101 (by norm_num)).1 h_loc_9582
  have hle_124 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.bound_refl])
  calc S₁ ^ 7 * Real.log S ≤ Real.exp (Real.log S / 8) ^ 7 * (8 * Real.exp (Real.log S / 8)) :=
        mul_le_mul (pow_le_pow_left₀ hS₁ h_le_6133 7) exh_100 hle_124 (by positivity)
    _ = 8 * Real.exp (Real.log S / 8) ^ 8 := by ring
    _ = 8 * S := by rw [h_loc_19350]

private theorem one_le_log_scale_2 {S S₁ δ : ℝ} (hr : FiniteIndexData.SeparatedScaleBounds S S₁ δ) : 1 ≤ Real.log S₁ := by
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.power_lower_bound
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

private theorem coordinate_weight_le_add_one (β : ℝ) (r : ℕ) : ∑ l, (operator_coordinate_weight β r l : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 1 := by
  have h1 : ∀ l : Fin (coordinates_of_weight_operator β r + 1), (operator_coordinate_weight β r l : ℝ) ≤ 1 := by
    intro l
    unfold operator_coordinate_weight
    rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
    rcases (Nat.cast_nonneg (scale_threshold β r) : (0 : ℝ) ≤ _).eq_or_lt with h | h
    · rw [← h, div_zero]; norm_num
    · rw [div_le_one h]
      have : coordinates_of_weight_operator β r - (l : ℕ) + r ≤ scale_threshold β r := by unfold scale_threshold; omega
      exact_mod_cast this
  calc ∑ l, (operator_coordinate_weight β r l : ℝ) ≤ ∑ _l : Fin (coordinates_of_weight_operator β r + 1), (1 : ℝ) := Finset.sum_le_sum fun l _ => h1 l
    _ = (coordinates_of_weight_operator β r : ℝ) + 1 := by simp


private theorem uniform_coefficient_estimate {ρ r' R s L δ S₁ base_point_free_affine_embedding_principle W level_lattice_pair Gen_100 σ ℓ o finite_sequence_average : ℝ} (h_le_2977 : 2 ≤ ρ) (h_loc_5522 : r' + 2 ≤ ρ)
    (h_ne_zero_529 : 0 ≤ r') (hlo_118 : 0 ≤ R) (hs1 : 1 ≤ s) (coefficient_norm_4 : 1 ≤ L) (prime_bound_le : 0 < δ) (hδ1 : δ ≤ 1) (hSR : 0 ≤ base_point_free_affine_embedding_principle)
    (h_ne_zero_699 : 0 ≤ W) (hK : S₁ * W ≤ 8 * base_point_free_affine_embedding_principle) (h_le_4641 : 0 ≤ level_lattice_pair) (h_loc_10887 : level_lattice_pair ≤ r' + 1) (h_le_6896 : 0 ≤ Gen_100)
    (h_loc_6066 : ρ * (r' + 1) ^ 2 * Gen_100 ≤ base_point_free_affine_embedding_principle / 10 ^ 10) (hC : 10 ^ 12 * ρ * (R + 1 + s * L) * (r' + 1) ≤ S₁)
    (hσ : σ ≤ (r' + 1) * s) (hσ1 : 1 ≤ σ) (hℓ : ℓ ≤ 3 * L) (h_ne_zero_134 : 0 ≤ ℓ) (ho : 0 ≤ o) (hsN : 0 ≤ finite_sequence_average) :
    (r' + 1) * (R + 1) ≤ S₁ ∧ (r' + 1) * Gen_100 + (r' + 1) * W ≤ base_point_free_affine_embedding_principle ∧ σ ≤ S₁ ∧ ρ ≤ S₁ ∧
    (r' + 1) * (R + δ) ≤ S₁ ∧ level_lattice_pair * Gen_100 + (r' + 1) * W ≤ base_point_free_affine_embedding_principle / 10 ^ 9 ∧
    ρ * ((r' + 1) * (R + δ)) + δ + 20 * (ρ + 1) * σ * ℓ + r' + 2 ≤ S₁ ∧
    ρ * (level_lattice_pair * Gen_100 + (r' + 1) * W) + W + (r' + 2) * W ≤ base_point_free_affine_embedding_principle / 10 ^ 9 ∧
    ρ * ((r' + 1) * (R + δ)) + δ + 20 * (ρ + 1) * σ * ℓ + r' + 2 ≤
      ρ * (10 ^ 12 * (R + 1 + s * L) * (r' + 1) - δ) ∧
    ρ * (level_lattice_pair * Gen_100 + (r' + 1) * W) + W + (r' + 2) * W ≤ ρ * (base_point_free_affine_embedding_principle / 10 ^ 8 - W) ∧
    ρ * (finite_sequence_average * o + δ) + δ + (2 * ρ + r' + 3) * δ ≤ ρ * (10 ^ 12 * (finite_sequence_average * o + δ) - δ) := by
  have hN1 : 1 ≤ r' + 1 := by linarith
  have hsL : 1 ≤ s * L := by nlinarith only [hs1, coefficient_norm_4]
  have hA1 : 1 ≤ R + 1 + s * L := by linarith
  have h_le_7320 : 2 ≤ ρ * (r' + 1) := by nlinarith only [h_le_2977, hN1]
  have hB : 1 ≤ (r' + 1) * (R + 1 + s * L) := by nlinarith only [hN1, hA1]
  have h_loc_24806 : 10 ^ 12 * (ρ * ((r' + 1) * (R + 1 + s * L))) ≤ S₁ := by linarith only [hC]
  have h_loc_19218 : 2 ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by nlinarith only [h_le_2977, hB]
  have hP : 10 ^ 12 * (ρ * (r' + 1)) ≤ S₁ := by
    nlinarith only [h_loc_24806, mul_le_mul_of_nonneg_left hA1 (by linarith : (0 : ℝ) ≤ ρ * (r' + 1))]
  have h_loc_19122 : ρ * (r' + 1) * W ≤ 8 * base_point_free_affine_embedding_principle / 10 ^ 12 := by
    nlinarith only [mul_le_mul_of_nonneg_right hP h_ne_zero_699, hK]
  have h_loc_12515 : (r' + 1) * W ≤ 8 * base_point_free_affine_embedding_principle / 10 ^ 12 := by
    nlinarith only [h_loc_19122, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) (by linarith : (0 : ℝ) ≤ r' + 1)) h_ne_zero_699]
  have h_le_3724 : W ≤ 8 * base_point_free_affine_embedding_principle / 10 ^ 12 := by nlinarith only [h_loc_12515, mul_nonneg h_ne_zero_529 h_ne_zero_699]
  have h_le_6304 : ρ * (level_lattice_pair * Gen_100) ≤ base_point_free_affine_embedding_principle / 10 ^ 10 := by
    have h1 : 0 ≤ (r' + 1) ^ 2 - level_lattice_pair := by nlinarith only [h_loc_10887, hN1]
    nlinarith only [h_loc_6066, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ρ) h1) h_le_6896]
  have h_le_8373 : level_lattice_pair * Gen_100 ≤ base_point_free_affine_embedding_principle / 10 ^ 10 := by
    nlinarith only [h_le_6304, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) h_le_4641) h_le_6896]
  have h_le_7164 : (r' + 1) * Gen_100 ≤ base_point_free_affine_embedding_principle / 10 ^ 10 := by
    have h1 : 0 ≤ ρ * (r' + 1) ^ 2 - (r' + 1) := by nlinarith only [h_le_7320, hN1]
    nlinarith only [h_loc_6066, mul_nonneg h1 h_le_6896]
  have h_loc_19003 : (r' + 1) * (R + 1) ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by
    nlinarith only [h_loc_19218, mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) (by linarith : (0 : ℝ) ≤ (r' + 1) * (R + 1 + s * L)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ s * L)]
  have h_le_5426 : σ * ℓ ≤ (r' + 1) * s * (3 * L) :=
    mul_le_mul hσ hℓ h_ne_zero_134 (by nlinarith only [hN1, hs1])
  have h_le_8466 : 0 ≤ σ * ℓ := mul_nonneg (by linarith) h_ne_zero_134
  have h_le_8528 : (ρ + 1) * (σ * ℓ) ≤ 2 * ρ * ((r' + 1) * s * (3 * L)) := by
    nlinarith only [h_le_5426, h_le_8466, h_le_2977, mul_le_mul_of_nonneg_left h_le_5426 (by linarith : (0 : ℝ) ≤ 2 * ρ)]
  have h_le_2163 : ρ * ((r' + 1) * (R + δ)) ≤ ρ * ((r' + 1) * (R + 1)) := by
    have : (r' + 1) * (R + δ) ≤ (r' + 1) * (R + 1) := by nlinarith only [hN1, hδ1]
    exact mul_le_mul_of_nonneg_left this (by linarith)
  have h_loc_18716 : δ + r' + 2 ≤ 2 * (ρ * (r' + 1)) := by nlinarith only [hδ1, h_loc_5522, h_le_2977, hN1]
  have h_loc_15676 : ρ * ((r' + 1) * (R + δ)) + δ + 20 * (ρ + 1) * σ * ℓ + r' + 2 ≤
      122 * (ρ * ((r' + 1) * (R + 1 + s * L))) := by
    have e1 : 20 * (ρ + 1) * σ * ℓ = 20 * ((ρ + 1) * (σ * ℓ)) := by ring
    have e2 : ρ * ((r' + 1) * (R + 1 + s * L)) = ρ * ((r' + 1) * (R + 1)) + ρ * ((r' + 1) * s * L) := by ring
    have spe_100 : 2 * ρ * ((r' + 1) * s * (3 * L)) = 6 * (ρ * ((r' + 1) * s * L)) := by ring
    have h4 : ρ * (r' + 1) ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA1 (by linarith : (0 : ℝ) ≤ r' + 1))
        (by linarith : (0 : ℝ) ≤ ρ)
      linarith only [this]
    have h5 : 0 ≤ ρ * ((r' + 1) * (R + 1)) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ R + 1)
      exact mul_nonneg (by linarith) this
    have abv_100 : 0 ≤ ρ * ((r' + 1) * s * L) := by
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ s)) (by linarith : (0 : ℝ) ≤ L)
      exact mul_nonneg (by linarith) this
    linarith only [e1, e2, spe_100, h_le_8528, h_le_2163, h_loc_18716, h4, h5, abv_100]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [h_loc_19003, h_loc_24806, h_loc_19218]
  · linarith only [h_le_7164, h_loc_12515, hSR]
  · have : (r' + 1) * s ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by
      have h1 : (r' + 1) * s ≤ (r' + 1) * (R + 1 + s * L) := by
        nlinarith only [mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ R + 1),
          mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ s)) (by linarith : (0 : ℝ) ≤ L - 1)]
      nlinarith only [h1, mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) (by linarith : (0 : ℝ) ≤ (r' + 1) * (R + 1 + s * L))]
    linarith only [this, hσ, h_loc_24806, h_loc_19218]
  · nlinarith only [hP, h_le_2977, hN1, mul_nonneg (by linarith : (0 : ℝ) ≤ ρ) h_ne_zero_529]
  · have : (r' + 1) * (R + δ) ≤ (r' + 1) * (R + 1) := by nlinarith only [hN1, hδ1]
    linarith only [this, h_loc_19003, h_loc_24806, h_loc_19218]
  · linarith only [h_le_8373, h_loc_12515, hSR]
  · linarith only [h_loc_15676, h_loc_24806, h_loc_19218]
  · have h1 : (r' + 3) * W ≤ 2 * (ρ * (r' + 1) * W) := by
      nlinarith only [mul_nonneg (by nlinarith only [h_loc_5522, h_le_2977, hN1] : (0 : ℝ) ≤ 2 * (ρ * (r' + 1)) - (r' + 3)) h_ne_zero_699]
    have e : ρ * (level_lattice_pair * Gen_100 + (r' + 1) * W) = ρ * (level_lattice_pair * Gen_100) + ρ * (r' + 1) * W := by ring
    nlinarith only [h1, e, h_le_6304, h_loc_19122, hSR]
  · have h1 : 0 ≤ ρ * ((10 ^ 12 - 122) * ((r' + 1) * (R + 1 + s * L)) - δ) := by
      apply mul_nonneg (by linarith)
      nlinarith only [hB, hδ1]
    nlinarith only [h_loc_15676, h1]
  · have h1 : (r' + 3) * W ≤ 2 * (ρ * (r' + 1) * W) := by
      nlinarith only [mul_nonneg (by nlinarith only [h_loc_5522, h_le_2977, hN1] : (0 : ℝ) ≤ 2 * (ρ * (r' + 1)) - (r' + 3)) h_ne_zero_699]
    have e : ρ * (level_lattice_pair * Gen_100 + (r' + 1) * W) = ρ * (level_lattice_pair * Gen_100) + ρ * (r' + 1) * W := by ring
    have h2 : 0 ≤ (ρ - 1) * (base_point_free_affine_embedding_principle / 10 ^ 8 - W) := mul_nonneg (by linarith) (by linarith only [h_le_3724, hSR])
    nlinarith only [h1, e, h_le_6304, h_loc_19122, hSR, h2, h_le_3724]
  · have h1 : 0 ≤ ρ * (finite_sequence_average * o) := mul_nonneg (by linarith) (mul_nonneg hsN ho)
    have h2 : 0 ≤ ρ * δ := mul_nonneg (by linarith) prime_bound_le.le
    have h3 : 0 ≤ (2 * ρ - r' - 4) * δ := mul_nonneg (by linarith) prime_bound_le.le
    nlinarith only [h1, h2, h3]

private theorem polynomial_scale_approximation {w : com_125.FlatUltrafilterModel} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {q q' : ℕ} [NeZero q] [NeZero q']
    (y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q)) {R D o base_point_free_affine_embedding_principle S₁ hle_112 z : ℝ}
    (hnum : FiniteScaleParameters h η β r k₀) (hr : FiniteIndexData.SeparatedScaleBounds base_point_free_affine_embedding_principle S₁ hle_112) (hy : cartier_image_condition y R D o)
    (hq : Real.log q ≤ z) (hz : 1 ≤ z)
    (hC : (10 : ℝ) ^ 12 * (scale_threshold β r : ℝ) *
      (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁) * ((coordinates_of_weight_operator β r : ℝ) + 1) ≤ S₁)
    (hD : (scale_threshold β r : ℝ) * ((coordinates_of_weight_operator β r : ℝ) + 1) ^ 2 * D ≤ base_point_free_affine_embedding_principle / 10 ^ 10) (i : Fin 3) :
    cartier_image_condition (change_box_modulus (β := β) (some (projective_residue_finset i)) q' (admissible_scale_preimage_shear (β := β) y))
      ((10 : ℝ) ^ 12 * (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁) *
        ((coordinates_of_weight_operator β r : ℝ) + 1))
      (base_point_free_affine_embedding_principle / 10 ^ 8) ((10 : ℝ) ^ 12 * (Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * o + hle_112)) := by
  obtain ⟨hlo_118, h_le_1001⟩ := cartier_parameters_nonneg hy
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hnum.one_le_rank
  have h_loc_19426 : (scale_threshold β r : ℝ) = (coordinates_of_weight_operator β r : ℝ) + 2 * r := by simp [scale_threshold]
  have h_ne_zero_529 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  have h_le_2977 : (2 : ℝ) ≤ scale_threshold β r := by rw [h_loc_19426]; linarith
  have h_lt_505 : (0 : ℝ) < scale_threshold β r := by linarith
  have h_loc_5522 : (coordinates_of_weight_operator β r : ℝ) + 2 ≤ scale_threshold β r := by rw [h_loc_19426]; linarith
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.power_lower_bound
  have h_loc_20382 : (0 : ℝ) < S₁ := by linarith
  have prime_bound_le : 0 < hle_112 := lt_of_lt_of_le (by positivity) hr.inv_scale_le
  have hδ1 : hle_112 ≤ 1 := hr.inv_le_one_1
  have coefficient_norm_4 : 1 ≤ Real.log S₁ := one_le_log_scale_2 hr
  have hSR : 0 ≤ base_point_free_affine_embedding_principle := by linarith [hr.bound_refl]
  have h_ne_zero_699 : 0 ≤ S₁ ^ 6 * Real.log base_point_free_affine_embedding_principle := mul_nonneg (by positivity) (Real.log_nonneg (by linarith [hr.bound_refl]))
  have hK : S₁ * (S₁ ^ 6 * Real.log base_point_free_affine_embedding_principle) ≤ 8 * base_point_free_affine_embedding_principle := by
    have := separated_scale_log_bound hr
    calc S₁ * (S₁ ^ 6 * Real.log base_point_free_affine_embedding_principle) = S₁ ^ 7 * Real.log base_point_free_affine_embedding_principle := by ring
      _ ≤ 8 * base_point_free_affine_embedding_principle := this
  have h_loc_5860 : (0 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z := by positivity
  have hs1 : 1 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have det_eq_weight_two_minor : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) ^ 2 =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1 := Real.sq_sqrt (by linarith)
  have hy' : cartier_image_condition y R (max D 0) o := cartier_image_condition_mono hy le_rfl (le_max_left D 0) le_rfl
  have h_le_6896 : 0 ≤ max D 0 := le_max_right D 0
  have h_loc_6066 : (scale_threshold β r : ℝ) * ((coordinates_of_weight_operator β r : ℝ) + 1) ^ 2 * max D 0 ≤ base_point_free_affine_embedding_principle / 10 ^ 10 := by
    rcases le_total D 0 with hD0 | hD0
    · rw [max_eq_right hD0, mul_zero]; positivity
    · rw [max_eq_left hD0]; exact hD
  have h_loc_10887 : ∑ l, (operator_coordinate_weight β r l : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 1 := coordinate_weight_le_add_one β r
  have h_le_4641 : 0 ≤ ∑ l, (operator_coordinate_weight β r l : ℝ) := Finset.sum_nonneg fun l _ => (operator_coordinate_weight β r l).2
  have hσ2 : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((coordinates_of_weight_operator β r : ℝ) + 1) * z + 1) ^ 2 =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((coordinates_of_weight_operator β r : ℝ) + 1) * z + 1 := Real.sq_sqrt (by positivity)
  have hσ1 : 1 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((coordinates_of_weight_operator β r : ℝ) + 1) * z + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((coordinates_of_weight_operator β r : ℝ) + 1) * z + 1 by
      nlinarith only [h_loc_5860, mul_nonneg h_loc_5860 h_ne_zero_529])
    rwa [Real.sqrt_one] at this
  have h_iff_5 : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((coordinates_of_weight_operator β r : ℝ) + 1) * z + 1) ≤
      ((coordinates_of_weight_operator β r : ℝ) + 1) * Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) := by
    have h0 : 0 ≤ ((coordinates_of_weight_operator β r : ℝ) + 1) * Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) := by positivity
    rw [← Real.sqrt_sq h0]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, det_eq_weight_two_minor]
    nlinarith only [mul_nonneg (mul_nonneg h_ne_zero_529 (by linarith : (0 : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 1)) h_loc_5860, h_ne_zero_529]
  have hH : Real.log (∏ _α : AdmissibleScale Φ β r, (q : ℝ)) ≤
      Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((coordinates_of_weight_operator β r : ℝ) + 1) * z + 1) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hσ2]
    have hcard : ((Fintype.card (AdmissibleScale Φ β r) : ℕ) : ℝ) =
        (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((coordinates_of_weight_operator β r : ℝ) + 1) := by
      simp [AdmissibleScale, Fintype.card_prod]
    rw [hcard]
    have := mul_le_mul_of_nonneg_left hq
      (by positivity : (0 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((coordinates_of_weight_operator β r : ℝ) + 1))
    linarith

  have hsN : 0 ≤ Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) := Real.sqrt_nonneg _
  obtain ⟨-, -, h_loc_10511, -, -, -, -, -, -, -, -⟩ := uniform_coefficient_estimate (ℓ := 0) (o := o) h_le_2977 h_loc_5522 h_ne_zero_529 hlo_118 hs1 coefficient_norm_4 prime_bound_le
    hδ1 hSR h_ne_zero_699 hK h_le_4641 h_loc_10887 h_le_6896 h_loc_6066 hC h_iff_5 hσ1 (by linarith) le_rfl h_le_1001 hsN
  have hℓ : 1 + Real.log (Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((coordinates_of_weight_operator β r : ℝ) + 1) * z + 1) / hle_112) ≤
      3 * Real.log S₁ := by
    have h1 : 1 / hle_112 ≤ S₁ := (one_div_le h_loc_20382 prime_bound_le).mp hr.inv_scale_le
    have h2 : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((coordinates_of_weight_operator β r : ℝ) + 1) * z + 1) / hle_112 ≤ S₁ * S₁ := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul h_loc_10511 h1 (by positivity) h_loc_20382.le
    have h3 := Real.log_le_log (div_pos (by linarith) prime_bound_le) h2
    rw [Real.log_mul h_loc_20382.ne' h_loc_20382.ne'] at h3
    linarith
  have h_ne_zero_134 : 0 ≤ 1 + Real.log (Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((coordinates_of_weight_operator β r : ℝ) + 1) * z + 1) / hle_112) := by
    have := Real.log_nonneg ((one_le_div prime_bound_le).mpr (le_trans hδ1 hσ1))
    linarith
  obtain ⟨c1, c2, -, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation, polynomial_reduction_of_finite_count, polynomial_criterion_of_valuation_bounds, polynomial_elimination_of_local_criteria, rational_representation_exists, polynomial_degree_hypothesis_holds⟩ := uniform_coefficient_estimate (o := o) h_le_2977 h_loc_5522 h_ne_zero_529 hlo_118 hs1 coefficient_norm_4 prime_bound_le
    hδ1 hSR h_ne_zero_699 hK h_le_4641 h_loc_10887 h_le_6896 h_loc_6066 hC h_iff_5 hσ1 hℓ h_ne_zero_134 h_le_1001 hsN
  have hw := ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteMeasureSums_2.weight_index_dimension_bound (β := β) hr (by linarith only [c1]) (by linarith only [c2]) hy'
  have h1 := cartier_image_smul hr (scale_threshold β r : ℝ≥0) (by rw [NNReal.coe_natCast]; exact integer_ring_criterion_of_saturation) (by linarith only [curve_point_bound_of_auxiliary_bounds])
    (by linarith only [valuation_extension_of_approximation]) hw
  simp only [NNReal.coe_natCast] at h1
  have h2 := ExtendedRiemannHypothesis_1.complex_period_condition.finite_weight_family_estimate (q' := fun _ : AdmissibleScale Φ β r => q') hr (some (projective_residue_finset i)) (2 * r : ℝ≥0)
    (by push_cast; linarith only [integer_ring_criterion_of_saturation, h_loc_19426]) hσ1 h_loc_10511 (by simpa using hH)
    (by push_cast; rw [← h_loc_19426]; linarith only [polynomial_reduction_of_finite_count]) (by linarith only [polynomial_criterion_of_valuation_bounds]) h1
  push_cast at h2
  rw [← h_loc_19426] at h2
  have h3 := cartier_image_smul hr ((scale_threshold β r : ℝ≥0)⁻¹) (by
      rw [NNReal.coe_inv, NNReal.coe_natCast]
      have : ((scale_threshold β r : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith) (by linarith only [polynomial_reduction_of_finite_count]) (by linarith only [polynomial_criterion_of_valuation_bounds]) h2
  rw [NNReal.coe_inv, NNReal.coe_natCast] at h3
  refine cartier_image_condition_mono h3 ?_ ?_ ?_
  · have := (inv_mul_le_iff₀ h_lt_505).2 polynomial_elimination_of_local_criteria
    linarith
  · have := (inv_mul_le_iff₀ h_lt_505).2 rational_representation_exists
    linarith
  · have := (inv_mul_le_iff₀ h_lt_505).2 polynomial_degree_hypothesis_holds
    linarith

theorem box_compatibility_estimate : ∃ C : ℝ, 0 < C ∧ ∀ {w : com_125.FlatUltrafilterModel} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {h η β : ℝ} {r : ℕ} {k₀ : ℤ}
    {q q' : ℕ} [NeZero q] [NeZero q'] (y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q))
    {R D o base_point_free_affine_embedding_principle S₁ hle_112 z : ℝ}, FiniteScaleParameters h η β r k₀ → FiniteIndexData.SeparatedScaleBounds base_point_free_affine_embedding_principle S₁ hle_112 → cartier_image_condition y R D o →
    Real.log q ≤ z → 1 ≤ z →
    C * scale_threshold β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (coordinates_of_weight_operator β r + 1) ≤ S₁ →
    scale_threshold β r * (coordinates_of_weight_operator β r + 1) ^ 2 * D ≤ base_point_free_affine_embedding_principle / 10 ^ 10 → ∀ i : Fin 3,
    cartier_image_condition (change_box_modulus (β := β) (some (projective_residue_finset i)) q' (admissible_scale_preimage_shear (β := β) y))
      (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (coordinates_of_weight_operator β r + 1))
      (base_point_free_affine_embedding_principle / 10 ^ 8) (C * (Real.sqrt (coordinates_of_weight_operator β r + 1) * o + hle_112)) := by
  refine ⟨10 ^ 12, by norm_num, ?_⟩
  intro w Φ _ _ h η β r k₀ q q' _ _ y R D o base_point_free_affine_embedding_principle S₁ hle_112 z hnum hr hy hq hz hC hD i
  exact polynomial_scale_approximation y hnum hr hy hq hz hC hD i

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteMeasure_2
