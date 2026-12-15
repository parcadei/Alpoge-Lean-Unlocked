module
public import P.ProjectorLogWeightBound_M37242

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.valuation_extension_property_5

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100 ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

namespace GaloisInvariant

theorem log_one_add_le_two_sqrt {w : ℝ} (hw : 0 ≤ w) : Real.log (1 + w) ≤ 2 * Real.sqrt w := by
  have h1 : 0 < Real.sqrt (1 + w) := Real.sqrt_pos.mpr (by linarith)
  have h2 : Real.log (1 + w) = 2 * Real.log (Real.sqrt (1 + w)) := by
    rw [Real.log_sqrt (by linarith)]
    ring
  have h3 := Real.log_le_sub_one_of_pos h1
  have h4 : Real.sqrt (1 + w) ≤ 1 + Real.sqrt w := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hw, Real.sqrt_nonneg w]
  rw [h2]
  linarith

theorem sq_log_one_add_le_four_mul {w : ℝ} (hw : 0 ≤ w) : Real.log (1 + w) ^ 2 ≤ 4 * w := by
  have h1 := log_one_add_le_two_sqrt hw
  have h0 : 0 ≤ Real.log (1 + w) := Real.log_nonneg (by linarith)
  have h2 : Real.log (1 + w) ^ 2 ≤ (2 * Real.sqrt w) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : (2 * Real.sqrt w) ^ 2 = 4 * w := by
    rw [mul_pow, Real.sq_sqrt hw]
    ring
  linarith

theorem height_le_of_sum_bounds {C₀ extension_set_of_finset R subgroup_coefficient_ring Λ b : ℝ} (hC₀ : 0 < C₀) (h_ne_85 : 1 ≤ extension_set_of_finset) (hR : 1 ≤ R) (h_le_2046 : 0 ≤ subgroup_coefficient_ring)
    (h_le_3902 : 0 ≤ Λ) (harnack_imaginary_part : 1 ≤ subgroup_coefficient_ring + 1 + Λ)
    (hb : b ≤ 2 * extension_set_of_finset * (subgroup_coefficient_ring + R * Λ + 1 + 2 * C₀ * extension_set_of_finset * R * Λ ^ 2) + (R + 8 * C₀ * extension_set_of_finset * R)) :
    b ≤ (12 * C₀ + 7) * extension_set_of_finset ^ 2 * R * (subgroup_coefficient_ring + 1 + Λ) ^ 2 := by
  set a := subgroup_coefficient_ring + 1 + Λ with ha
  have h_le_6021 : subgroup_coefficient_ring ≤ a := by linarith only [ha, h_le_3902]
  have h_analytic_22 : Λ ≤ a := by linarith only [ha, h_le_2046]
  have hlo_118 : 0 ≤ R := by linarith only [hR]
  have h_loc_15926 : 0 ≤ extension_set_of_finset := by linarith only [h_ne_85]
  have ha0 : 0 ≤ a := by linarith only [harnack_imaginary_part]
  set q := extension_set_of_finset ^ 2 * R * a ^ 2 with hq
  have hA : a ≤ a ^ 2 := by nlinarith only [harnack_imaginary_part]
  have hcc : extension_set_of_finset ≤ extension_set_of_finset ^ 2 := by nlinarith only [h_ne_85]
  have hm : extension_set_of_finset * a ≤ extension_set_of_finset ^ 2 * a ^ 2 := mul_le_mul hcc hA ha0 (sq_nonneg extension_set_of_finset)
  have h_monic_15 : extension_set_of_finset ^ 2 * a ^ 2 ≤ q := by
    have e : q = (extension_set_of_finset ^ 2 * a ^ 2) * R := by rw [hq]; ring
    rw [e]
    exact le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hR
  have hca : extension_set_of_finset * a ≤ q := hm.trans h_monic_15
  have h_le_8000 : extension_set_of_finset * R * a ≤ q := by
    have e1 : extension_set_of_finset * R * a = R * (extension_set_of_finset * a) := by ring
    have e2 : q = R * (extension_set_of_finset ^ 2 * a ^ 2) := by rw [hq]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hm hlo_118
  have t1 : extension_set_of_finset * subgroup_coefficient_ring ≤ q := (mul_le_mul_of_nonneg_left h_le_6021 h_loc_15926).trans hca
  have t2 : extension_set_of_finset * R * Λ ≤ q := (mul_le_mul_of_nonneg_left h_analytic_22 (mul_nonneg h_loc_15926 hlo_118)).trans h_le_8000
  have matrix_submodule_bound_combined : extension_set_of_finset ≤ q := (le_mul_of_one_le_right h_loc_15926 harnack_imaginary_part).trans hca
  have integral_base_of_positive_level : extension_set_of_finset ^ 2 * R * Λ ^ 2 ≤ q :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_le_3902 h_analytic_22 2) (mul_nonneg (sq_nonneg _) hlo_118)
  have polynomial_criterion_of_valuation_reduction : extension_set_of_finset * R ≤ q := (le_mul_of_one_le_right (mul_nonneg h_loc_15926 hlo_118) harnack_imaginary_part).trans h_le_8000
  have valuation_of_lie_reduction_1 : R ≤ q := (le_mul_of_one_le_left hlo_118 h_ne_85).trans polynomial_criterion_of_valuation_reduction
  have finite_dimensional_lift_estimate := mul_le_mul_of_nonneg_left integral_base_of_positive_level hC₀.le
  have h_loc_20064 := mul_le_mul_of_nonneg_left polynomial_criterion_of_valuation_reduction hC₀.le
  have e : 2 * extension_set_of_finset * (subgroup_coefficient_ring + R * Λ + 1 + 2 * C₀ * extension_set_of_finset * R * Λ ^ 2) + (R + 8 * C₀ * extension_set_of_finset * R) =
      2 * (extension_set_of_finset * subgroup_coefficient_ring) + 2 * (extension_set_of_finset * R * Λ) + 2 * extension_set_of_finset + 4 * (C₀ * (extension_set_of_finset ^ 2 * R * Λ ^ 2)) + R +
        8 * (C₀ * (extension_set_of_finset * R)) := by ring
  have e' : (12 * C₀ + 7) * extension_set_of_finset ^ 2 * R * a ^ 2 = 12 * (C₀ * q) + 7 * q := by rw [hq]; ring
  rw [e']
  rw [e] at hb
  linarith only [hb, t1, t2, matrix_submodule_bound_combined, finite_dimensional_lift_estimate, valuation_of_lie_reduction_1, h_loc_20064]

end GaloisInvariant

open GaloisInvariant in
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] in
theorem exists_radial_contraction_constant_1 : ∃ C : ℝ, 1 ≤ C ∧ ∀ (h : MaskedCoefficientBounds L) (extension_set_of_finset : ℝ) (m0 : ℕ), EquivariantRadialContraction h extension_set_of_finset m0 →
    ∀ (p : PadicComplexValuation L) (s : RationalShadowApproximation h p) (x : h.W.M.F) (R B SeparatingLevelCoordinates δ : ℝ), 1 ≤ R → 0 < δ → δ ≤ 1 →
      s.sum_nat_abs_coeff_le ≤ SeparatingLevelCoordinates → h.IsRat x R (B + R * Real.log (2 * R * (1 + h.log_place_weight p * SeparatingLevelCoordinates) / δ)) →
      isi_100 (exi_148 x) * (1 + h.log_place_weight p * SeparatingLevelCoordinates) ≤ δ →
      (h.exists_alg_closed_valuation_extension p).b ((sum_index_at h.toExt).φ x) s.field_range_le_of_ratios_generate ≤
        C * extension_set_of_finset ^ 2 * R * (max B 0 + 1 + Real.log (2 * R * (1 + SeparatingLevelCoordinates) / δ)) ^ 2 := by
  obtain ⟨C₀, hC₀, H⟩ := projector_log_weight_bound (L := L)
  refine ⟨12 * C₀ + 7, by linarith only [hC₀], ?_⟩
  intro h extension_set_of_finset m0 hL p s x R B SeparatingLevelCoordinates δ hR hδ hδ1 hlen hx h_loc_6445
  set w := h.log_place_weight p with h_arg_482
  have extension_size_le : 100 ≤ extension_set_of_finset := hL.hundred
  have h_loc_15926 : 0 ≤ extension_set_of_finset := by linarith only [extension_size_le]
  have hlo_118 : 0 ≤ R := by linarith only [hR]
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card h.D :=
    Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr h.b.index_nonempty)
  have hdc : (Fintype.card h.D : ℝ) ≤ extension_set_of_finset := hL.finite_conjugates_of_integral_tuple
  have hP2 : (2 : ℝ) ≤ (p.1.P : ℕ) := by exact_mod_cast p.1.P.2.two_le
  have h_le_110 : Real.log 2 ≤ Real.log (p.1.P : ℕ) := Real.log_le_log (by norm_num) hP2
  have h_loc_5194 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith only [this]
  have h_loc_18223 : w = Real.log (p.1.P : ℕ) / Fintype.card h.D := rfl
  have has_matrix_derivative_at_ratio : (0 : ℝ) < Fintype.card h.D := by linarith only [exists_normalized_moment_derivative]
  have hw0 : 0 < w := by
    rw [h_loc_18223]
    exact div_pos (by linarith only [h_loc_5194, h_le_110]) has_matrix_derivative_at_ratio
  have hwc : 1 ≤ 2 * extension_set_of_finset * w := by
    rw [h_loc_18223, mul_div_assoc', le_div_iff₀ has_matrix_derivative_at_ratio]
    have := mul_le_mul_of_nonneg_left (le_of_lt (h_loc_5194.trans_le h_le_110)) h_loc_15926
    linarith only [this, hdc]
  have hlen0 : 0 ≤ s.sum_nat_abs_coeff_le := s.exp_succ_sub_exp_nonneg
  have h_le_1255 : 0 ≤ SeparatingLevelCoordinates := le_trans hlen0 hlen
  have h_le_787 : 0 ≤ w * SeparatingLevelCoordinates := mul_nonneg hw0.le h_le_1255
  have h_le_3029 : 0 ≤ w * s.sum_nat_abs_coeff_le := mul_nonneg hw0.le hlen0
  have hwl : w * s.sum_nat_abs_coeff_le ≤ w * SeparatingLevelCoordinates := mul_le_mul_of_nonneg_left hlen hw0.le
  have h_le_8256 : isi_100 (exi_148 x) * (1 + w * s.sum_nat_abs_coeff_le) ≤ 1 := by
    have form_nonneg_of_mem : 0 ≤ isi_100 (exi_148 x) := matrix_norm_nonneg _
    have h2 : isi_100 (exi_148 x) * (1 + w * s.sum_nat_abs_coeff_le) ≤ isi_100 (exi_148 x) * (1 + w * SeparatingLevelCoordinates) :=
      mul_le_mul_of_nonneg_left (by linarith only [hwl]) form_nonneg_of_mem
    linarith only [h2, h_loc_6445, hδ1]
  have key := H h extension_set_of_finset m0 hL p s x R _ hx hR h_le_8256
  set Λ := Real.log (2 * R * (1 + SeparatingLevelCoordinates) / δ) with h_arg_9078
  set ℓ := Real.log (1 + w) with h_arg_11704
  set l1 := Real.log (2 * R * (1 + w * SeparatingLevelCoordinates) / δ) with h_arg_3158
  set exists_square_decomposition_of_quartic := Real.log (2 * R * (1 + w * s.sum_nat_abs_coeff_le)) with h_arg_5868
  have h_le_4723 : R ≤ R * (1 + SeparatingLevelCoordinates) := le_mul_of_one_le_right hlo_118 (by linarith only [h_le_1255])
  have h_le_5215 : 2 ≤ 2 * R * (1 + SeparatingLevelCoordinates) / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith only [h_le_4723, hδ1, hR]
  have h_le_3902 : 0 ≤ Λ := Real.log_nonneg (by linarith only [h_le_5215])
  have h_ne_zero_134 : 0 ≤ ℓ := Real.log_nonneg (by linarith only [hw0])
  have h_le_2679 : ℓ ≤ w := by
    have := Real.log_le_sub_one_of_pos (by linarith only [hw0] : (0 : ℝ) < 1 + w)
    linarith only [this]
  have h_le_7047 : ℓ ^ 2 ≤ 4 * w := sq_log_one_add_le_four_mul hw0.le
  have h_lt_1342 : 0 < 2 * R * (1 + w * SeparatingLevelCoordinates) := by nlinarith only [h_le_787, hR]
  have level_ne_one : l1 ≤ Λ + ℓ := by
    rw [h_arg_3158, h_arg_9078, h_arg_11704, ← Real.log_mul (by linarith only [h_le_5215]) (by linarith only [hw0])]
    apply Real.log_le_log (div_pos h_lt_1342 hδ)
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδ]
    have : 0 ≤ 2 * R * (w + SeparatingLevelCoordinates) := mul_nonneg (by linarith only [hR]) (by linarith only [hw0, h_le_1255])
    nlinarith only [this]
  have h_loc_4416 : 1 ≤ 2 * R * (1 + w * s.sum_nat_abs_coeff_le) := by
    have : 0 ≤ R * (w * s.sum_nat_abs_coeff_le) := mul_nonneg hlo_118 h_le_3029
    nlinarith only [this, hR]
  have h_le_6659 : 0 ≤ exists_square_decomposition_of_quartic := Real.log_nonneg h_loc_4416
  have h_lt_410 : exists_square_decomposition_of_quartic ≤ l1 := by
    apply Real.log_le_log (by linarith only [h_loc_4416])
    rw [le_div_iff₀ hδ]
    have h3 := mul_le_mul_of_nonneg_left hwl (by linarith only [hR] : (0 : ℝ) ≤ 2 * R)
    have h4 : 0 ≤ 2 * R * (1 + w * s.sum_nat_abs_coeff_le) * (1 - δ) :=
      mul_nonneg (by linarith only [h_loc_4416]) (by linarith only [hδ1])
    nlinarith only [h3, h4]
  have h_le_2477 : exists_square_decomposition_of_quartic ^ 2 ≤ 2 * Λ ^ 2 + 8 * w := by
    have h1 : exists_square_decomposition_of_quartic ^ 2 ≤ (Λ + ℓ) ^ 2 := pow_le_pow_left₀ h_le_6659 (h_lt_410.trans level_ne_one) 2
    nlinarith only [h1, sq_nonneg (Λ - ℓ), h_le_7047]
  have h_loc_19980 : B ≤ max B 0 := le_max_left _ _
  have h_le_2046 : 0 ≤ max B 0 := le_max_right _ _
  set b := (h.exists_alg_closed_valuation_extension p).b ((sum_index_at h.toExt).φ x) s.field_range_le_of_ratios_generate with h_arg_11181
  have h_le_7167 : 0 ≤ C₀ * extension_set_of_finset * R := mul_nonneg (mul_nonneg hC₀.le h_loc_15926) hlo_118
  have h_mem_1528 : 0 ≤ max B 0 + R * Λ + 1 + 2 * C₀ * extension_set_of_finset * R * Λ ^ 2 := by
    have h1 : 0 ≤ R * Λ := mul_nonneg hlo_118 h_le_3902
    have h2 : 0 ≤ C₀ * extension_set_of_finset * R * Λ ^ 2 := mul_nonneg h_le_7167 (sq_nonneg _)
    linarith only [h1, h2, h_le_2046]
  have hwb : w * b ≤ (max B 0 + R * Λ + 1 + 2 * C₀ * extension_set_of_finset * R * Λ ^ 2) + w * (R + 8 * C₀ * extension_set_of_finset * R) := by
    have e1 : R * l1 ≤ R * Λ + R * w := by
      have h1 : l1 ≤ Λ + w := by linarith only [level_ne_one, h_le_2679]
      have h2 := mul_le_mul_of_nonneg_left h1 hlo_118
      linarith only [h2, mul_add R Λ w]
    have e2 : C₀ * extension_set_of_finset * R * exists_square_decomposition_of_quartic ^ 2 ≤ C₀ * extension_set_of_finset * R * (2 * Λ ^ 2 + 8 * w) :=
      mul_le_mul_of_nonneg_left h_le_2477 h_le_7167
    nlinarith only [key, e1, e2, h_loc_19980]
  have noe_100 : b ≤ 2 * extension_set_of_finset * (max B 0 + R * Λ + 1 + 2 * C₀ * extension_set_of_finset * R * Λ ^ 2) + (R + 8 * C₀ * extension_set_of_finset * R) := by
    have h1 := le_mul_of_one_le_left h_mem_1528 hwc
    have h2 : w * b ≤ w * (2 * extension_set_of_finset * (max B 0 + R * Λ + 1 + 2 * C₀ * extension_set_of_finset * R * Λ ^ 2) +
        (R + 8 * C₀ * extension_set_of_finset * R)) := by nlinarith only [hwb, h1]
    exact le_of_mul_le_mul_left h2 hw0
  have h_ne_85 : 1 ≤ extension_set_of_finset := by linarith only [extension_size_le]
  have harnack_imaginary_part : 1 ≤ max B 0 + 1 + Λ := by linarith only [h_le_2046, h_le_3902]
  exact height_le_of_sum_bounds hC₀ h_ne_85 hR h_le_2046 h_le_3902 harnack_imaginary_part noe_100

end ExtendedRiemannHypothesis_1.Sub_100.valuation_extension_property_5
