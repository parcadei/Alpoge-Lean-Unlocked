import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

section
variable {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n}

private theorem scale_separation_bound (h : K.ScaleSeparationBounds_1) {ℓ N X₀ h_arg_14502 : ℝ} (hN : 1 ≤ N) (hℓ : 0 ≤ ℓ)
    (h_loc_11491 : ℓ ≤ K.L) (h_le_5730 : 0 ≤ X₀) (h_arg_4140 : K.L * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2)
    (h_le_5304 : 0 ≤ h_arg_14502) (h_arg_12152 : h_arg_14502 ≤ N * (K.Q * K.lam)) :
    ℓ * (N * K.eval_append_rename_right 50 * X₀ + K.eval_append_rename_right 60 * (h_arg_14502 + 2 * (N * K.eval_append_rename_right 50)) + 1) ≤
      N * ((K.eval_append_rename_right 9 - 2 * K.eval_append_rename_right 10) * K.lam * K.J) := by
  have blo_104 := h.scale_j_pos
  have homogeneous_pred := h.eventually_lambda_pos
  have hQ := h.re_quadratic_form_pos
  have hL := h.length_pos_1
  have lie_103 : 0 ≤ N := zero_le_one.trans hN
  have hP : 0 ≤ N * (K.lam * K.J) := mul_nonneg lie_103 (mul_nonneg homogeneous_pred.le blo_104.le)
  have h_loc_10333 : (K.Q : ℝ) ^ 8 * K.eval_append_rename_right 50 = K.eval_append_rename_right 42 :=
    h.scale_pow_mul_shift (a := 8) (i := 42) (j := 50) (by norm_num)
  have h_loc_19638 : (K.Q : ℝ) ^ 31 * K.eval_append_rename_right 73 = K.eval_append_rename_right 42 :=
    h.scale_pow_mul_shift (a := 31) (i := 42) (j := 73) (by norm_num)
  have eL : K.L * K.eval_append_rename_right 60 = K.eval_append_rename_right 73 * K.J := BlockMatrixModel.ScaleSeparationBounds_1.intertwine_shifted_evaluation 60
  have b₁ : ℓ * (N * K.eval_append_rename_right 50 * X₀) ≤ K.eval_append_rename_right 42 * (N * (K.lam * K.J)) / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 :=
      (mul_le_mul_of_nonneg_right h_loc_11491 h_le_5730).trans h_arg_4140
    calc ℓ * (N * K.eval_append_rename_right 50 * X₀) = (N * K.eval_append_rename_right 50) * (ℓ * X₀) := by ring
      _ ≤ (N * K.eval_append_rename_right 50) * ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg lie_103 (h.scale_function_pos 50).le)
      _ = K.eval_append_rename_right 42 * (N * (K.lam * K.J)) / 2 := by rw [← h_loc_10333]; ring
  have b₂ : ℓ * (K.eval_append_rename_right 60 * (h_arg_14502 + 2 * (N * K.eval_append_rename_right 50))) ≤ K.eval_append_rename_right 42 * (N * (K.lam * K.J)) := by
    have h_le_4474 : K.eval_append_rename_right 50 ≤ K.lam := (h.weighted_valuation_bound (Nat.zero_le 50)).trans_eq BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1
    have combine_arithmetic_bounds : h_arg_14502 + 2 * (N * K.eval_append_rename_right 50) ≤ N * (K.Q * K.lam) + 2 * (N * K.lam) := by
      have := mul_le_mul_of_nonneg_left h_le_4474 lie_103
      linarith
    have h_le_3344 : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have h1 := h.mul_pow_le_of_mul_le (i := 1) (j := 31) (by norm_num)
      rw [pow_one] at h1
      linarith [h.one_le_scale_q]
    have h_le_2297 := (h.scale_function_pos 60).le
    have h_le_1325 := (h.scale_function_pos 73).le
    calc ℓ * (K.eval_append_rename_right 60 * (h_arg_14502 + 2 * (N * K.eval_append_rename_right 50)))
        ≤ K.L * (K.eval_append_rename_right 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) :=
          mul_le_mul h_loc_11491 (mul_le_mul_of_nonneg_left combine_arithmetic_bounds h_le_2297)
            (mul_nonneg h_le_2297 (add_nonneg h_le_5304
              (mul_nonneg zero_le_two (mul_nonneg lie_103 (h.scale_function_pos 50).le)))) hL.le
      _ = (K.eval_append_rename_right 73 * ((K.Q : ℝ) + 2)) * (N * (K.lam * K.J)) := by
          rw [show K.L * (K.eval_append_rename_right 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) =
            (K.L * K.eval_append_rename_right 60) * ((K.Q : ℝ) + 2) * (N * K.lam) by ring, eL]; ring
      _ ≤ (K.eval_append_rename_right 73 * (K.Q : ℝ) ^ 31) * (N * (K.lam * K.J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_3344 h_le_1325) hP
      _ = K.eval_append_rename_right 42 * (N * (K.lam * K.J)) := by rw [← h_loc_19638]; ring
  have b₃ : ℓ ≤ K.eval_append_rename_right 42 * (N * (K.lam * K.J)) := by
    have h_loc_1625 : K.L ≤ K.J := div_le_self blo_104.le (h.one_le_relation_prime_pow 13)
    have h1 : 1 ≤ K.eval_append_rename_right 42 * N * K.lam :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.one_le_eval_append_rename_right_of_le_sixty (by norm_num)) hN) h.eventually_one_le_scale_1
    calc ℓ ≤ K.J := h_loc_11491.trans h_loc_1625
      _ ≤ (K.eval_append_rename_right 42 * N * K.lam) * K.J := le_mul_of_one_le_left blo_104.le h1
      _ = K.eval_append_rename_right 42 * (N * (K.lam * K.J)) := by ring
  have hm : 2 * K.eval_append_rename_right 10 + 3 * K.eval_append_rename_right 42 ≤ K.eval_append_rename_right 9 := by
    have c₁ := h.hundred_mul_later_le_earlier (i := 9) (j := 10) (by norm_num)
    have c₂ := h.hundred_mul_later_le_earlier (i := 41) (j := 42) (by norm_num)
    have c₃ := h.weighted_valuation_bound (i := 9) (j := 41) (by norm_num)
    linarith [h.scale_function_pos 9, h.scale_function_pos 10, h.scale_function_pos 42]
  have h_loc_19757 := mul_le_mul_of_nonneg_right hm hP
  have h_le_2870 : 0 ≤ K.eval_append_rename_right 42 * (N * (K.lam * K.J)) := mul_nonneg (h.scale_function_pos 42).le hP
  have hsplit : ℓ * (N * K.eval_append_rename_right 50 * X₀ + K.eval_append_rename_right 60 * (h_arg_14502 + 2 * (N * K.eval_append_rename_right 50)) + 1) =
      ℓ * (N * K.eval_append_rename_right 50 * X₀) + ℓ * (K.eval_append_rename_right 60 * (h_arg_14502 + 2 * (N * K.eval_append_rename_right 50))) + ℓ := by ring
  have hgoal : N * ((K.eval_append_rename_right 9 - 2 * K.eval_append_rename_right 10) * K.lam * K.J) =
      K.eval_append_rename_right 9 * (N * (K.lam * K.J)) - 2 * (K.eval_append_rename_right 10 * (N * (K.lam * K.J))) := by ring
  have h_le_5222 : 2 * (K.eval_append_rename_right 10 * (N * (K.lam * K.J))) + 3 * (K.eval_append_rename_right 42 * (N * (K.lam * K.J))) ≤
      K.eval_append_rename_right 9 * (N * (K.lam * K.J)) := by
    have : (2 * K.eval_append_rename_right 10 + 3 * K.eval_append_rename_right 42) * (N * (K.lam * K.J)) =
        2 * (K.eval_append_rename_right 10 * (N * (K.lam * K.J))) + 3 * (K.eval_append_rename_right 42 * (N * (K.lam * K.J))) := by ring
    linarith
  rw [hsplit, hgoal]
  linarith
end

theorem log_scale_estimate_2 : core_uniformity := by
  intro finite_family_eq finset_card_eq fin_spec natural_number_bound_2 finite_type_eq real_identity A n ι _ _ K dep τ h hs R q m hg N s t y
    hN hst hy
  have cusp_norm_bounds := finite_family_eq K dep τ h hs
  have invariant_eq_prod_one_sub_sq := finset_card_eq K dep τ h hs
  have hq : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have exh_100 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg hq
  have h_ne_zero_134 : 0 ≤ (m : ℝ) * Real.log ((q : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) exh_100
  have h_loc_11491 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hg.hi.trans (by linarith [h.bounded_complexity_polynomial_locus.1])
  obtain ⟨a, h_arg_12763, h_arg_9391, h_arg_708, h_arg_12971⟩ :=
    fin_spec K dep τ h hs N s t ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) hst hg.lo
  have h_loc_10441 : K.LieRepresentationData R.Z (K.exists_complementary_rank_minor (FiniteRelationWitnesses K dep)) a y (N * K.eval_append_rename_right 50) 10 (K.Q ^ 10) :=
    natural_number_bound_2 K h (exists_valuation_adapted_coordinates K dep τ) R.Z a ((N : ℝ≥0) • G.wt dep s t) y _ _ _ R.finite_index_condition_3.1 cusp_norm_bounds.zero_one_two_injective cusp_norm_bounds.kind.2
      h_arg_12763 h_arg_9391 hy
  have pro_100 : K.S.Inv_100 R.Z ((10 : ℕ) * K.π) :=
    ((finite_type_eq K h).2 R.Z (hom_100 K dep τ) R.finite_index_condition_3 cusp_norm_bounds.card.1).1 (fun α => (cusp_norm_bounds.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have h1 := h.mul_pow_le_geometric_moment (i := 10) (j := 59) (by norm_num)
    have h2 := h.one_le_q_pow 10
    omega
  have dst := (real_identity K h R.Z (K.exists_complementary_rank_minor (FiniteRelationWitnesses K dep)) a (exists_polynomial_circuit_coefficients K dep τ) y R.y₀ (N * K.eval_append_rename_right 50) (K.eval_append_rename_right 60)
    10 100 (K.Q ^ 10) 1 pro_100 h_loc_10441 R.representation_data le_rfl (by norm_num) hc).2.1
  have modular_matrix_entry := ((A.exi_101 q).pairing_le_and_dist_sq_le y ((m : ℝ≥0) • R.y₀)).1
  rw [Mri_100.filtration_value_smul, MetricCone.matrix_family_bilinear_form_smul_right, NNReal.coe_natCast] at modular_matrix_entry
  have hb : Real.log ((q : ℕ) : ℝ) * ((m : ℝ) * matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation R.y₀.exists_maximal_ideal_of_valuation) ≤
      Real.log ((q : ℕ) : ℝ) * (A.exi_101 q).b y (R.field_range_le_of_ratios_generate q m) :=
    mul_le_mul_of_nonneg_left modular_matrix_entry exh_100
  have h_le_5730 : 0 ≤ g_of_lefschetz_and_symmetric_operators K.S (exists_polynomial_circuit_coefficients K dep τ) 0 := by unfold g_of_lefschetz_and_symmetric_operators; exact Real.sqrt_nonneg _
  have h_le_5304 : 0 ≤ g_of_lefschetz_and_symmetric_operators K.S a 0 := by unfold g_of_lefschetz_and_symmetric_operators; exact Real.sqrt_nonneg _
  have hI : (m : ℝ) * Real.log ((q : ℕ) : ℝ) * (map_111 K.S (fun x => (a x : ℝ))
      (fun x => (exists_polynomial_circuit_coefficients K dep τ x : ℝ)) - (N * K.eval_append_rename_right 50 * g_of_lefschetz_and_symmetric_operators K.S (exists_polynomial_circuit_coefficients K dep τ) 0 +
        K.eval_append_rename_right 60 * (g_of_lefschetz_and_symmetric_operators K.S a 0 + 2 * (N * K.eval_append_rename_right 50)) + 1)) ≤
      (m : ℝ) * Real.log ((q : ℕ) : ℝ) * matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation R.y₀.exists_maximal_ideal_of_valuation :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dst).1]) h_ne_zero_134
  have hlo_101 := scale_separation_bound h (N := N) (Nat.one_le_cast.2 hN) h_ne_zero_134 h_loc_11491 h_le_5730 invariant_eq_prod_one_sub_sq.all h_le_5304 h_arg_708
  linarith [h_arg_12971, hI, hb, hlo_101]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
