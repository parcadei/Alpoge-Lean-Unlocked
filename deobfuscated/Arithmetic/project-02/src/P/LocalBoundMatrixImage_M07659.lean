import P.ExistsRingModelOfGaloisRatFunc_M69287

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

namespace meromorphic_differential_condition_1

def local_bound_matrix_image (w : ℂ) : ℝ := ‖w‖⁻¹ * ((1 + ‖w‖) ^ 2)⁻¹

lemma local_matrix_bound_nonneg (w : ℂ) : 0 ≤ local_bound_matrix_image w := by unfold local_bound_matrix_image; positivity

lemma measurable_local_bound_matrix_image : Measurable local_bound_matrix_image := by unfold local_bound_matrix_image; fun_prop

lemma integrable_local_bound_matrix_image : Integrable local_bound_matrix_image := by
  have hm : AEStronglyMeasurable local_bound_matrix_image volume := measurable_local_bound_matrix_image.aestronglyMeasurable
  have hball : IntegrableOn local_bound_matrix_image (Metric.ball (0 : ℂ) 1) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 1) (by simp)
      (by simp) ?_ hm
    refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_of_nonneg (local_matrix_bound_nonneg w), Real.rpow_neg_one, one_mul]
    unfold local_bound_matrix_image
    refine mul_le_of_le_one_right (inv_nonneg.2 (norm_nonneg _)) (inv_le_one_of_one_le₀ ?_)
    exact one_le_pow₀ (by linarith [norm_nonneg w])
  have hout : IntegrableOn local_bound_matrix_image (Metric.ball (0 : ℂ) 1)ᶜ := by
    have hi := ((integrable_one_add_norm (E := ℂ) (μ := volume) (r := 3)
      (by simp; norm_num)).const_mul 2).integrableOn (s := (Metric.ball (0 : ℂ) 1)ᶜ)
    refine Integrable.mono' hi hm.restrict ?_
    refine ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet.compl fun w hw => ?_
    have h1 : 1 ≤ ‖w‖ := by simpa using hw
    have h3 : (1 + ‖w‖) ^ (-(3 : ℝ)) = 1 / (1 + ‖w‖) ^ 3 := by
      rw [Real.rpow_neg (by positivity), one_div]; norm_cast
    rw [Real.norm_of_nonneg (local_matrix_bound_nonneg w), h3]
    unfold local_bound_matrix_image
    rw [← mul_inv, ← one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (1 + ‖w‖)) (sub_nonneg.2 h1)]
  have := hball.union hout
  rwa [Set.union_compl_self, integrableOn_univ] at this

lemma inv_prod_dist_le_sum (s : Finset ℂ) (hs : 3 ≤ s.card) (δ : ℝ) (prime_bound_le : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 2 * δ ≤ ‖a - b‖) (z : ℂ) (hz : ∀ a ∈ s, z ≠ a) :
    (∏ a ∈ s, ‖z - a‖)⁻¹ ≤ (δ / 2)⁻¹ ^ (s.card - 1) * ∑ a ∈ s, local_bound_matrix_image (z - a) := by
  obtain ⟨i, hi, stable_subspace_of_commuting_span⟩ := s.exists_min_image (fun a => ‖z - a‖) (Finset.card_pos.1 (by omega))
  set r := ‖z - i‖ with h_arg_1849
  have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 (hz i hi))
  have h_le_8549 : ∀ a ∈ s.erase i, δ * (1 + r) / 2 ≤ ‖z - a‖ := by
    intro a ha
    obtain ⟨hai, is_unit_of_invertible_change⟩ := Finset.mem_erase.1 ha
    have h1 : r ≤ ‖z - a‖ := stable_subspace_of_commuting_span a is_unit_of_invertible_change
    have h2 : 2 * δ ≤ ‖a - i‖ := hsep a is_unit_of_invertible_change i hi hai
    have h3 : ‖a - i‖ ≤ r + ‖z - a‖ := by
      calc ‖a - i‖ = ‖(z - i) - (z - a)‖ := by ring_nf
        _ ≤ ‖z - i‖ + ‖z - a‖ := norm_sub_le _ _
    nlinarith [mul_le_mul_of_nonneg_right hδ1 hr.le]
  set m := s.card - 1 with hm
  have par_101 : 2 ≤ m := by omega
  have height_bound_prod : (δ * (1 + r) / 2) ^ m ≤ ∏ a ∈ s.erase i, ‖z - a‖ := by
    rw [hm, ← Finset.card_erase_of_mem hi, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) h_le_8549
  have ten_101 : (δ / 2) ^ m * (1 + r) ^ 2 ≤ (δ * (1 + r) / 2) ^ m := by
    rw [show δ * (1 + r) / 2 = δ / 2 * (1 + r) by ring, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) par_101) (by positivity)
  have hsplit : ∏ a ∈ s, ‖z - a‖ = r * ∏ a ∈ s.erase i, ‖z - a‖ :=
    (Finset.mul_prod_erase s (fun a => ‖z - a‖) hi).symm
  have hei_109 : (δ / 2) ^ m * (r * (1 + r) ^ 2) ≤ ∏ a ∈ s, ‖z - a‖ := by
    rw [hsplit]
    calc (δ / 2) ^ m * (r * (1 + r) ^ 2) = r * ((δ / 2) ^ m * (1 + r) ^ 2) := by ring
      _ ≤ r * ∏ a ∈ s.erase i, ‖z - a‖ :=
        mul_le_mul_of_nonneg_left (ten_101.trans height_bound_prod) hr.le
  calc (∏ a ∈ s, ‖z - a‖)⁻¹ ≤ ((δ / 2) ^ m * (r * (1 + r) ^ 2))⁻¹ :=
        inv_anti₀ (by positivity) hei_109
    _ = (δ / 2)⁻¹ ^ m * local_bound_matrix_image (z - i) := by
        unfold local_bound_matrix_image; rw [← h_arg_1849, mul_inv, mul_inv, inv_pow]
    _ ≤ (δ / 2)⁻¹ ^ m * ∑ a ∈ s, local_bound_matrix_image (z - a) :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun a => local_bound_matrix_image (z - a)) (fun a _ => local_matrix_bound_nonneg _) hi)
          (by positivity)

lemma exists_minimal_prime_separators (s : Finset ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 2 * δ ≤ ‖a - b‖ := by
  rcases s.offDiag.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, le_rfl, fun a ha b hb hab => ?_⟩
    have : (a, b) ∈ s.offDiag := Finset.mem_offDiag.2 ⟨ha, hb, hab⟩
    simp [h] at this
  · obtain ⟨p, hp, h_le_2342⟩ := s.offDiag.exists_min_image (fun p => ‖p.1 - p.2‖) h
    obtain ⟨-, -, hp⟩ := Finset.mem_offDiag.1 hp
    have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
    refine ⟨min 1 (‖p.1 - p.2‖ / 2), by positivity, min_le_left _ _, fun a ha b hb hab => ?_⟩
    have := h_le_2342 (a, b) (Finset.mem_offDiag.2 ⟨ha, hb, hab⟩)
    have := min_le_right 1 (‖p.1 - p.2‖ / 2)
    simp only at *
    linarith

end meromorphic_differential_condition_1

theorem meromorphic_differential : meromorphic_differential_condition_1 := by
  refine ⟨fun c p G _ => ?_, fun G hG exists_weighted_homogeneous_monic_relation => ?_⟩
  · unfold paired_integrals_eq_diagonal
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun z => ?_
    simp only [eval_mul, eval_C, enorm_mul, mul_pow]
    exact mul_div_assoc _ _ _
  · have hne_106 : G ≠ 0 := by rintro rfl; simp at exists_weighted_homogeneous_monic_relation
    set s := G.roots.toFinset   with h_arg_4937
    have hnd : G.roots.Nodup    := nodup_roots hG
    have com_102 : s.val = G.roots := by rw [h_arg_4937, Multiset.toFinset_val, hnd.dedup]
    have hcard : s.card = G.natDegree := by
      rw [← IsAlgClosed.card_roots_eq_natDegree, ← com_102]; rfl
    have heval : ∀ z, G.eval z = G.leadingCoeff * ∏ a ∈ s, (z - a) := by
      intro z
      conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := G)
        IsAlgClosed.card_roots_eq_natDegree]
      rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Finset.prod_eq_multiset_prod,
        com_102]
      simp
    have hlc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hne_106
    obtain ⟨δ, prime_bound_le, hδ1, hsep⟩ := meromorphic_differential_condition_1.exists_minimal_prime_separators s
    set K := ‖G.leadingCoeff‖⁻¹ * (δ / 2)⁻¹ ^ (s.card - 1)
    have hint : Integrable (fun z => K * ∑ a ∈ s, meromorphic_differential_condition_1.local_bound_matrix_image (z - a)) :=
      (integrable_finsetSum s fun a _ => meromorphic_differential_condition_1.integrable_local_bound_matrix_image.comp_sub_right a).const_mul K
    have h_loc_13536 : ∀ᵐ z : ℂ, z ∉ (s : Set ℂ) := by
      rw [ae_iff]; simpa using (s.finite_toSet.measure_zero volume)
    unfold paired_integrals_eq_diagonal
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hint.lintegral_lt_top
    filter_upwards [h_loc_13536] with z hz
    have hz' : ∀ a ∈ s, z ≠ a := fun a ha h => hz (h ▸ ha)
    have eva_108 : ∏ a ∈ s, ‖z - a‖ ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun a ha => norm_ne_zero_iff.2 (sub_ne_zero.2 (hz' a ha))
    have h_loc_3456 : ‖G.eval z‖ = ‖G.leadingCoeff‖ * ∏ a ∈ s, ‖z - a‖ := by
      rw [heval, norm_mul, norm_prod]
    have hpos : 0 < ‖G.eval z‖ := by
      rw [h_loc_3456]; exact mul_pos (norm_pos_iff.2 hlc) (lt_of_le_of_ne (by positivity) eva_108.symm)
    rw [eval_one, enorm_one, one_pow, one_div, ← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hpos]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [h_loc_3456, mul_inv]
    have := meromorphic_differential_condition_1.inv_prod_dist_le_sum s (by omega) δ prime_bound_le hδ1 hsep z hz'
    calc ‖G.leadingCoeff‖⁻¹ * (∏ a ∈ s, ‖z - a‖)⁻¹
        ≤ ‖G.leadingCoeff‖⁻¹ * ((δ / 2)⁻¹ ^ (s.card - 1) * ∑ a ∈ s, meromorphic_differential_condition_1.local_bound_matrix_image (z - a)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = K * ∑ a ∈ s, meromorphic_differential_condition_1.local_bound_matrix_image (z - a) := by ring

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
