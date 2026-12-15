module

public import P.FinrankAdjoinLeCardOfGaloisLabels_M36819

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.weighted_order_bound
open MetricCone Had_100 weighted_atlas_transform EquivariantVectorCovectorFamily
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {G B L Z : EquivariantVectorCovectorFamily a} {w η : scalar_extension_condition_1 p M}

structure SharpPairingEstimates (L G : EquivariantVectorCovectorFamily a) (η : scalar_extension_condition_1 p M) : Prop where
  fin : η.transcendental_parameter_condition
  norm_sq_eq_step_sum : isi_100 η ^ 2 = has_line_deriv_at_pairing G G / 2
  full : ∀ s, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators p s) (G.change_box_modulus s) η = has_line_deriv_at_pairing G G / 2
  con : ∀ s, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators p s) (L.change_box_modulus s) η = has_line_deriv_at_pairing L G / 2
  dg : η.coefficient_bound_of_algebraic_independence = has_line_deriv_at_pairing L G

namespace SharpPairingEstimates

theorem valuation_comparison_of_linear_forms (h : SharpPairingEstimates L G η) {s t u} (hst : s ≠ t) (finite_family_of_valuation_bound : s ≠ u) (htu : t ≠ u) :
    Frame η (exists_intermediate_field_with_indep_generators p s) (exists_intermediate_field_with_indep_generators p t) (exists_intermediate_field_with_indep_generators p u) (L.change_box_modulus s) (L.change_box_modulus t) (G.change_box_modulus u) where
  norm_bound_operator_action := (exists_intermediate_field_with_indep_generators p).injective.ne hst
  ac := (exists_intermediate_field_with_indep_generators p).injective.ne finite_family_of_valuation_bound
  eval_eq_zero_of_aeval_eq_zero_of_indep := (exists_intermediate_field_with_indep_generators p).injective.ne htu
  adj_100 := L.compatible_pair_of_ne_1 hst
  fin := h.fin
  dg := by rw [h.con, h.con, h.dg, add_halves]
  full := by rw [norm_sq_eq_add_of_orthogonal, h.norm_sq_eq_step_sum, h.full, two_mul]

theorem exi_113 (h : SharpPairingEstimates L G η) (s) : η.exi_113 (exists_intermediate_field_with_indep_generators p s) = G.change_box_modulus s :=
  recover_scaled_coordinate (by rw [norm_sq_eq_add_of_orthogonal, h.norm_sq_eq_step_sum, h.full, two_mul])

theorem local_weight_eq_mul_of_rank_eq (h : SharpPairingEstimates L G η) (int_109 : theta_transformation_law Z L) (s) :
    TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators p s) (Z.change_box_modulus s) η = has_line_deriv_at_pairing L G / 2 - compatible_submonoid Z L G := by
  obtain ⟨t, u, hst, finite_family_of_valuation_bound, htu⟩ := exists_bool_encoding_iff s
  rw [(h.valuation_comparison_of_linear_forms hst finite_family_of_valuation_bound htu).local_weight_eq_mul_of_rank_eq (elimination_of_distinct_parameters int_109 hst), h.con, compatible_pair_eq_neg_bilinear_form Z L G hst finite_family_of_valuation_bound htu]
  ring

theorem map_ne_zero_and_degree_eq (h : SharpPairingEstimates L G η) (int_109 : theta_transformation_law Z L) :
    finrank_adjoin_le_card_of_galois_labels Z η = (p - 1) * has_line_deriv_at_pairing L G / 2 - (p + 1) * compatible_submonoid Z L G := by
  simp only [weighted_order_bound.map_ne_zero_and_degree_eq, h.local_weight_eq_mul_of_rank_eq int_109, interpolation_sum_eq_coeff, h.dg]
  ring
end SharpPairingEstimates

theorem eq_const_of_sum_bound {x : OnePoint (ZMod p) → ℝ} {n D : ℝ} (hx : ∀ s, x s ≤ n) (hD : ∀ s t, s ≠ t → x s + x t ≤ D)
    (h : (p - 1) * n ≤ ∑ s, x s - D) : (∀ s, x s = n) ∧ D = 2 * n := by
  classical
  have h₁ : ∀ s, x s = n := fun s => by
    obtain ⟨t, u, hst, finite_family_of_valuation_bound, htu⟩ := exists_bool_encoding_iff s
    have h₂ : ∑ v ∈ {s, t, u}, (n - x v) ≤ ∑ v, (n - x v) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => sub_nonneg.2 (hx v)
    rw [Finset.sum_insert (by simp [hst, finite_family_of_valuation_bound]), Finset.sum_pair htu, Finset.sum_sub_distrib, interpolation_sum_eq_coeff] at h₂
    linarith [hD t u htu, hx s]
  obtain ⟨t, u, hst, -, -⟩ := exists_bool_encoding_iff (OnePoint.infty : OnePoint (ZMod p))
  have h₃ := hD _ _ hst
  simp only [h₁, interpolation_sum_eq_coeff] at h h₃
  exact ⟨h₁, by linarith⟩

theorem exists_nonzero_algebraic_specialization (hL : L.equivariant_pair_condition) : ∃ w : scalar_extension_condition_1 p M, SharpPairingEstimates L L w ∧ ((p : ℝ≥0) - 1) • w = has_100 L := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hm : ((p : ℝ≥0) - 1) ≠ 0 := (tsub_pos_of_lt hp).ne'
  have hm' : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by rw [NNReal.coe_sub hp.le]; simp
  have hp' : (p : ℝ) - 1 ≠ 0 := by rw [← hm']; exact_mod_cast hm
  set w : scalar_extension_condition_1 p M := ((p : ℝ≥0) - 1)⁻¹ • has_100 L with hw
  have hS : L.S = (p - 1) * isi_100 (L.change_box_modulus OnePoint.infty) := hL
  have hfin : w.transcendental_parameter_condition := (equivariant_pair_extremality L).fin.smul _
  have h_loc_6445 : isi_100 w ^ 2 = has_line_deriv_at_pairing L L / 2 := by
    rw [hw, gauss_valuation_smul, real_place_factor_sq, hS, NNReal.coe_inv, hm', inv_mul_cancel_left₀ hp', norm_sq_eq_add_of_orthogonal]
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels L w = (p - 1) * (has_line_deriv_at_pairing L L / 2) := by
    have h₁ : finrank_adjoin_le_card_of_galois_labels L w = (((p : ℝ≥0) - 1)⁻¹ : ℝ≥0) * finrank_adjoin_le_card_of_galois_labels L (has_100 L) := TranscendentalParameter.polynomial_growth_smul _ _ _ _
    rw [h₁, affine_line_pairing_eq_square, hS, mul_pow, norm_sq_eq_add_of_orthogonal, NNReal.coe_inv, hm']
    field_simp
  rw [map_ne_zero_and_degree_eq] at exists_weighted_homogeneous_monic_relation
  obtain ⟨h₁, h₂⟩ := eq_const_of_sum_bound (x := fun s => TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators p s) (L.change_box_modulus s) w) (n := has_line_deriv_at_pairing L L / 2) (D := w.coefficient_bound_of_algebraic_independence)
    (fun s => by
      have := pairing_le_sum_sq (exists_intermediate_field_with_indep_generators p s) (L.change_box_modulus s) w
      rw [norm_sq_eq_add_of_orthogonal, h_loc_6445] at this
      linarith)
    (fun s t hst => two_point_depth_weight_le ((exists_intermediate_field_with_indep_generators p).injective.ne hst) (L.compatible_pair_of_ne_1 hst) hfin) exists_weighted_homogeneous_monic_relation.ge
  exact ⟨w, ⟨hfin, h_loc_6445, h₁, h₁, by linarith⟩, by rw [hw, ← mul_smul, mul_inv_cancel₀ hm, _root_.one_smul]⟩

section
variable (hw : SharpPairingEstimates L L w) (h : ScalarRetractionFamily G B L)
include h

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem pairing_decomposition : has_line_deriv_at_pairing L G = has_line_deriv_at_pairing G G + has_line_deriv_at_pairing B G ∧ has_line_deriv_at_pairing L B = has_line_deriv_at_pairing B G + has_line_deriv_at_pairing B B ∧ has_line_deriv_at_pairing L L = has_line_deriv_at_pairing L G + has_line_deriv_at_pairing L B := by
  have hG := h.has_line_deriv_at_pairing G.theta_transformation_refl h.1.symm
  have hB := h.has_line_deriv_at_pairing h.1 B.theta_transformation_refl
  have hL := h.has_line_deriv_at_pairing (h.local_sections_of_radial_contraction G.theta_transformation_refl h.1.symm).symm (h.local_sections_of_radial_contraction h.1 B.theta_transformation_refl).symm
  exact ⟨hG, by rw [hB, pairing_comm_1 G], by rw [hL, pairing_comm_1 G, pairing_comm_1 B]⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem change_eq_sum_of_ne {c e} (hce : c ≠ e) : G.change_box_modulus c = L.change_box_modulus c ⊞₂ B.change_box_modulus e := by
  rw [h.change_box_modulus, HomogeneousEliminationData.presentation_support_restriction (B.compatible_pair_of_ne_1 hce) (elimination_of_distinct_parameters h.1 hce)]

include hw

theorem pairing_eq_neg_half_line_derivative (e) : matrix_family_bilinear_form w (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e)) = -has_line_deriv_at_pairing L B / 2 := by
  have hB : theta_transformation_law L B := h.local_sections_of_radial_contraction h.1 B.theta_transformation_refl
  obtain ⟨t, u, het, h_mem_399, htu⟩ := exists_bool_encoding_iff e
  rw [(hw.valuation_comparison_of_linear_forms het h_mem_399 htu).bilinear_form_eq_of_frame (elimination_of_distinct_parameters hB.symm het), pairing_change_box_modulus hB h_mem_399.symm]

theorem box_norm_sq_eq_half_pairing (e) : isi_100 (w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e)) ^ 2 = has_line_deriv_at_pairing G G / 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := pairing_decomposition h
  rw [norm_add_sq_1, hw.norm_sq_eq_step_sum, ← pairing_self_eq_norm_sq, TranscendentalParameter.bilinear_form_eq_of_frame, box_bilinear_eq_half_pairing B.theta_transformation_refl, pairing_eq_neg_half_line_derivative hw h]
  linarith

theorem frame_of_pairwise_ne {s e c} (lie_weight_generator : s ≠ e) (aev_102 : s ≠ c) (normalized_weight_parameter_eq : e ≠ c) :
    Frame (w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e)) (exists_intermediate_field_with_indep_generators p s) (exists_intermediate_field_with_indep_generators p e) (exists_intermediate_field_with_indep_generators p c) (L.change_box_modulus s) (L.change_box_modulus e) (G.change_box_modulus c) := by
  obtain ⟨h₁, h₂, h₃⟩ := pairing_decomposition h
  have hB : theta_transformation_law L B := h.local_sections_of_radial_contraction h.1 B.theta_transformation_refl
  have hfin : TranscendentalParameter.transcendental_parameter_condition (w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e)) := hw.fin.box (frobenius_transcendence_condition _)
  have exists_weighted_homogeneous_monic_relation := triple_estimate_identity ((exists_intermediate_field_with_indep_generators p).injective.ne lie_weight_generator) ((exists_intermediate_field_with_indep_generators p).injective.ne aev_102) ((exists_intermediate_field_with_indep_generators p).injective.ne normalized_weight_parameter_eq)
    (L.change_box_modulus s) (L.change_box_modulus e) (G.change_box_modulus c) (B.change_box_modulus e) hw.fin
  rw [hw.con, hw.con, hw.dg, pairing_change_box_modulus hB lie_weight_generator, box_bilinear_eq_half_pairing hB, pairing_change_box_modulus h.1 normalized_weight_parameter_eq.symm, pairing_comm_1 G B] at exists_weighted_homogeneous_monic_relation
  have hcon := TranscendentalParameter.estimate_add_limit_le_translate w (exists_intermediate_field_with_indep_generators p c) (L.change_box_modulus c) (B.change_box_modulus e)
  rw [← change_eq_sum_of_ne h normalized_weight_parameter_eq.symm, hw.con, matrix_family_pairing_comm, pairing_eq_neg_half_line_derivative hw h] at hcon
  have htwo := two_point_depth_weight_le ((exists_intermediate_field_with_indep_generators p).injective.ne lie_weight_generator) (L.compatible_pair_of_ne_1 lie_weight_generator) hfin
  have hle := pairing_le_sum_sq (exists_intermediate_field_with_indep_generators p c) (G.change_box_modulus c) (w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e))
  rw [norm_sq_eq_add_of_orthogonal, box_norm_sq_eq_half_pairing hw h] at hle
  refine ⟨(exists_intermediate_field_with_indep_generators p).injective.ne lie_weight_generator, (exists_intermediate_field_with_indep_generators p).injective.ne aev_102, (exists_intermediate_field_with_indep_generators p).injective.ne normalized_weight_parameter_eq, L.compatible_pair_of_ne_1 lie_weight_generator, hfin, ?_, ?_⟩
  · linarith
  · rw [norm_sq_eq_add_of_orthogonal, box_norm_sq_eq_half_pairing hw h]
    linarith

theorem half_pairing_le_box_bound (e) : has_line_deriv_at_pairing L G / 2 ≤ matrix_family_bilinear_form w (w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e)) := by
  obtain ⟨-, -, h₃⟩ := pairing_decomposition h
  have h₄ := pairing_box_add_of_opposite w w (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e))
  rw [pairing_self_eq_norm_sq, hw.norm_sq_eq_step_sum, pairing_eq_neg_half_line_derivative hw h] at h₄
  linarith

theorem translated_weight_independent (s e) : w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus s) = w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e) := by
  by_cases lie_weight_generator : s = e
  · rw [lie_weight_generator]
  obtain ⟨h₁, h₂, h₃⟩ := pairing_decomposition h
  have hB : theta_transformation_law L B := h.local_sections_of_radial_contraction h.1 B.theta_transformation_refl
  obtain ⟨c, aev_102, normalized_weight_parameter_eq⟩ := exists_ne_pair s e
  have h₄ := (frame_of_pairwise_ne hw h lie_weight_generator aev_102 normalized_weight_parameter_eq).bilinear_form_eq_of_frame (elimination_of_distinct_parameters hB.symm lie_weight_generator)
  rw [pairing_change_box_modulus h.1 aev_102.symm, pairing_comm_1 G B] at h₄
  have h₅ := pairing_box_add_of_opposite (w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e)) w (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus s))
  have h₆ := half_pairing_le_box_bound hw h e
  rw [matrix_family_pairing_comm] at h₆
  refine (eq_of_sq_le_of_pairing_le ?_).symm
  rw [box_norm_sq_eq_half_pairing hw h, box_norm_sq_eq_half_pairing hw h]
  linarith

theorem sharp_of_translation (e) : SharpPairingEstimates L G (w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e)) := by
  have hG : theta_transformation_law L G := h.local_sections_of_radial_contraction G.theta_transformation_refl h.1.symm
  have hfin : TranscendentalParameter.transcendental_parameter_condition (w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e)) := hw.fin.box (frobenius_transcendence_condition _)
  have h_loc_12449 : ∀ s, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators p s) (G.change_box_modulus s) (w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e)) = has_line_deriv_at_pairing G G / 2 := fun s => by
    obtain ⟨t, u, hst, finite_family_of_valuation_bound, htu⟩ := exists_bool_encoding_iff s
    have h₁ := (frame_of_pairwise_ne hw h htu hst.symm finite_family_of_valuation_bound.symm).full
    have h₂ := pairing_le_sum_sq (exists_intermediate_field_with_indep_generators p s) (G.change_box_modulus s) (w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus u))
    rw [norm_sq_eq_add_of_orthogonal, box_norm_sq_eq_half_pairing hw h, translated_weight_independent hw h u e] at h₁ h₂
    linarith
  have hcon : ∀ s, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators p s) (L.change_box_modulus s) (w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e)) = has_line_deriv_at_pairing L G / 2 := fun s => by
    have h₁ := TranscendentalParameter.depth_weight_le_pairing (w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e)) (exists_intermediate_field_with_indep_generators p s) (L.change_box_modulus s)
    rw [recover_scaled_coordinate (z := G.change_box_modulus s) (by rw [norm_sq_eq_add_of_orthogonal, box_norm_sq_eq_half_pairing hw h, h_loc_12449, two_mul]), box_bilinear_eq_half_pairing hG] at h₁
    have h₂ := TranscendentalParameter.single_depth_weight_difference_ge w (w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e)) (exists_intermediate_field_with_indep_generators p s) 0 (L.change_box_modulus s)
    have h₃ : dist (0 : M.F) (L.change_box_modulus s) ^ 2 = has_line_deriv_at_pairing L L / 2 := by rw [dist_comm]; exact norm_sq_eq_add_of_orthogonal L s
    rw [h₃, hw.norm_sq_eq_step_sum, hw.con, TranscendentalParameter.estimate_zero, TranscendentalParameter.estimate_zero] at h₂
    rw [show has_line_deriv_at_pairing L L / 2 + has_line_deriv_at_pairing L L / 2 - 2 * (has_line_deriv_at_pairing L L / 2 - 0) = 0 by ring, Real.sqrt_zero] at h₂
    linarith [half_pairing_le_box_bound hw h e]
  refine ⟨hfin, box_norm_sq_eq_half_pairing hw h e, h_loc_12449, hcon, le_antisymm ?_ ?_⟩
  · obtain ⟨t, u, het, h_mem_399, htu⟩ := exists_bool_encoding_iff e
    have h₁ := (frame_of_pairwise_ne hw h het.symm htu h_mem_399).dg
    rw [hcon, hcon] at h₁
    linarith
  · obtain ⟨t, het, -⟩ := exists_ne_pair e e
    have h₁ := two_point_depth_weight_le ((exists_intermediate_field_with_indep_generators p).injective.ne het) (L.compatible_pair_of_ne_1 het) hfin
    rw [hcon, hcon] at h₁
    linarith
end

end Ari_102.PrimeLocalAnalysis.weighted_order_bound
