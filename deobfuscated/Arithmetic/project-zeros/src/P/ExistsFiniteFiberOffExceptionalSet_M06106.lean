module

public import P.FinrankAdjoinLeCardOfGaloisLabels_M36819

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.weighted_order_bound
open MetricCone Had_100 weighted_atlas_transform EquivariantVectorCovectorFamily
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {G B L Z : EquivariantVectorCovectorFamily a} {w η : scalar_extension_condition_1 p M}
structure SharpPairingEstimates (L G : EquivariantVectorCovectorFamily a) (η : scalar_extension_condition_1 p M) : Prop where
  fin : η.transcendental_parameter_condition
  norm_sq_eq_step_sum : isi_100 η ^ 2 = has_line_deriv_at_pairing G G / 2
  full : ∀ s, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators p s) (G.change_box_modulus s) η = has_line_deriv_at_pairing G G / 2
  con : ∀ s, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators p s) (L.change_box_modulus s) η = has_line_deriv_at_pairing L G / 2
  dg : η.coefficient_bound_of_algebraic_independence = has_line_deriv_at_pairing L G
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem distinct_point_representatives {s t : OnePoint (ZMod p)} (h : s ≠ t) : exists_intermediate_field_with_indep_generators (K := K) p s ≠ exists_intermediate_field_with_indep_generators p t :=
  (exists_intermediate_field_with_indep_generators p).injective.ne h
namespace SharpPairingEstimates
theorem valuation_comparison_of_linear_forms (h : SharpPairingEstimates L G η) {s t u} (hst : s ≠ t) (finite_family_of_valuation_bound : s ≠ u) (htu : t ≠ u) :
    Frame η (exists_intermediate_field_with_indep_generators p s) (exists_intermediate_field_with_indep_generators p t) (exists_intermediate_field_with_indep_generators p u) (L.change_box_modulus s) (L.change_box_modulus t) (G.change_box_modulus u) :=
  ⟨distinct_point_representatives hst, distinct_point_representatives finite_family_of_valuation_bound, distinct_point_representatives htu, L.compatible_pair_of_ne_1 hst, h.fin, by linarith [h.con s, h.con t, h.dg],
    by linarith [norm_sq_eq_add_of_orthogonal G u, h.norm_sq_eq_step_sum, h.full u]⟩
theorem exi_113 (h : SharpPairingEstimates L G η) (s) : η.exi_113 (exists_intermediate_field_with_indep_generators p s) = G.change_box_modulus s :=
  recover_scaled_coordinate (by linarith [norm_sq_eq_add_of_orthogonal G s, h.norm_sq_eq_step_sum, h.full s])
theorem local_weight_eq_mul_of_rank_eq (h : SharpPairingEstimates L G η) (int_109 : theta_transformation_law Z L) (s) :
    TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators p s) (Z.change_box_modulus s) η = has_line_deriv_at_pairing L G / 2 - compatible_submonoid Z L G := by
  obtain ⟨t, u, hst, finite_family_of_valuation_bound, htu⟩ := exists_bool_encoding_iff s
  rw [(h.valuation_comparison_of_linear_forms hst finite_family_of_valuation_bound htu).local_weight_eq_mul_of_rank_eq (elimination_of_distinct_parameters int_109 hst), h.con, compatible_pair_eq_neg_bilinear_form Z L G hst finite_family_of_valuation_bound htu]
  ring
theorem map_ne_zero_and_degree_eq (h : SharpPairingEstimates L G η) (int_109 : theta_transformation_law Z L) :
    finrank_adjoin_le_card_of_galois_labels Z η = (p - 1) * has_line_deriv_at_pairing L G / 2 - (p + 1) * compatible_submonoid Z L G := by
  rw [weighted_order_bound.map_ne_zero_and_degree_eq, Finset.sum_congr rfl fun s _ => h.local_weight_eq_mul_of_rank_eq int_109 s, interpolation_sum_eq_coeff, h.dg]
  ring
end SharpPairingEstimates
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem eq_const_of_sum_bound {x : OnePoint (ZMod p) → ℝ} {n D : ℝ} (hx : ∀ s, x s ≤ n)
    (hD : ∀ s t, s ≠ t → x s + x t ≤ D)
    (h : (p - 1) * n ≤ ∑ s, x s - D) : (∀ s, x s = n) ∧ D = 2 * n := by
  classical
  have szp_100 : ∀ r, x r = n := fun r => by
    obtain ⟨s, t, hrs, exists_log_height_bound_of_monic, hst⟩ := exists_bool_encoding_iff r
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {r, s, t})
      fun v _ _ => sub_nonneg.2 (hx v)
    rw [Finset.sum_insert (by simp [hrs, exists_log_height_bound_of_monic]), Finset.sum_pair hst, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, card_one_point_triple, nsmul_eq_mul] at this
    push_cast at this
    linarith [hD s t hst, hx r]
  obtain ⟨s, t, -, -, hst⟩ := exists_bool_encoding_iff (OnePoint.infty : OnePoint (ZMod p))
  rw [Finset.sum_congr rfl fun s _ => szp_100 s, interpolation_sum_eq_coeff] at h
  exact ⟨szp_100, by linarith [hD s t hst, szp_100 s, szp_100 t]⟩
theorem exists_nonzero_algebraic_specialization (hL : L.equivariant_pair_condition) :
    ∃ w : scalar_extension_condition_1 p M, SharpPairingEstimates L L w ∧ ((p : ℝ≥0) - 1) • w = has_100 L := by
  have hc : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by
    rw [NNReal.coe_sub (by exact_mod_cast (Fact.out : p.Prime).one_le), NNReal.coe_natCast,
      NNReal.coe_one]
  have hc0 : (p : ℝ≥0) - 1 ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hc]
    exact ne_of_gt (by linarith [two_le_prime_real (p := p)])
  set w := ((p : ℝ≥0) - 1)⁻¹ • has_100 L
  have hU := (local_tests_at_infinity L).1 hL
  have hfin : w.transcendental_parameter_condition := (equivariant_pair_extremality L).fin.smul _
  have h_loc_16518 : isi_100 w ^ 2 = has_line_deriv_at_pairing L L / 2 := by
    rw [gauss_valuation_smul, real_place_factor_sq, hU, ← mul_assoc, NNReal.coe_inv, hc,
      inv_mul_cancel₀ (by linarith [two_le_prime_real (p := p)]), one_mul, norm_sq_eq_add_of_orthogonal]
  have hd : w.coefficient_bound_of_algebraic_independence = (((p : ℝ≥0) - 1)⁻¹ : ℝ≥0) * (has_100 L).coefficient_bound_of_algebraic_independence := by
    simp only [w, TranscendentalParameter.coefficient_bound_of_algebraic_independence, TranscendentalParameter.differential_operator_smul, ENNReal.toReal_mul, ENNReal.coe_toReal]
  have exists_weighted_homogeneous_monic_relation := affine_line_pairing_eq_square L
  rw [map_ne_zero_and_degree_eq, hU, mul_pow, norm_sq_eq_add_of_orthogonal] at exists_weighted_homogeneous_monic_relation
  have hx : ∀ s, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators p s) (L.change_box_modulus s) w ≤ has_line_deriv_at_pairing L L / 2 := fun s => by
    linarith [pairing_le_sum_sq (exists_intermediate_field_with_indep_generators p s) (L.change_box_modulus s) w, norm_sq_eq_add_of_orthogonal L s]
  obtain ⟨szp_100, hD⟩ := eq_const_of_sum_bound hx
    (fun s t hst => two_point_depth_weight_le (distinct_point_representatives hst) (L.compatible_pair_of_ne_1 hst) hfin) (by
    simp only [w, TranscendentalParameter.single_depth_weight_smul, ← Finset.mul_sum, hd, ← mul_sub, exists_weighted_homogeneous_monic_relation, NNReal.coe_inv, hc]
    field_simp
    rfl)
  refine ⟨w, ⟨hfin, h_loc_16518, szp_100, szp_100, by rw [hD]; ring⟩, ?_⟩
  rw [_root_.smul_smul, mul_inv_cancel₀ hc0, _root_.one_smul]
section
variable (hw : SharpPairingEstimates L L w) (h : ScalarRetractionFamily G B L)
include h
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem pairing_decomposition :
    has_line_deriv_at_pairing L G = has_line_deriv_at_pairing G G + has_line_deriv_at_pairing B G ∧ has_line_deriv_at_pairing L B = has_line_deriv_at_pairing B G + has_line_deriv_at_pairing B B ∧ has_line_deriv_at_pairing L L = has_line_deriv_at_pairing L G + has_line_deriv_at_pairing L B := by
  have h_loc_23519 : theta_transformation_law G L := Le.local_sections_of_radial_contraction ⟨B, h⟩
  have h_loc_12207 : theta_transformation_law B L := Le.local_sections_of_radial_contraction ⟨G, h.symm⟩
  refine ⟨h.has_line_deriv_at_pairing G.theta_transformation_refl h.1.symm, ?_, ?_⟩
  · rw [h.has_line_deriv_at_pairing h.1 B.theta_transformation_refl, pairing_comm_1 G B]
  · rw [h.has_line_deriv_at_pairing h_loc_23519 h_loc_12207, pairing_comm_1 G L, pairing_comm_1 B L]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem change_eq_sum_of_ne {c e} (hce : c ≠ e) : G.change_box_modulus c = L.change_box_modulus c ⊞₂ B.change_box_modulus e := by
  obtain ⟨h₁, h₂, h₃⟩ := pairing_decomposition h
  have hsq : isi_100 (L.change_box_modulus c ⊞₂ B.change_box_modulus e) ^ 2 = has_line_deriv_at_pairing G G / 2 := by
    rw [norm_add_sq_1, norm_sq_eq_add_of_orthogonal, norm_sq_eq_add_of_orthogonal, pairing_change_box_modulus (Le.local_sections_of_radial_contraction ⟨G, h.symm⟩).symm hce]
    linarith
  refine add_of_eventual_residue_model (le_of_eq ((sq_eq_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1
    (by rw [hsq, norm_sq_eq_add_of_orthogonal]))) ?_
  rw [hsq, box_bilinear_eq_half_pairing (Le.local_sections_of_radial_contraction ⟨B, h⟩), pairing_change_box_modulus h.1 hce, pairing_comm_1 G L, pairing_comm_1 G B]
  linarith
include hw
theorem pairing_eq_neg_half_line_derivative (e) : matrix_family_bilinear_form w (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e)) = -has_line_deriv_at_pairing L B / 2 := by
  obtain ⟨t, u, het, h_mem_399, htu⟩ := exists_bool_encoding_iff e
  rw [(hw.valuation_comparison_of_linear_forms het h_mem_399 htu).bilinear_form_eq_of_frame (elimination_of_distinct_parameters (Le.local_sections_of_radial_contraction ⟨G, h.symm⟩) het),
    pairing_change_box_modulus (Le.local_sections_of_radial_contraction ⟨G, h.symm⟩).symm h_mem_399.symm]
theorem box_norm_sq_eq_half_pairing (e) : isi_100 (w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e)) ^ 2 = has_line_deriv_at_pairing G G / 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := pairing_decomposition h
  rw [norm_add_sq_1, ← pairing_self_eq_norm_sq (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ _), TranscendentalParameter.bilinear_form_eq_of_frame, pairing_self_eq_norm_sq, pairing_eq_neg_half_line_derivative hw h, hw.norm_sq_eq_step_sum,
    norm_sq_eq_add_of_orthogonal]
  linarith
theorem frame_of_pairwise_ne {s e c} (lie_weight_generator : s ≠ e) (aev_102 : s ≠ c) (normalized_weight_parameter_eq : e ≠ c) :
    Frame (w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e)) (exists_intermediate_field_with_indep_generators p s) (exists_intermediate_field_with_indep_generators p e) (exists_intermediate_field_with_indep_generators p c) (L.change_box_modulus s) (L.change_box_modulus e)
      (G.change_box_modulus c) := by
  obtain ⟨h₁, h₂, h₃⟩ := pairing_decomposition h
  have h_loc_12512 := (Le.local_sections_of_radial_contraction ⟨G, h.symm⟩).symm
  have h_le_2615 := pairing_comm_1 G B
  have hfin := hw.fin.box (frobenius_transcendence_condition (B.change_box_modulus e))
  have key := triple_estimate_identity (distinct_point_representatives lie_weight_generator) (distinct_point_representatives aev_102) (distinct_point_representatives normalized_weight_parameter_eq) (L.change_box_modulus s) (L.change_box_modulus e) (G.change_box_modulus c)
    (B.change_box_modulus e) hw.fin
  have hc := TranscendentalParameter.estimate_add_limit_le_translate w (exists_intermediate_field_with_indep_generators p c) (L.change_box_modulus c) (B.change_box_modulus e)
  rw [← change_eq_sum_of_ne h normalized_weight_parameter_eq.symm, hw.con, matrix_family_pairing_comm, pairing_eq_neg_half_line_derivative hw h] at hc
  rw [hw.con, hw.con, hw.dg, pairing_change_box_modulus h_loc_12512 lie_weight_generator, box_bilinear_eq_half_pairing h_loc_12512, pairing_change_box_modulus h.1 normalized_weight_parameter_eq.symm] at key
  have two := two_point_depth_weight_le (distinct_point_representatives lie_weight_generator) (L.compatible_pair_of_ne_1 lie_weight_generator) hfin
  have up := pairing_le_sum_sq (exists_intermediate_field_with_indep_generators p c) (G.change_box_modulus c) (w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e))
  rw [norm_sq_eq_add_of_orthogonal, box_norm_sq_eq_half_pairing hw h] at up
  refine ⟨distinct_point_representatives lie_weight_generator, distinct_point_representatives aev_102, distinct_point_representatives normalized_weight_parameter_eq, L.compatible_pair_of_ne_1 lie_weight_generator, hfin, by linarith, ?_⟩
  rw [norm_sq_eq_add_of_orthogonal, box_norm_sq_eq_half_pairing hw h]
  linarith
theorem half_pairing_le_box_bound (e) : has_line_deriv_at_pairing L G / 2 ≤ matrix_family_bilinear_form w (w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e)) := by
  obtain ⟨h₁, h₂, h₃⟩ := pairing_decomposition h
  linarith [pairing_box_add_of_opposite w w (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e)), pairing_self_eq_norm_sq w, hw.norm_sq_eq_step_sum, pairing_eq_neg_half_line_derivative hw h e]
theorem translated_weight_independent (s e) : w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus s) = w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e) := by
  rcases eq_or_ne s e with rfl | lie_weight_generator
  · rfl
  obtain ⟨c, aev_102, normalized_weight_parameter_eq⟩ := exists_ne_pair s e
  have hcst := (frame_of_pairwise_ne hw h lie_weight_generator aev_102 normalized_weight_parameter_eq).bilinear_form_eq_of_frame (elimination_of_distinct_parameters (Le.local_sections_of_radial_contraction ⟨G, h.symm⟩) lie_weight_generator)
  rw [pairing_change_box_modulus h.1 aev_102.symm] at hcst
  have := pairing_box_add_of_opposite (w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e)) w (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus s))
  refine eq_of_sq_le_of_pairing_le ?_
  rw [box_norm_sq_eq_half_pairing hw h, box_norm_sq_eq_half_pairing hw h, matrix_family_pairing_comm]
  linarith [half_pairing_le_box_bound hw h e, matrix_family_pairing_comm w (w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e)), (pairing_decomposition h).1,
    pairing_comm_1 G B]
theorem sharp_of_translation (e) : SharpPairingEstimates L G (w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e)) := by
  set ξ := w ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.change_box_modulus e)
  have fr : ∀ {s t u}, s ≠ t → s ≠ u → t ≠ u →
      Frame ξ (exists_intermediate_field_with_indep_generators p s) (exists_intermediate_field_with_indep_generators p t) (exists_intermediate_field_with_indep_generators p u) (L.change_box_modulus s) (L.change_box_modulus t) (G.change_box_modulus u) :=
    fun hst finite_family_of_valuation_bound htu => by have := frame_of_pairwise_ne hw h hst finite_family_of_valuation_bound htu; rwa [translated_weight_independent hw h _ e] at this
  have full : ∀ s, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators p s) (G.change_box_modulus s) ξ = has_line_deriv_at_pairing G G / 2 := fun s => by
    obtain ⟨t, u, hst, finite_family_of_valuation_bound, htu⟩ := exists_bool_encoding_iff s
    have := (fr htu hst.symm finite_family_of_valuation_bound.symm).full
    have up := pairing_le_sum_sq (exists_intermediate_field_with_indep_generators p s) (G.change_box_modulus s) ξ
    rw [norm_sq_eq_add_of_orthogonal, box_norm_sq_eq_half_pairing hw h] at this up
    linarith
  have con : ∀ s, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators p s) (L.change_box_modulus s) ξ = has_line_deriv_at_pairing L G / 2 := fun s => by
    obtain ⟨t, u, hst, finite_family_of_valuation_bound, htu⟩ := exists_bool_encoding_iff s
    have := (fr hst finite_family_of_valuation_bound htu).local_weight_eq_mul_of_rank_eq (elimination_of_distinct_parameters (Le.local_sections_of_radial_contraction ⟨B, h⟩) hst)
    rw [full, ← neg_neg (matrix_family_bilinear_form _ _), ← compatible_pair_eq_neg_bilinear_form G L G hst finite_family_of_valuation_bound htu, compatible_submonoid_comm, compatible_submonoid_eq_half_pairing h h.1.symm] at this
    linarith [(pairing_decomposition h).1]
  obtain ⟨t, u, hst, finite_family_of_valuation_bound, htu⟩ := exists_bool_encoding_iff (OnePoint.infty : OnePoint (ZMod p))
  have := (fr hst finite_family_of_valuation_bound htu).dg
  have two := two_point_depth_weight_le (distinct_point_representatives hst) (L.compatible_pair_of_ne_1 hst) (fr hst finite_family_of_valuation_bound htu).fin
  exact ⟨(fr hst finite_family_of_valuation_bound htu).fin, box_norm_sq_eq_half_pairing hw h e, full, con, by linarith [con OnePoint.infty, con t]⟩
end
end Ari_102.PrimeLocalAnalysis.weighted_order_bound
