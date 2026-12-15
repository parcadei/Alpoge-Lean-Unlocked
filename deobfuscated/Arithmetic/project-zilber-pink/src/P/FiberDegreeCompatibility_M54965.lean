module

public import P.ExistsFiniteFiberOffExceptionalSet_M06106
public import P.LintegralLeOfExceptionalSet_M86121

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.weighted_order_bound
open MetricCone Had_100 weighted_atlas_transform EquivariantVectorCovectorFamily
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {X G L P R T T' W : EquivariantVectorCovectorFamily a} {η : scalar_extension_condition_1 p M}

structure FiberDegreeCompatibility (L G : EquivariantVectorCovectorFamily a) (η : scalar_extension_condition_1 p M) : Prop where
  fin : η.transcendental_parameter_condition
  norm_sq_eq_step_sum : isi_100 η ^ 2 = has_line_deriv_at_pairing G G / 2
  fib : ∀ s, η.exi_113 (exists_intermediate_field_with_indep_generators p s) = G.change_box_modulus s
  deg : ∀ Z, theta_transformation_law Z L → finrank_adjoin_le_card_of_galois_labels Z η = (p - 1) * has_line_deriv_at_pairing L G / 2 - (p + 1) * compatible_submonoid Z L G

theorem SharpPairingEstimates.fiber_degree_of_sharp_pairing (h : SharpPairingEstimates L G η) : FiberDegreeCompatibility L G η :=
  ⟨h.fin, h.norm_sq_eq_step_sum, h.exi_113, fun _ int_109 => h.map_ne_zero_and_degree_eq int_109⟩

theorem FiberDegreeCompatibility.smul (h : FiberDegreeCompatibility L G η) (t : ℝ≥0) : FiberDegreeCompatibility L (t • G) (t • η) where
  fin := h.fin.smul t
  norm_sq_eq_step_sum := by rw [gauss_valuation_smul, pairing_smul_smul, mul_pow, h.norm_sq_eq_step_sum]; ring
  fib s := by rw [TranscendentalParameter.polynomial_criterion_smul, h.fib, change_box_modulus_smul_weight]
  deg Z int_109 := by
    rw [show weighted_order_bound.finrank_adjoin_le_card_of_galois_labels Z (t • η) = t * weighted_order_bound.finrank_adjoin_le_card_of_galois_labels Z η from TranscendentalParameter.polynomial_growth_smul _ _ _ _, h.deg Z int_109,
      line_deriv_pairing_smul_right, compatibility_smul_right]
    ring

theorem exists_extension_of_box_condition (hL : L.equivariant_pair_condition) {c : ℝ≥0} (hG : Le G (c • L)) :
    ∃ η : scalar_extension_condition_1 p M, FiberDegreeCompatibility L G η := by
  obtain ⟨w, hw, -⟩ := exists_nonzero_algebraic_specialization hL
  have hc : c + 1 ≠ 0 := by positivity
  obtain ⟨B, hB⟩ : Le ((c + 1)⁻¹ • G) L := by
    have := theta_transformation_smul (theta_law_of_le_smul hG) (c + 1)
    simpa only [EquivariantVectorCovectorFamily.smul_smul_1, inv_mul_cancel₀ hc, EquivariantVectorCovectorFamily.one_smul_family] using
      (hG.trans (le_smul L (by simp : c ≤ c + 1)) this).smul (c + 1)⁻¹
  have := ((sharp_of_translation hw hB OnePoint.infty).fiber_degree_of_sharp_pairing).smul (c + 1)
  exact ⟨_, by rwa [smul_inv_smul_family hc] at this⟩

variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1)
include hM

theorem pairing_half_le_compatibility (hR : R.equivariant_pair_condition) (hP : P.equivariant_pair_condition) (hPR : theta_transformation_law P R) {c : ℝ≥0}
    (hG : Le G (c • R)) :
    (p - 1) * has_line_deriv_at_pairing R G / 2 ≤ compatible_submonoid ((2 : ℝ≥0) • P) (((p : ℝ≥0) + 1) • R) G := by
  obtain ⟨η, hη⟩ := exists_extension_of_box_condition hR hG
  set Q := (2 / ((p : ℝ≥0) + 1)) • P
  have hip := (abs_le.mp (abs_bilinear_form_le_1 η (has_100 Q))).2
  rw [real_place_factor_sq, hP.scaled_equivariant_component_eq_zero hM, mul_zero] at hip
  have hQ : (2 : ℝ≥0) • P = ((p : ℝ≥0) + 1) • Q := by
    rw [EquivariantVectorCovectorFamily.smul_smul_1, mul_div_cancel₀ _ (by positivity)]
  rw [hQ, cone_quantity_smul]
  push_cast
  linarith [hη.deg Q (theta_transformation_smul_left hPR _), finite_conjugates_of_integral_tuple Q hη.fin]

omit [IsAlgClosed K] hM in
theorem infinity_distance_square_bound (hR : R.equivariant_pair_condition) (h : theta_transformation_law X R) :
    X.S ^ 2 ≤ R.S ^ 2 - 2 * (p + 1) * (p - 1) * compatible_submonoid X R R +
      2 * ((p + 1) * dist (X.change_box_modulus OnePoint.infty) (R.change_box_modulus OnePoint.infty)) ^ 2 := by
  obtain ⟨w, hw, h_loc_11649⟩ := exists_nonzero_algebraic_specialization hR
  have hd : ∀ Z : EquivariantVectorCovectorFamily a, weighted_order_bound.finrank_adjoin_le_card_of_galois_labels Z (has_100 R) = ((p : ℝ) - 1) * weighted_order_bound.finrank_adjoin_le_card_of_galois_labels Z w := fun Z => by
    rw [← h_loc_11649, show weighted_order_bound.finrank_adjoin_le_card_of_galois_labels Z (((p : ℝ≥0) - 1) • w) = _ from TranscendentalParameter.polynomial_growth_smul _ _ _ _]
    simp [NNReal.coe_sub (Nat.one_le_cast.2 (Fact.out : p.Prime).pos), weighted_order_bound.finrank_adjoin_le_card_of_galois_labels]
  have h0 : compatible_submonoid R R R = 0 := by simpa [EquivariantVectorCovectorFamily.one_smul_family] using compatible_distance_smul R.theta_transformation_refl 1 1
  have he := quadratic_growth_remainder_bounds h
  rw [hd, hd, hw.map_ne_zero_and_degree_eq h, hw.map_ne_zero_and_degree_eq R.theta_transformation_refl, h0] at he
  linear_combination he

section ParameterFamilyControl
variable (hc : theta_transformation_law T T') (hW : ScalarRetractionFamily (((p : ℝ≥0) + 1) • G) T' W)
  (hW' : ScalarRetractionFamily ((2 : ℝ≥0) • L) T W)
include hc hW hW'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM

theorem theta_laws_of_common_pair : theta_transformation_law G T ∧ theta_transformation_law G T' := by
  have hp : ((p : ℝ≥0) + 1) ≠ 0 := by positivity
  exact ⟨theta_transformation_of_smul hp (hW.symm.theta_law_of_scalar_retraction_1 hc.symm (theta_transformation_of_scalar_retraction hW')),
    theta_transformation_of_smul hp hW.1⟩

omit hc in
theorem pairing_double_add {Z : EquivariantVectorCovectorFamily a} (hG : theta_transformation_law G Z) (hL : theta_transformation_law L Z) (hT : theta_transformation_law T Z)
    (hT' : theta_transformation_law T' Z) :
    (p + 1) * has_line_deriv_at_pairing G Z + has_line_deriv_at_pairing T' Z = 2 * has_line_deriv_at_pairing L Z + has_line_deriv_at_pairing T Z := by
  have h₁ := hW.has_line_deriv_at_pairing (theta_transformation_smul_left hG _) hT'
  have h₂ := hW'.has_line_deriv_at_pairing (theta_transformation_smul_left hL _) hT
  rw [line_deriv_pairing_smul_left] at h₁ h₂
  push_cast at h₁ h₂
  linarith

end ParameterFamilyControl

theorem scalar_retraction_comparison (hL : L.equivariant_pair_condition) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {c : ℝ≥0}
    (hT : Le T (c • L)) (hT' : Le T' (c • L)) (hc : theta_transformation_law T T') (h0 : has_line_deriv_at_pairing T T' = 0)
    (hW : ScalarRetractionFamily (((p : ℝ≥0) + 1) • G) T' W) (hW' : ScalarRetractionFamily ((2 : ℝ≥0) • L) T W) (s) :
    G.star 1 (exists_intermediate_field_with_indep_generators p s) = T.change_box_modulus s ⊞₂ T'.change_box_modulus s := by
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨h_loc_5913, h_arg_4367⟩ := theta_laws_of_common_pair hc hW hW'
  obtain ⟨h_loc_23519, h_mem_1944, h_arg_3735⟩ :=
    And.intro h₁.local_sections_of_radial_contraction (And.intro (theta_law_of_le_smul hT) (theta_law_of_le_smul hT'))
  have h_loc_16674 := pairing_double_add hW hW' G.theta_transformation_refl h_loc_23519.symm h_loc_5913.symm h_arg_4367.symm
  have eL := pairing_double_add hW hW' h_loc_23519 L.theta_transformation_refl h_mem_1944 h_arg_3735
  have eT := pairing_double_add hW hW' h_loc_5913 h_mem_1944.symm T.theta_transformation_refl hc.symm
  have h_loc_24143 := pairing_double_add hW hW' h_arg_4367 h_arg_3735.symm hc T'.theta_transformation_refl
  rw [pairing_comm_1 T' G, pairing_comm_1 L G, pairing_comm_1 T G] at h_loc_16674
  rw [pairing_comm_1 T' L, pairing_comm_1 T L] at eL
  rw [pairing_comm_1 T' T, h0] at eT
  rw [h0] at h_loc_24143
  obtain ⟨ξ, hξ⟩ := exists_extension_of_box_condition hL hT
  have h_loc_4391 : weighted_order_bound.finrank_adjoin_le_card_of_galois_labels G ξ = has_line_deriv_at_pairing T T / 2 := by
    rw [hξ.deg G h_loc_23519, compatible_submonoid_comm, compatible_value_eq_half_sub h₁ h_loc_5913 h_mem_1944.symm]
    linear_combination eT / 2
  have hL' : Le ((p : ℝ≥0)⁻¹ • L) G := by
    simpa only [EquivariantVectorCovectorFamily.smul_smul_1, inv_mul_cancel₀ hp0, EquivariantVectorCovectorFamily.one_smul_family] using h₂.smul (p : ℝ≥0)⁻¹
  obtain ⟨coordinate_values, h_loc_11991⟩ := exists_extension_of_box_condition (L := (p : ℝ≥0)⁻¹ • L)
    (by simpa [zpow_neg_one] using hL.equivariant_pair_smul_zpow hM (-1)) (c := c * p)
    (by rwa [EquivariantVectorCovectorFamily.smul_smul_1, mul_assoc, mul_inv_cancel₀ hp0, mul_one])
  have iL : has_line_deriv_at_pairing L T' = p * has_line_deriv_at_pairing ((p : ℝ≥0)⁻¹ • L) T' := by
    rw [line_deriv_pairing_smul_left, ← mul_assoc]; push_cast
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), one_mul]
  have h_loc_1192 : weighted_order_bound.finrank_adjoin_le_card_of_galois_labels G coordinate_values = has_line_deriv_at_pairing T' T' / 2 := by
    rw [h_loc_11991.deg G hL'.local_sections_of_radial_contraction.symm, compatible_value_eq_half_sub hL' (theta_transformation_smul_left h_arg_3735.symm _) h_arg_4367]
    linear_combination -h_loc_24143 / 2 - iL
  have hf : matrix_family_bilinear_form (ξ.exi_113 (exists_intermediate_field_with_indep_generators p s)) (coordinate_values.exi_113 (exists_intermediate_field_with_indep_generators p s)) = 0 := by
    rw [hξ.fib, h_loc_11991.fib, box_bilinear_eq_half_pairing hc, h0, zero_div]
  have hS : isi_100 (has_100 G) ^ 2 ≤ field_tower_derivation_property_of_uniformity G L ^ 2 := by
    rw [real_place_factor_sq]; exact pow_le_pow_left₀ (matrix_norm_nonneg _) (torsion_subspace_bound hM G hL) 2
  have hg := pairing_quadratic_formula h_loc_23519
  rw [← tendsto_self_pairing, ← tendsto_self_pairing] at hg
  have hg' : field_tower_derivation_property_of_uniformity G L ^ 2 = has_line_deriv_at_pairing T T / 2 + has_line_deriv_at_pairing T' T' / 2 := by
    linear_combination hg + ((p + 1) * h_loc_16674 - 2 * eL + eT - h_loc_24143) / 2
  have hn := norm_add_sq_1 ξ coordinate_values
  rw [hξ.norm_sq_eq_step_sum, h_loc_11991.norm_sq_eq_step_sum] at hn
  have hD : weighted_order_bound.finrank_adjoin_le_card_of_galois_labels G ξ + weighted_order_bound.finrank_adjoin_le_card_of_galois_labels G coordinate_values ≤ weighted_order_bound.finrank_adjoin_le_card_of_galois_labels G (ξ ⊞₂ coordinate_values) :=
    TranscendentalParameter.growth_superadditive_of_sum _ _ hξ.fin h_loc_11991.fin
  have hi := TranscendentalParameter.bilinear_form_le_specialization ξ coordinate_values (exists_intermediate_field_with_indep_generators p s)
  have heq : ξ ⊞₂ coordinate_values = has_100 G := (equivariant_pair_extremality G).eq_of_le_of_coatom (hξ.fin.box h_loc_11991.fin) (by
    change isi_100 (has_100 G) ^ 2 ≤ 2 * weighted_order_bound.finrank_adjoin_le_card_of_galois_labels G (ξ ⊞₂ coordinate_values) - isi_100 (ξ ⊞₂ coordinate_values) ^ 2
    linarith)
  have hd := affine_line_pairing_eq_square G
  rw [← real_place_factor_sq, ← heq] at hd
  rw [← affine_line_eq_zero_one, ← heq, TranscendentalParameter.fiber_add ξ coordinate_values (exists_intermediate_field_with_indep_generators p s) (by linarith), hξ.fib, h_loc_11991.fib]

end Ari_102.PrimeLocalAnalysis.weighted_order_bound
