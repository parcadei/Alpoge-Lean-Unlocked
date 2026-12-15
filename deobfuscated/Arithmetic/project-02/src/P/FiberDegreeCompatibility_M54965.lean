module

public import P.ExistsFiniteFiberOffExceptionalSet_M06106
public import P.LintegralLeOfExceptionalSet_M86121

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.weighted_order_bound
open MetricCone Had_100 weighted_atlas_transform EquivariantVectorCovectorFamily
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {X G L P R T T' W : EquivariantVectorCovectorFamily a} {η : scalar_extension_condition_1 p M}

structure FiberDegreeCompatibility (L G : EquivariantVectorCovectorFamily a) (η : scalar_extension_condition_1 p M) : Prop where
  fin : η.transcendental_parameter_condition
  norm_sq_eq_step_sum : isi_100 η ^ 2 = has_line_deriv_at_pairing G G / 2
  fib : ∀ s, η.exi_113 (exists_intermediate_field_with_indep_generators p s) = G.change_box_modulus s
  deg : ∀ Z, theta_transformation_law Z L → finrank_adjoin_le_card_of_galois_labels Z η = (p - 1) * has_line_deriv_at_pairing L G / 2 - (p + 1) * compatible_submonoid Z L G

theorem SharpPairingEstimates.fiber_degree_of_sharp_pairing (h : SharpPairingEstimates L G η) : FiberDegreeCompatibility L G η := ⟨h.fin, h.norm_sq_eq_step_sum, h.exi_113, fun _ => h.map_ne_zero_and_degree_eq⟩

theorem FiberDegreeCompatibility.smul (h : FiberDegreeCompatibility L G η) (t : ℝ≥0) : FiberDegreeCompatibility L (t • G) (t • η) where
  fin := h.fin.smul t
  norm_sq_eq_step_sum := by rw [gauss_valuation_smul, mul_pow, h.norm_sq_eq_step_sum, pairing_smul_smul]; ring
  fib s := by rw [TranscendentalParameter.polynomial_criterion_smul, h.fib, change_box_modulus_smul_weight]
  deg Z int_109 := by
    have h₁ : weighted_order_bound.finrank_adjoin_le_card_of_galois_labels Z (t • η) = t * weighted_order_bound.finrank_adjoin_le_card_of_galois_labels Z η := TranscendentalParameter.polynomial_growth_smul _ _ _ _
    rw [h₁, h.deg Z int_109, line_deriv_pairing_smul_right, compatibility_smul_right]
    ring

theorem exists_extension_of_box_condition (hL : L.equivariant_pair_condition) {c : ℝ≥0} (hG : Le G (c • L)) : ∃ η : scalar_extension_condition_1 p M, FiberDegreeCompatibility L G η := by
  have hc : c + 1 ≠ 0 := by positivity
  have h₁ : Le G ((c + 1) • L) :=
    hG.trans (le_smul L le_self_add) (theta_transformation_smul (theta_law_of_le_smul hG) _)
  have h₂ := h₁.smul (c + 1)⁻¹
  rw [inv_smul_smul_family hc] at h₂
  obtain ⟨B, hB⟩ := h₂
  obtain ⟨w, hw, -⟩ := exists_nonzero_algebraic_specialization hL
  exact ⟨_, by simpa only [smul_inv_smul_family hc] using (sharp_of_translation hw hB OnePoint.infty).fiber_degree_of_sharp_pairing.smul (c + 1)⟩

variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1)
include hM

theorem pairing_half_le_compatibility (hR : R.equivariant_pair_condition) (hP : P.equivariant_pair_condition) (hPR : theta_transformation_law P R) {c : ℝ≥0} (hG : Le G (c • R)) :
    (p - 1) * has_line_deriv_at_pairing R G / 2 ≤ compatible_submonoid ((2 : ℝ≥0) • P) (((p : ℝ≥0) + 1) • R) G := by
  obtain ⟨η, hη⟩ := exists_extension_of_box_condition hR hG
  have hk : (p : ℝ≥0) + 1 ≠ 0 := by positivity
  have h₁ := finite_conjugates_of_integral_tuple ((2 / ((p : ℝ≥0) + 1)) • P) hη.fin
  rw [gauge_eq_zero_iff.1 ((real_place_factor_sq _).trans (hP.scaled_equivariant_component_eq_zero hM)), bilinear_form_zero_right, hη.deg _ (theta_transformation_smul_left hPR _)] at h₁
  have h₂ := cone_quantity_smul ((p : ℝ≥0) + 1) ((2 / ((p : ℝ≥0) + 1)) • P) R G
  rw [EquivariantVectorCovectorFamily.smul_smul_1, mul_div_cancel₀ _ hk] at h₂
  rw [h₂]
  push_cast
  linarith

omit [IsAlgClosed K] hM in
theorem infinity_distance_square_bound (hR : R.equivariant_pair_condition) (h : theta_transformation_law X R) : X.S ^ 2 ≤ R.S ^ 2 - 2 * (p + 1) * (p - 1) * compatible_submonoid X R R +
    2 * ((p + 1) * dist (X.change_box_modulus OnePoint.infty) (R.change_box_modulus OnePoint.infty)) ^ 2 := by
  obtain ⟨w, hw, hw'⟩ := exists_nonzero_algebraic_specialization hR
  have hp : (1 : ℝ≥0) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have exists_weighted_homogeneous_monic_relation : ∀ Z : EquivariantVectorCovectorFamily a, finrank_adjoin_le_card_of_galois_labels Z (has_100 R) = (p - 1) * finrank_adjoin_le_card_of_galois_labels Z w := fun Z => by
    have h₁ : finrank_adjoin_le_card_of_galois_labels Z (((p : ℝ≥0) - 1) • w) = ((p : ℝ≥0) - 1 : ℝ≥0) * finrank_adjoin_le_card_of_galois_labels Z w := TranscendentalParameter.polynomial_growth_smul _ _ _ _
    rw [← hw', h₁, NNReal.coe_sub hp]
    simp
  have h₁ := quadratic_growth_remainder_bounds h
  rw [exists_weighted_homogeneous_monic_relation, exists_weighted_homogeneous_monic_relation, hw.map_ne_zero_and_degree_eq h, hw.map_ne_zero_and_degree_eq R.theta_transformation_refl, compatible_value_eq_half_sub (Le.exists_root_reflection_matrix R) R.theta_transformation_refl R.theta_transformation_refl] at h₁
  linarith

section ParameterFamilyControl
variable (hc : theta_transformation_law T T') (hW : ScalarRetractionFamily (((p : ℝ≥0) + 1) • G) T' W) (hW' : ScalarRetractionFamily ((2 : ℝ≥0) • L) T W)
include hc hW hW'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM

theorem theta_laws_of_common_pair : theta_transformation_law G T ∧ theta_transformation_law G T' := by
  have hk : (p : ℝ≥0) + 1 ≠ 0 := by positivity
  exact ⟨theta_transformation_of_smul hk (hW.symm.theta_law_of_scalar_retraction_1 hc.symm (theta_transformation_of_scalar_retraction hW')), theta_transformation_of_smul hk hW.1⟩

omit hc in
theorem pairing_double_add {Z : EquivariantVectorCovectorFamily a} (hG : theta_transformation_law G Z) (hL : theta_transformation_law L Z) (hT : theta_transformation_law T Z) (hT' : theta_transformation_law T' Z) :
    (p + 1) * has_line_deriv_at_pairing G Z + has_line_deriv_at_pairing T' Z = 2 * has_line_deriv_at_pairing L Z + has_line_deriv_at_pairing T Z := by
  have h₁ := hW.has_line_deriv_at_pairing (theta_transformation_smul_left hG _) hT'
  have h₂ := hW'.has_line_deriv_at_pairing (theta_transformation_smul_left hL _) hT
  rw [line_deriv_pairing_smul_left] at h₁ h₂
  push_cast at h₁ h₂
  linarith
end ParameterFamilyControl

theorem scalar_retraction_comparison (hL : L.equivariant_pair_condition) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {c : ℝ≥0} (hT : Le T (c • L))
    (hT' : Le T' (c • L)) (hc : theta_transformation_law T T') (h0 : has_line_deriv_at_pairing T T' = 0) (hW : ScalarRetractionFamily (((p : ℝ≥0) + 1) • G) T' W)
    (hW' : ScalarRetractionFamily ((2 : ℝ≥0) • L) T W) (s) : G.star 1 (exists_intermediate_field_with_indep_generators p s) = T.change_box_modulus s ⊞₂ T'.change_box_modulus s := by
  have hp : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  obtain ⟨h_loc_5913, h_arg_4367⟩ := theta_laws_of_common_pair hc hW hW'
  have h_loc_23519 := h₁.local_sections_of_radial_contraction
  have h_ne_zero_522 := (theta_law_of_le_smul hT).symm
  have h_loc_8847 := (theta_law_of_le_smul hT').symm
  have h_loc_16674 := pairing_double_add hW hW' G.theta_transformation_refl h_loc_23519.symm h_loc_5913.symm h_arg_4367.symm
  have eL := pairing_double_add hW hW' h_loc_23519 L.theta_transformation_refl h_ne_zero_522.symm h_loc_8847.symm
  have eT := pairing_double_add hW hW' h_loc_5913 h_ne_zero_522 T.theta_transformation_refl hc.symm
  have h_loc_24143 := pairing_double_add hW hW' h_arg_4367 h_loc_8847 hc T'.theta_transformation_refl
  rw [pairing_comm_1 T' T, h0] at eT
  rw [h0] at h_loc_24143
  obtain ⟨ξ, hξ⟩ := exists_extension_of_box_condition hL hT
  have h_loc_4391 : finrank_adjoin_le_card_of_galois_labels G ξ = has_line_deriv_at_pairing T T / 2 := by
    rw [hξ.deg G h_loc_23519, compatible_submonoid_comm, compatible_value_eq_half_sub h₁ h_loc_5913 h_ne_zero_522]
    linarith
  have hL' : ((p : ℝ≥0)⁻¹ • L).equivariant_pair_condition := by simpa only [zpow_neg_one] using hL.equivariant_pair_smul_zpow hM (-1)
  have h₂' : Le ((p : ℝ≥0)⁻¹ • L) G := by simpa only [inv_smul_smul_family hp] using h₂.smul (p : ℝ≥0)⁻¹
  obtain ⟨coordinate_values, h_loc_11991⟩ := exists_extension_of_box_condition (G := T') (c := c * p) hL' (by rwa [← EquivariantVectorCovectorFamily.smul_smul_1, smul_inv_smul_family hp])
  have h_loc_1192 : finrank_adjoin_le_card_of_galois_labels G coordinate_values = has_line_deriv_at_pairing T' T' / 2 := by
    rw [h_loc_11991.deg G h₂'.local_sections_of_radial_contraction.symm, compatible_value_eq_half_sub h₂' (theta_transformation_smul_left h_loc_8847 _) h_arg_4367, line_deriv_pairing_smul_left]
    have : has_line_deriv_at_pairing T' T' = 2 * has_line_deriv_at_pairing L T' - (p + 1) * has_line_deriv_at_pairing G T' := by linarith
    rw [this]
    push_cast
    field_simp
    ring
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels G ξ + finrank_adjoin_le_card_of_galois_labels G coordinate_values ≤ finrank_adjoin_le_card_of_galois_labels G (ξ ⊞₂ coordinate_values) := TranscendentalParameter.growth_superadditive_of_sum _ _ hξ.fin h_loc_11991.fin
  have hip : matrix_family_bilinear_form ξ coordinate_values ≤ 0 := by
    simpa only [hξ.fib, h_loc_11991.fib, box_bilinear_eq_half_pairing hc, h0, zero_div] using TranscendentalParameter.bilinear_form_le_specialization ξ coordinate_values (exists_intermediate_field_with_indep_generators p s)
  have h_loc_6445 := norm_add_sq_1 ξ coordinate_values
  rw [hξ.norm_sq_eq_step_sum, h_loc_11991.norm_sq_eq_step_sum] at h_loc_6445
  have hS : G.S ^ 2 ≤ has_line_deriv_at_pairing T T / 2 + has_line_deriv_at_pairing T' T' / 2 := by
    have h₃ : G.S ^ 2 ≤ field_tower_derivation_property_of_uniformity G L ^ 2 := pow_le_pow_left₀ (matrix_norm_nonneg _) (torsion_subspace_bound hM G hL) 2
    rw [pairing_quadratic_formula h_loc_23519, ← tendsto_self_pairing, ← tendsto_self_pairing] at h₃
    rw [pairing_comm_1 T' G, pairing_comm_1 L G, pairing_comm_1 T G] at h_loc_16674
    rw [pairing_comm_1 T' L, pairing_comm_1 T L] at eL
    nlinarith
  have hh : ξ ⊞₂ coordinate_values = has_100 G := (equivariant_pair_extremality G).eq_of_le_of_coatom (hξ.fin.box h_loc_11991.fin) (by
    change _ ≤ 2 * finrank_adjoin_le_card_of_galois_labels G (ξ ⊞₂ coordinate_values) - _
    rw [real_place_factor_sq]
    linarith)
  have h_le_7797 : 0 ≤ matrix_family_bilinear_form ξ coordinate_values := by
    rw [hh, affine_line_pairing_eq_square] at exists_weighted_homogeneous_monic_relation
    rw [hh, real_place_factor_sq] at h_loc_6445
    linarith
  rw [← affine_line_eq_zero_one, ← hh, TranscendentalParameter.fiber_add, hξ.fib, h_loc_11991.fib]
  rwa [hξ.fib, h_loc_11991.fib, box_bilinear_eq_half_pairing hc, h0, zero_div]

end Ari_102.PrimeLocalAnalysis.weighted_order_bound
