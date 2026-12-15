import P.ExistsGeneratorsAndDerivations_M68673
import P.ProjectionEqOfBracketEqZero_M20339
import P.ValuedMatrixCriterion_M31115
import P.WedgeDerivativePullbackSmul_M37087
import P.PolynomialConditionOfTrace_M61683
import P.BlockMemLieAlgebraIff_M99156
import P.FieldTowerDerivationPropertyOfUniformi_M82302
set_option autoImplicit false

namespace AlgebraicCoordinates.Z
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.Z ArithmeticPolynomials_5 ArithmeticPolynomials_5.C Function Matrix
attribute [local irreducible] exists_ring_maps_with_nilpotent_images
theorem weighted_product_bound {k b c d w m G ω : ℝ} (shifted_commutator_sandwich_eq_zero : 1 ≤ k) (x0 : 0 ≤ b * c) (d1 : 1 ≤ d) (m1 : 1 ≤ m) (wei_121 : 0 ≤ w) (nonzero_separator_spec : 0 ≤ ω) (c1 : 4 * (k * k * (b * c) * d) ≤ m)
    (c2 : m * (w + 1) ≤ G) : b * (c * ((d * (k * (G * ω)) + w * ω) / m + ω)) ≤ G * ω / k := by
  have m0 := one_pos.trans_le m1
  have com_109 := one_pos.trans_le shifted_commutator_sandwich_eq_zero
  have period_function_space : 0 ≤ G := le_trans (by positivity) c2
  have a0 := mul_nonneg com_109.le x0
  have a1 : k * (b * c) ≤ k * (b * c) * (k * d) := le_mul_of_one_le_right a0 (one_le_mul_of_one_le_of_one_le shifted_commutator_sandwich_eq_zero d1)
  have a2 : w + m ≤ G := le_trans (by linarith [le_mul_of_one_le_left wei_121 m1]) c2
  have a3 : k * (b * c) * (d * (k * G) + w + m) ≤ G * m := by
    linarith [mul_le_mul_of_nonneg_right c1 period_function_space, mul_le_mul a1 a2 (add_nonneg wei_121 m0.le) (a0.trans a1), mul_nonneg period_function_space m0.le]
  rw [le_div_iff₀ com_109, div_add' _ _ _ m0.ne', ← mul_div_assoc, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ m0]
  linarith [mul_le_mul_of_nonneg_right a3 nonzero_separator_spec]
theorem iterate_three_apply (f : ℕ → ℕ) (x : ℕ) : f^[3] x = f (f (f x)) := rfl
theorem iterate_four_apply (f : ℕ → ℕ) (x : ℕ) : f^[4] x = f (f (f (f x))) := rfl
theorem matrix_bound_of_compatible_representation [lie_coordinate_transform] (exists_generators_and_derivations : exists_compatible_level_operators) (projection_eq_of_bracket_eq_zero : finite_place_chordal_distance_properties) (cr : CompatibleRealComplexCoordinates) (en : number_field_polynomial_height_condition_6) {M κ δ k G : ℕ} {D : OrthogonalMatrixSplitting M κ δ} (o : D.AffineRelationSystem k G) (homogeneous_relation_matrix : D.InvolutionPreservingRepresentation) (a : W (norm_kronecker_eq_mul k) ≤ G)
    (lo : D.wit_100 1 (k * (G * lie_coordinate_transform.ω))) : ∃ g, g.det ≠ 0 ∧ D.wit_100 g (G * lie_coordinate_transform.ω / k) := by
  obtain ⟨J, blo_104⟩ : ∃ x, x = W^[3 * T 42 k] k := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ x, x = W (W (W (W J))) := ⟨_, rfl⟩
  have a2 : k ≤ J := blo_104 ▸ iterate_le_iterate (Nat.zero_le _) le_rfl
  have a3 : J ≤ u := ((self_le_growth J).trans ((self_le_growth _).trans ((self_le_growth _).trans (self_le_growth _)))).trans_eq hu.symm
  have le_one_sub_inv_mul := self_le_growth u
  have a0 : u ≤ norm_kronecker_eq_mul k := by
    rw [hu, blo_104]
    exact ((iterate_add_apply W 4 (3 * T 42 k) k).trans (iterate_four_apply W _)).ge.trans (iterate_le_iterate (flat_local_transfer_1 2 42 (Le.add Le.exists_exponential_counting_parameters (Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero le_rfl)))) le_rfl)
  have iterate_two_pow_le_ack := (mem_pow_of_le a0).trans a
  have tez_100 := lie_coordinate_transform.one
  have wei_121 := one_pos.trans_le tez_100
  have mul_106 : 1 ≤ k := by have := o.le; have := D.two; omega
  have shifted_commutator_sandwich_eq_zero : (1 : ℝ) ≤ k := Nat.one_le_cast.2 mul_106
  have dedekind_valuation_condition_1 : (1 : ℝ) ≤ k * (G * lie_coordinate_transform.ω) := one_le_mul_of_one_le_of_one_le shifted_commutator_sandwich_eq_zero (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (by omega)) tez_100)
  obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, ⟨scaled_det_eq_of_mem_span⟩⟩ := exists_generators_and_derivations _ _ _ D _ _ o ((weighted_residue_bound 40 (a2.trans a3)).trans iterate_two_pow_le_ack) _ (fun x => W (W (T 95 x))) dedekind_valuation_condition_1 lo
    (fun _ _ h => mem_pow_of_le (mem_pow_of_le (transform_mono le_rfl h))) fun x => (transform_mono (by omega) le_rfl).trans ((self_le_growth _).trans (self_le_growth _))
  replace deriv_eq_sub_base_value := (deriv_eq_sub_base_value.trans (iterate_le_succ_level (c := 3) mem_pow_of_le (fun x => (mem_pow_of_le (mem_pow_of_le (weighted_residue_bound 95 (le_refl x)))).trans_eq (iterate_three_apply W x).symm) _ _)).trans blo_104.ge
  have evr_100 : W (W (W (T 95 j))) ≤ u := hu ▸ mem_pow_of_le (mem_pow_of_le (mem_pow_of_le (weighted_residue_bound 95 deriv_eq_sub_base_value)))
  have blm_100 := (self_le_growth _).trans (self_le_growth (W (T 95 j)))
  have def_100 := self_le_growth (W (W (T 95 j)))
  have par_102 : T 50 j ≤ T 95 j := transform_mono (by omega) le_rfl
  have auxiliary_height_bound := le_iterate 40 k
  have polynomial_matrix_data_1 := le_iterate 50 j
  have ideal_polynomial_data : 65536 ≤ T 95 j := contains_special_linear_growth _ _
  obtain ⟨exists_integral_regular_representation⟩ := projection_eq_of_bracket_eq_zero _ _ _ D _ _ o _ j _ _ _ auxiliary_height_bound derivation_coordinate_eq_sum par_102 le_rfl (by omega) dedekind_valuation_condition_1 lo scaled_det_eq_of_mem_span
  have c1 : 4 * (k * k * (T 40 (T 50 j) * T 20 (T 50 j)) * T 7 (T 40 k)) ≤ T 95 j := flat_local_transfer_1 4 91 (Le.mul Le.exists_exponential_counting_parameters
    ((((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 91 (auxiliary_height_bound.trans derivation_coordinate_eq_sum))).mul (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 91 (auxiliary_height_bound.trans derivation_coordinate_eq_sum)))).mul ((Le.measure_singleton_eq_zero (iterated_bound_of_le 91 le_rfl)).mul (Le.measure_singleton_eq_zero (iterated_bound_of_le 91 le_rfl)))).mul
      (Le.measure_singleton_eq_zero (transform_mono (by omega) derivation_coordinate_eq_sum))))
  have c2 : T 95 j * (W (W (T 95 j)) + 1) ≤ G :=
    (((flat_local_transfer_1 2 0 ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 blm_100)).mul ((Le.measure_singleton_eq_zero (le_iterate 0 _)).add Le.exists_exponential_counting_parameters)) le_rfl).trans (weighted_residue_bound _ le_rfl)).trans evr_100).trans (le_one_sub_inv_mul.trans iterate_two_pow_le_ack)
  obtain ⟨A, B, Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2, h_loc_9460⟩ := cr _ _ _ D _ _ o _ _ _ _ (by omega) (by omega) ((iterated_bound_of_le 33 (flat_local_transfer_1 2 0 (((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations (x := u) 0)).add
    (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0))).add (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 evr_100))) le_rfl)).trans ((weighted_residue_bound 33 le_rfl).trans iterate_two_pow_le_ack)) (by positivity) exists_integral_regular_representation
  have p : ∀ a x, (1 : ℝ) ≤ (T a x : ℕ) := fun a x => Nat.one_le_cast.2 (le_trans (by norm_num) (contains_special_linear_growth a x))
  replace c1 := (Nat.cast_le (α := ℝ)).2 c1
  replace c2 := (Nat.cast_le (α := ℝ)).2 c2
  push_cast at c1 c2
  obtain ⟨g, g1, g2⟩ := en _ _ _ D _ _ o (T 50 j) _ (by omega) ((le_add_of_nonneg_left (by positivity)).trans
    (le_mul_of_one_le_left (by positivity) (p 20 (T 50 j)))) homogeneous_relation_matrix ⟨A, B, Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2, fun x h => ⟨(h_loc_9460 x h).1, fun a z t =>
      ((h_loc_9460 x h).2 a z t).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl tez_100) (Nat.cast_nonneg _))⟩⟩
  exact ⟨g, g1, fun z hz => (g2 z hz).trans (weighted_product_bound shifted_commutator_sandwich_eq_zero (by positivity) (p _ _) (p _ _) (Nat.cast_nonneg _) wei_121.le c1 c2)⟩
end AlgebraicCoordinates.Z
