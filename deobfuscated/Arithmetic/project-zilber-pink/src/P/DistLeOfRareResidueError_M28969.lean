import P.IntegerMatrixCertificateSpec_M43568
set_option autoImplicit false

noncomputable section
namespace finite_scale_index.R
open Matrix finite_scale_index.L
open SiegelGeometry (real_matrix_of_int DifferentialHeightData)
open scoped Kronecker
variable {n : ℕ} {L : IntegralLieBracket n} {y z : complex_coordinate_condition n ℝ}

theorem dist_le_of_rare_residue_error (pow_100 : SiegelGeometry.valuation_reduction_principle) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (mul_vec_eq_zero_of_det_ne_zero : SiegelGeometry.TypeARootRelations) (det_102 : SiegelGeometry.obs_100) (operator_relations_of_anticommutation : galois_level_intertwining_congruence) : valuation_reduction_principle := fun D => by
  obtain ⟨c, hc, H⟩ := invariant_subspace_isometry pow_100 exists_square_decomposition_of_quartic D.n
  choose P χ w using fun y : D.X => H _ (local_approximation_bound.matrix_pos_def_of_mem y.2)
  have : Nonempty D.X := ⟨⟨_, mem_connectedComponentIn D.mem⟩⟩
  let β := fun y => (P y)⁻¹.1 * pair_indexed_matrix D.L ℤ * ((P y).1 ⊗ₖ (P y).1)
  have hm : ∀ a b, β a = β b → SurjectiveParabolicLieEndomorphism D.L (P a * (P b)⁻¹).1 := fun a b e => map_lie_automorphism_iff.2 (by
    have := congrArg (fun X => (P a).1 * X * ((P b)⁻¹.1 ⊗ₖ (P b)⁻¹.1)) e
    simp only [β, Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, one_kronecker_one, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Units.val_mul] using this.symm)
  have h1 := fun y => map_ad_intertwining (hm (Function.invFun β (β y)) y (Function.invFun_eq ⟨y, rfl⟩))
  choose Y z map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le using fun y => operator_relations_of_anticommutation _ _ _ D.mem _ ((h1 y).homogeneous_system_of_integral_extension (lift_mul_inv_and_inv_mul _).1 D.mem)
  have four_tuple_coordinates := fun y => (unit_equation_ratio_height_le y).symm ▸ exp_ad_mem (Y y) (mem_connectedComponentIn (map_zeta_ratio_inv_action y))
  let f := fun y => (β y, z y, (P y).1.map (Int.cast : ℤ → ZMod 3))
  have fin : (Set.range f).Finite := ((finite_transformed_bracket_matrices mul_vec_eq_zero_of_det_ne_zero det_102 D hc).prod ((eventually_polynomial_condition D.mem).prod Set.finite_univ)).subset
    (Set.range_subset_iff.2 fun y => ⟨⟨_, _, ⟨y.2, _, w y⟩, rfl⟩, ⟨map_zeta_ratio_inv_action y, determinant_product_equations_of_fintype y⟩, trivial⟩)
  refine ⟨c, (fin.image fun t => P (Function.invFun f t)).toFinset, hc, fun y hy => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x = Function.invFun f (f ⟨y, hy⟩) := ⟨_, rfl⟩
  obtain ⟨e1, e2, spe_100⟩ : β x = β ⟨y, hy⟩ ∧ z x = z ⟨y, hy⟩ ∧ _ := by
    simpa only [f, Prod.mk.injEq] using (hx ▸ Function.invFun_eq ⟨_, rfl⟩ : f x = f ⟨y, hy⟩)
  have a := hm _ _ e1
  have i := (lift_mul_inv_and_inv_mul (R := ℝ) (P x * (P ⟨y, hy⟩)⁻¹)).1
  have m : exists_congruent_lift_of_small_coordinates ℝ (P x * (P ⟨y, hy⟩)⁻¹) *ᵥ D.y₀ ∈ D.X := by
    have := mul_vec_mem_substitution_relations (h1 x) (lift_mul_inv_and_inv_mul _).1 D.mem (four_tuple_coordinates x) (e2 ▸ four_tuple_coordinates ⟨y, hy⟩)
    rwa [mulVec_mulVec, real_matrix_of_int, ← lift_mul_eq_lift_add, e1, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this
  have weighted_projectors_mul_inverse : real_matrix_condition D.L D.y₀ (P x * (P ⟨y, hy⟩)⁻¹) := ⟨a, Set.Subset.antisymm
    (Set.image_subset_iff.2 fun _ h => mul_vec_mem_of_preserves_relations (map_ad_intertwining a) i D.mem m h) fun v h =>
      ⟨_, mul_vec_mem_substitution_relations (map_ad_intertwining a) i D.mem m h, by rw [arithmeticAction_1, mulVec_mulVec, i, one_mulVec]⟩⟩
  refine ⟨_, Subgroup.subset_closure ⟨weighted_projectors_mul_inverse, fun p q => ?_⟩, P x, (Set.Finite.mem_toFinset _).2 ⟨_, ⟨_, rfl⟩, congrArg P hx.symm⟩,
    local_approximation_bound.aeval_mem_valuation_subring_2 weighted_projectors_mul_inverse hy, χ ⟨y, hy⟩, ?_⟩
  · rw [Units.val_mul, ← (P ⟨y, hy⟩).mul_inv, ← sub_mul, mul_apply]
    exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 (congrFun (congrFun spe_100 p) k).symm) _
  · have e : exists_congruent_lift_of_small_coordinates ℝ (P x) = exists_congruent_lift_of_small_coordinates ℝ (P x * (P ⟨y, hy⟩)⁻¹) * exists_congruent_lift_of_small_coordinates ℝ (P ⟨y, hy⟩) := by rw [← lift_mul_eq_lift_add, inv_mul_cancel_right]
    have k := (map_ad_intertwining a).scaled_mul_mem_filtration i
    have t := (map_ad_intertwining a).affine_map_intertwines (y := y) i
    convert w ⟨y, hy⟩ using 1
    change (exists_congruent_lift_of_small_coordinates ℝ (P x))ᵀ * -(scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L (real_matrix_of_int _ *ᵥ y)) * exists_congruent_lift_of_small_coordinates ℝ (P x) = (exists_congruent_lift_of_small_coordinates ℝ _)ᵀ * -(scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L y) * exists_congruent_lift_of_small_coordinates ℝ _
    rw [t, e]
    nth_rewrite 2 [← k]
    simp only [transpose_mul, mul_neg, neg_mul, mul_assoc, real_matrix_of_int]
    rw [← mul_assoc (exists_congruent_lift_of_small_coordinates ℝ _⁻¹), (lift_mul_inv_and_inv_mul _).2, one_mul]

end finite_scale_index.R
