module
public import P.CompatiblePlanePresentation_M57647
public import P.WeightedSizeLe_M80595
public import P.LeJumpOfLeIterate_M54223
public import P.UniformBasisBound_M24525
public import P.ExistsCompatibleLocalBasis_M02281

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {G : ℕ → ℕ} {hT : FramePoleHypotheses} {s : WeightedBasisData} {d b : ℕ} {Ω : Type}

section Degrees

variable {R : Type} [CommRing R] (hG : Num_100 G) (hb : s.UniformBasisBound (G^[0] b)) (t : BranchCoordinateData s R)
include hG hb

private theorem branch_polynomial_size_le (c : s.σ.Γ) : (weighted_degree_filtration_3 R).energy_gap_le_perturbed_norm_sq.size (t.exists_local_hypersurface_presentation c) ≤ G^[8] b :=
  (weighted_degree_filtration_3 R).polynomial_size_le_of_family_bound hG (hb.model.genus_expression_le_iterate_add_three hG) fun _ => weighted_size_le _

private theorem size_restrict_to_line_le (η : s.polynomial_family_index_1) : (weighted_degree_filtration_3 R).map_pow_and_aeval_of_map_mul_right.size (t.restrict_to_line η) ≤ G^[1] b :=
  (weighted_size_eq_nat_degree _).trans_le ((t.restrict_to_line_degree η).2.trans (hb.index_degree_mul_lt hG η))

private theorem branch_derivative_pow_size_le (c : s.σ.Γ) :
    (weighted_degree_filtration_3 R).energy_gap_le_perturbed_norm_sq.size (derivative (t.exists_local_hypersurface_presentation c) ^ s.σ.eight_times_genus_sub_one) ≤ G^[13] b :=
  (weighted_degree_filtration_3 R).energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG ((weighted_degree_filtration_3 R).map_pow_and_aeval_of_map_mul_right.derivative_size_le_iterate hG (branch_polynomial_size_le hG hb t c))
    (hG.up (hb.model.genus_expression_le_iterate_add_three hG) (by norm_num))

private theorem auxiliary_bivariate_size_le (η : s.polynomial_family_index_1) : (weighted_degree_filtration_3 R).energy_gap_le_perturbed_norm_sq.size (t.auxiliary_bivariate_family η) ≤ G^[13] b := by
  rcases η with c | v
  · exact branch_derivative_pow_size_le hG hb t c
  · have hc : (weighted_degree_filtration_3 R).map_pow_and_aeval_of_map_mul_right.size (t.one_or_variable_of_coordinate (.inr v)) ≤ G^[3] b :=
      (weighted_degree_filtration_3 R).map_pow_and_aeval_of_map_mul_right.mat_101 hG ((weighted_degree_filtration_3 R).size_const_le_iterate hG (weighted_size_le _))
        ((weighted_degree_filtration_3 R).map_pow_and_aeval_of_map_mul_right.functional_sub_le_of_replacement hG (size_restrict_to_line_le hG hb t _) ((weighted_degree_filtration_3 R).size_const_le_iterate hG (weighted_size_le _)))
    have wed_100 : (weighted_degree_filtration_3 R).map_pow_and_aeval_of_map_mul_right.size (polynomial_of_indexed_coefficients t.tangent_minor_cross_identity v) ≤ G^[5] b :=
      (weighted_degree_filtration_3 R).size_indexed_polynomial_le hG (hG.card_fin_le_iterate hb.branch.values) (fun _ => weighted_size_le _) v
    exact hG.up ((weighted_degree_filtration_3 R).map_pow_and_aeval_of_map_mul_right.size_const_le_iterate hG ((weighted_degree_filtration_3 R).integral_structure_iteration_bound hG wed_100 (hG.up hc (by norm_num))))
      (by norm_num)

end Degrees

namespace WeightedTranslationFamily

private theorem branch_polynomial_specialization (hG : Num_100 G) (hb : s.UniformBasisBound b) (V : WeightedTranslationFamily s d Ω)
    (t : BranchCoordinateData s V.dedekind_fiber) (hco_100 : ∀ c o, (t.exists_local_hypersurface_presentation c).map (mapRingHom (V.value_1 o)) = (V.C o).G c)
    (hπ : ∀ o, (PolynomialDegreeParameters.finite_family_polynomial t.branch).map (V.value_1 o) = (V.C o).π)
    (h_loc_19016 : PolynomialDegreeParameters.PolynomialIdentityWitness t.branch t.core) (η : s.polynomial_family_index_1) :
    ∃ (U : V.dedekind_fiber[X][Y]) (D : V.dedekind_fiber[X]), (∀ o, D.map (V.value_1 o) ≠ 0) ∧ t.exists_local_hypersurface_presentation (s.standard_chart η) ∣
      U * (derivative (t.exists_local_hypersurface_presentation (s.standard_chart η)) ^ s.σ.eight_times_genus_sub_one * Polynomial.C (derivative (t.restrict_to_line η))) -
        Polynomial.C (D.comp (t.one_or_variable_of_coordinate η)) ∧
      (weighted_degree_filtration_3 _).energy_gap_le_perturbed_norm_sq.size U ≤ (jump_1 G)^[64] b ∧ D.natDegree ≤ (jump_1 G)^[64] b := by
  have hH : Num_100 (jump_1 G) := hG.prime_power_window_iterate_jump_1 1
  have analytic_polynomial_condition_of_special_linear : s.UniformBasisBound ((jump_1 G)^[0] b) := hb
  have hρ : t.exists_nonneg_error_bound η * t.polynomial_index_coefficient η = 1 := by
    rcases η with c | v
    · simp [BranchCoordinateData.exists_nonneg_error_bound, BranchCoordinateData.polynomial_index_coefficient]
    · exact h_loc_19016.inverse _ _ v.2.1.symm
  have hn : 0 < s.σ.eight_times_genus_sub_one := lt_of_lt_of_le (by norm_num) s.σ.eight_le_genus_bound
  have eva_108 : ∀ o, aevalAeval ((V.C o).x_coord (s.standard_chart η)) ((V.C o).affine_y (s.standard_chart η))
      ((derivative (t.exists_local_hypersurface_presentation (s.standard_chart η)) ^ s.σ.eight_times_genus_sub_one * Polynomial.C (derivative (t.restrict_to_line η))).map
        (mapRingHom (V.value_1 o))) ≠ 0 := fun o => by
    have hP := ((V.C o).smooth_coordinates_of_affine_open (s.standard_chart η)).local_factor_congruence.2.1
    rw [Polynomial.map_mul, Polynomial.map_pow, ← derivative_map, hco_100, map_mul, map_pow, Polynomial.map_C,
      aevalAeval_C]
    refine mul_ne_zero (pow_ne_zero _ hP) ?_
    rcases η with c | v
    · simp [BranchCoordinateData.restrict_to_line]
    · have h_loc_4102 : (t.restrict_to_line (.inr v)).map (V.value_1 o) = (V.C o).π := hπ o
      rw [coe_mapRingHom, ← derivative_map, h_loc_4102]
      intro h0
      have hd : ((V.C o).π).natDegree = s.β.d := le_antisymm (V.C o).monic.2
        (le_natDegree_of_ne_zero (by rw [(V.C o).monic.1]; exact one_ne_zero))
      have hD : derivative (V.C o).π = 0 :=
        transcendental_iff.1 ((V.C o).transcendental_x_coord s.σ.subfield_degree_condition_holds_1) _ h0
      have := derivative_eq_zero.1 hD
      have := s.β.d_pos
      omega
  have hE : (weighted_degree_filtration_3 _).energy_gap_le_perturbed_norm_sq.size
      (derivative (t.exists_local_hypersurface_presentation (s.standard_chart η)) ^ s.σ.eight_times_genus_sub_one * Polynomial.C (derivative (t.restrict_to_line η))) ≤ (jump_1 G)^[14] b :=
    (weighted_degree_filtration_3 _).energy_gap_le_perturbed_norm_sq.mat_101 hH (branch_derivative_pow_size_le hH analytic_polynomial_condition_of_special_linear t _)
      (hH.up ((weighted_degree_filtration_3 _).map_pow_and_aeval_of_map_mul_right.size_const_le_iterate hH ((weighted_degree_filtration_3 _).derivative_size_le_iterate hH (size_restrict_to_line_le hH analytic_polynomial_condition_of_special_linear t η)))
        (by norm_num))
  obtain ⟨U, D, hU, h_exists_127, hdvd, hD⟩ := (weighted_degree_filtration_3 _).compatible_plane_presentation hH (c := t.exists_balanced_affine_rescaling η) hn (s.polynomial_index_degree_pos η)
    (t.local_presentation_degree _) (t.restrict_to_line_degree η) hρ (hH.up (analytic_polynomial_condition_of_special_linear.model.genus_expression_le_iterate_add_three hH) (by norm_num))
    (hH.up (analytic_polynomial_condition_of_special_linear.index_degree_mul_lt hH η) (by norm_num)) (hH.up (branch_polynomial_size_le hH analytic_polynomial_condition_of_special_linear t _) (by norm_num)) hE
    (hH.up (size_restrict_to_line_le hH analytic_polynomial_condition_of_special_linear t η) (by norm_num)) (weighted_size_le _) (weighted_size_le _) (weighted_size_le _)
  exact ⟨U, D, fun o => hD _ _ (V.value_1 o) _ _ (by rw [hco_100]; exact ((V.C o).smooth_coordinates_of_affine_open _).coordinate_data_of_field_condition) (eva_108 o), hdvd,
    hU, (weighted_size_eq_nat_degree D).symm.trans_le h_exists_127⟩

end WeightedTranslationFamily

theorem LocalHeightFamily.exists_branch_coordinate_data_1 (hG : Num_100 G) (hs : s.SeparatedBasisData) (hb : s.UniformBasisBound b)
    (V : LocalHeightFamily hT s d Ω) {U size_le_2 q computable_inv : V.dedekind_fiber} (hU : U * size_le_2 = 1) (hq : q * computable_inv = 1) :
    ∃ t : BranchCoordinateData s V.dedekind_fiber, t.U = U ∧ t.size_le_2 = size_le_2 ∧ t.q = q ∧ t.computable_inv = computable_inv ∧
      (∀ o, (V.C o).GaloisRestrictionWitness (V.f o) (t.map_abelian_variety_points (V.value_1 o))) ∧
      ∀ o, (t.map_abelian_variety_points (V.value_1 o)).UniformBasisBound (weighted_degree_filtration_3 _) (jump_1^[2] G b) := by
  classical
  have hH : Num_100 (jump_1 G) := hG.prime_power_window_iterate_jump_1 1
  have analytic_polynomial_condition_of_special_linear : s.UniformBasisBound ((jump_1 G)^[0] b) := hb
  obtain ⟨x, y, AffineLieMorphism, w, W, h_loc_9143, h_loc_1534, h_finite_79, hco_100, hπ, com_102, hw0, h_le_6269, h_cont_42, h_loc_22740⟩ := V.exists_local_height_coordinates hs
  let t₀ : BranchCoordinateData s V.dedekind_fiber := ⟨x, y, AffineLieMorphism, U, size_le_2, q, computable_inv, 0, 0, 0, 0⟩
  choose Uc D hD hUc h_arg_13201 hDs using WeightedTranslationFamily.branch_polynomial_specialization hG hb V.toWeightedTranslationFamily t₀ hco_100 hπ h_loc_1534
  choose l hl hln using fun η => compatible_sections_subring.exists_bounded_section_polynomial (D η) (hD η)
  have key : ∀ η, t₀.exists_local_hypersurface_presentation (s.standard_chart η) ∣
      (Polynomial.C (Polynomial.C (t₀.exists_nonneg_error_bound η)) * t₀.auxiliary_bivariate_family η * Uc η) *
        (derivative (t₀.exists_local_hypersurface_presentation (s.standard_chart η)) ^ s.σ.eight_times_genus_sub_one * Polynomial.C (derivative (t₀.restrict_to_line η))) -
      Polynomial.C (Polynomial.C (t₀.exists_nonneg_error_bound η)) * t₀.auxiliary_bivariate_family η * Polynomial.C ((D η).comp (t₀.one_or_variable_of_coordinate η)) := fun η => by
    have := (hUc η).mul_left (Polynomial.C (Polynomial.C (t₀.exists_nonneg_error_bound η)) * t₀.auxiliary_bivariate_family η)
    convert this using 1
    ring
  let t : BranchCoordinateData s V.dedekind_fiber := ⟨x, y, AffineLieMorphism, U, size_le_2, q, computable_inv,
    fun η => Polynomial.C (Polynomial.C (t₀.exists_nonneg_error_bound η)) * t₀.auxiliary_bivariate_family η * Uc η, D, l, fun η => (D η).natDegree⟩
  have h_loc_16015 : t.IsNormalizedClassScaling := ⟨h_loc_9143, h_loc_1534, h_finite_79, hU, hq, hl, key⟩
  have h_loc_11972 : ∀ η, (weighted_degree_filtration_3 V.dedekind_fiber).energy_gap_le_perturbed_norm_sq.size (t.polynomial_list_entry η) ≤ (jump_1 G)^[66] b := fun η =>
    (weighted_degree_filtration_3 _).energy_gap_le_perturbed_norm_sq.mat_101 hH
      ((weighted_degree_filtration_3 _).energy_gap_le_perturbed_norm_sq.mat_101 hH ((weighted_degree_filtration_3 _).map_pow_and_aeval_of_map_mul_right.size_const_le_iterate hH ((weighted_degree_filtration_3 _).size_const_le_iterate hH (weighted_size_le _)))
        (hH.up (auxiliary_bivariate_size_le hH analytic_polynomial_condition_of_special_linear t₀ η) (by norm_num)))
      (hH.up (h_arg_13201 η) (by norm_num))
  have hj : ∀ {n : ℕ}, n ≤ (jump_1 G)^[66] b → n ≤ jump_1^[2] G b := fun h => hG.le_jump_succ_of_le_iterate (k := 1) (by norm_num) h
  have h_le_2821 : ∀ η, (D η).natDegree ≤ (jump_1 G)^[66] b := fun η => hH.up (hDs η) (by norm_num)
  refine ⟨t, rfl, rfl, rfl, rfl, fun o => ⟨h_loc_16015.map (V.value_1 o), fun c => ?_, ?_, ?_, fun c i => ?_,
    ⟨w o, hw0 o, fun c c' j => ?_⟩⟩, fun o => ⟨fun _ => weighted_size_le _, fun _ => weighted_size_le _,
      fun _ _ _ => weighted_size_le _, weighted_size_le _, weighted_size_le _, weighted_size_le _, weighted_size_le _,
      fun η => hj ((bivariate_size_map_le (weighted_degree_filtration_3 V.dedekind_fiber) _ _).trans (h_loc_11972 η)),
      fun η => hj ((polynomial_size_map_le (weighted_degree_filtration_3 V.dedekind_fiber) _ _).trans ((weighted_size_eq_nat_degree _).trans_le (h_le_2821 η))),
      fun η => hj ((polynomial_size_map_le (weighted_degree_filtration_3 V.dedekind_fiber) _ _).trans
        ((weighted_size_eq_nat_degree _).trans_le ((hln η).trans (h_le_2821 η)))),
      fun η => hj (h_le_2821 η)⟩⟩
  · exact (BranchCoordinateData.hypersurface_presentation_map _ _ c).trans (hco_100 c o)
  · exact (PolynomialDegreeParameters.finite_family_polynomial_map _ _).trans (hπ o)
  · exact funext fun i => com_102 o i
  · have h := h_loc_22740 o c (s.basis i) fun ⟨l, hl⟩ => hs.ne l i hl
    rw [s.weight_basis, h_le_6269] at h
    rw [BranchCoordinateData.auxiliary_transform_map]
    exact h
  · have h := h_loc_22740 o c (s.σ.s c' j) fun ⟨l, hl⟩ => hs.scaled_box_comparison.ne c' j l hl
    rw [s.σ.weight_eq_four, h_cont_42] at h
    rw [BranchCoordinateData.auxiliary_transform_map]
    exact h

end w_arith.scalar_extension_condition_1
