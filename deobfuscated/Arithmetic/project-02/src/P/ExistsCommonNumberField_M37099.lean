module
public import P.ValuationAevalMapLeOne_M90593
public import P.Value_M01369
public import P.WeightedPhaseMem_M37002
public import P.MonicRelationFromPointwiseBounds_M06574

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {s : WeightedBasisData} {d : ℕ} {Ω : Type}

namespace WeightedTranslationFamily

variable (V : WeightedTranslationFamily s d Ω)

private theorem eight_times_genus_sub_one_pos : 0 < s.σ.eight_times_genus_sub_one := by
  have := s.σ.two_le
  unfold ValuativeRankOneBounds.eight_times_genus_sub_one
  omega

private theorem exists_bivariate_model_with_specializations (c : s.σ.Γ) :
    ∃ G : V.dedekind_fiber[X][Y], coeff_eq_one_and_nat_degree_le s.σ.eight_times_genus_sub_one G ∧ ∀ o, G.map (mapRingHom (V.value_1 o)) = (V.C o).G c := by
  obtain ⟨G, -, -, hG⟩ := exists_labelled_polynomial_1 (la := V.eq_zero_of_grid_vanishing c) s.σ.two_le
    (fun o => (V.admissible o).toBoundedSectionGenerators) (fun o => ⟨_, (V.C o).smooth_coordinates_of_affine_open c⟩)
  have is_unit_of_matrix_base_change : ∀ o, G.map (mapRingHom (V.value_1 o)) = (V.C o).G c := fun o =>
    (hG o).coordinate_data_of_field_condition.plane_interpolation_bound ((V.C o).smooth_coordinates_of_affine_open c).coordinate_data_of_field_condition
  refine ⟨G, compatible_sections_subring.section_evaluation_family.polynomial.projective_coordinate_polynomial_bound fun o => ?_, is_unit_of_matrix_base_change⟩
  rw [is_unit_of_matrix_base_change]
  exact degree_condition_of_monic ((V.C o).smooth_coordinates_of_affine_open c).coordinate_data_of_field_condition.monic
    (((V.C o).smooth_coordinates_of_affine_open c).nat_degree_eq s.σ.two_le)

private theorem exists_common_number_field (A : s.σ.Γ) {w : ∀ o, (V.X o).K}
    (hw : w ∈ pair_generated_subring (fun o => (V.X o).F) V.J (fun o => (V.C o).x_coord A) fun o => (V.C o).affine_y A)
    {N : ∀ o, (V.X o).F[X][Y]} (hN : ∀ o, (V.C o).BoundedBivariateRepresentative A (N o) (w o)) :
    ∃ q : V.dedekind_fiber[X][Y], ∀ o, q.map (mapRingHom (V.value_1 o)) = N o := by
  obtain ⟨G, h_measurable_43, hG⟩ := exists_bivariate_model_with_specializations V A
  obtain ⟨P, Q, h⟩ := hw
  refine compatible_sections_subring.plane_function_field_specialization (x := fun o => (V.C o).x_coord A)
    (y := fun o => (V.C o).affine_y A) eight_times_genus_sub_one_pos h_measurable_43
    (fun o => by rw [hG]; exact ((V.C o).smooth_coordinates_of_affine_open A).coordinate_data_of_field_condition) Q P (fun o => (h o).1) N
    (fun o => (hN o).degree_lt) fun o => ?_
  have h2 := (h o).2
  rw [eval_section_eq_aeval_aeval, eval_section_eq_aeval_aeval] at h2
  rw [map_sub, map_mul, (hN o).eq, h2, sub_self]

private theorem affine_mem_pair_generated_subring (A B : s.σ.Γ) (j : Fin 3) :
    (fun o => (V.C o).local_pair_coordinate A B j) ∈
      pair_generated_subring (fun o => (V.X o).F) V.J (fun o => (V.C o).x_coord A) fun o => (V.C o).affine_y A := by
  have : (fun o => (V.C o).local_pair_coordinate A B j) =
      ∑ a, ((V.eq_zero_of_grid_vanishing B j a : ℕ) : ∀ o, (V.X o).K) * fun o => V.e o a / monomial_triple (V.e o) (V.eq_zero_of_grid_vanishing A) 0 := by
    funext o
    simp [LocalPolynomialData.local_pair_coordinate, monomial_triple, labelled_family_value, Finset.sum_div, mul_div_assoc]
  rw [this]
  exact sum_mem fun a _ => mul_mem (natCast_mem _ _) (monomial_mem_pair_generated_subring s.σ.two_le
    (fun o => (V.admissible o).toBoundedSectionGenerators) (fun o => ⟨_, (V.C o).smooth_coordinates_of_affine_open A⟩) a)

private theorem chart_mem_pair_generated_subring (A c : s.σ.Γ) :
    (fun o => (V.C o).regular_away_from_pole_criterion c) ∈
      pair_generated_subring (fun o => (V.X o).F) V.J (fun o => (V.C o).x_coord A) fun o => (V.C o).affine_y A := by
  obtain ⟨G, -, hG⟩ := exists_bivariate_model_with_specializations V c
  obtain ⟨hu, wed_100⟩ := monomial_triple_mem_pair_generated_subring s.σ.two_le (fun o => (V.admissible o).toBoundedSectionGenerators)
    (fun o => ⟨_, (V.C o).smooth_coordinates_of_affine_open A⟩) (V.eq_zero_of_grid_vanishing c)
  convert pair_generated_subring.eval_pair_mem_generated_subring hu wed_100 (derivative G) using 1
  funext o
  rw [eval_section_eq_aeval_aeval, ← derivative_map, hG]

private theorem aeval_mem_of_integral_coeffs (A : s.σ.Γ) (p : V.dedekind_fiber[X]) :
    (fun o => aeval ((V.C o).x_coord A) (p.map (V.value_1 o))) ∈
      pair_generated_subring (fun o => (V.X o).F) V.J (fun o => (V.C o).x_coord A) fun o => (V.C o).affine_y A := by
  convert pair_generated_subring.eval_mem_of_sup_inf_closed (F := fun o => (V.X o).F) (H := V.J) (x := fun o => (V.C o).x_coord A)
    (y := fun o => (V.C o).affine_y A) (Polynomial.C p) using 1
  funext o
  simp [eval_section_eq_aeval_aeval]

private theorem exists_bounded_bivariate_representative_1 (A : s.σ.Γ) (o : Ω) :
    ∃ N, (V.C o).BoundedBivariateRepresentative A N
      (aeval ((V.C o).x_coord A) ((V.C o).scaled_ball_mean_le_integral A ^ s.weighted_basis_size) / (V.C o).regular_away_from_pole_criterion A ^ s.σ.eight_times_genus_sub_one) := by
  have hpd : 0 < s.σ.eight_times_genus_sub_one := eight_times_genus_sub_one_pos
  have hle : s.σ.eight_times_genus_sub_one ≤ s.weighted_basis_size := by
    unfold WeightedBasisData.weighted_basis_size
    nlinarith
  have hP := ((V.C o).smooth_coordinates_of_affine_open A).coordinate_data_of_field_condition
  have exists_weighted_homogeneous_monic_relation : ((V.C o).G A).natDegree = s.σ.eight_times_genus_sub_one := ((V.C o).smooth_coordinates_of_affine_open A).nat_degree_eq s.σ.two_le
  obtain ⟨U, W, hUW⟩ := exists_bezout_outer_coeff (n := s.σ.eight_times_genus_sub_one) (G := (V.C o).G A) hpd exists_weighted_homogeneous_monic_relation.le
  have hY : (V.C o).regular_away_from_pole_criterion A ≠ 0 := ((V.C o).smooth_coordinates_of_affine_open A).local_factor_congruence.2.1
  have wed_100 := congrArg (aevalAeval ((V.C o).x_coord A) ((V.C o).affine_y A)) hUW
  rw [map_add, map_mul, map_mul, hP.aeval_eq_zero, zero_mul, zero_add, aevalAeval_C] at wed_100
  refine ⟨(derivative ((V.C o).G A) ^ (s.weighted_basis_size - s.σ.eight_times_genus_sub_one) * W ^ s.weighted_basis_size) %ₘ (V.C o).G A, ?_⟩
  convert (V.C o).bounded_representative_mod_monic A
    (derivative ((V.C o).G A) ^ (s.weighted_basis_size - s.σ.eight_times_genus_sub_one) * W ^ s.weighted_basis_size) using 1
  have ten_101 : (V.C o).regular_away_from_pole_criterion A ^ s.weighted_basis_size =
      (V.C o).regular_away_from_pole_criterion A ^ (s.weighted_basis_size - s.σ.eight_times_genus_sub_one) * (V.C o).regular_away_from_pole_criterion A ^ s.σ.eight_times_genus_sub_one := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [LocalPolynomialData.scaled_ball_mean_le_integral, map_pow, ← wed_100, div_eq_iff (pow_ne_zero _ hY), map_mul, map_pow, map_pow, mul_pow, ten_101]
  ring

private theorem exists_uniform_characteristic_polynomial (A B : s.σ.Γ) :
    ∃ χ : V.dedekind_fiber[X][Y], ∀ o, χ.map (mapRingHom (V.value_1 o)) = (V.C o).base_binary_polynomial A B := by
  obtain ⟨G, h_measurable_43, hG⟩ := exists_bivariate_model_with_specializations V A
  let L : FiberLineRelation Empty V.dedekind_fiber :=
    { G := G, π := Polynomial.X, b := 0, ρ := 1, element_1 := 1, D := 1, num := fun e => e.elim,
      wt := fun e => e.elim }
  have hL : L.PolynomialUnitConditions s.σ.eight_times_genus_sub_one 1 := ⟨h_measurable_43, ⟨coeff_X_one, natDegree_X_le⟩, mul_one 1⟩
  have hpr : (fun o => (V.C o).dedekind_field_element A B) ∈
      pair_generated_subring (fun o => (V.X o).F) V.J (fun o => (V.C o).x_coord A) fun o => (V.C o).affine_y A :=
    mul_mem (pow_mem (affine_mem_pair_generated_subring V A B 0) _) (chart_mem_pair_generated_subring V A B)
  exact bounded_pair_subring_representation (η := fun o => (V.C o).valuation_comparison_of_linear_forms (.inl A)) eight_times_genus_sub_one_pos one_pos hL
    (fun o => by
      show PlaneFunctionFieldPresentation _ _ (G.map _)
      rw [hG]
      exact ((V.C o).smooth_coordinates_of_affine_open A).coordinate_data_of_field_condition)
    (fun o => by
      show (V.C o).x_coord A = aeval _ (Polynomial.C (V.value_1 o 1) *
        (Polynomial.X.map (V.value_1 o) - Polynomial.C (V.value_1 o 0)))
      simp)
    hpr (fun o => (V.C o).local_value_transformed_coordinate A B)

private theorem exists_resultant_bezout_coeffs {M : ℕ} (hM : M ≠ 0) (m n : V.dedekind_fiber[X]) (hm : ∀ o, coeff_eq_one_and_nat_degree_le M (m.map (V.value_1 o)))
    (hc : ∀ o, IsCoprime (m.map (V.value_1 o)) (n.map (V.value_1 o))) :
    ∃ a : V.dedekind_fiber[X], ∀ o, (a.map (V.value_1 o)).degree < (m.map (V.value_1 o)).degree ∧
      m.map (V.value_1 o) ∣ 1 - a.map (V.value_1 o) * n.map (V.value_1 o) := by
  have h_le_2241 : m.natDegree ≤ M := compatible_sections_subring.section_evaluation_family.minpoly_nat_degree_le_of_size fun o => (hm o).2
  obtain ⟨p, q, -, hq, hpq⟩ := exists_mul_add_mul_eq_C_resultant m n h_le_2241 le_rfl (Or.inl hM)
  have hr0 : ∀ o, (resultant m n M n.natDegree).1 o ≠ 0 := fun o => by
    have e1 : (resultant m n M n.natDegree).1 o =
        resultant (m.map (V.value_1 o)) (n.map (V.value_1 o)) M n.natDegree := by
      rw [resultant_map_map]
      rfl
    rw [e1]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := V.value_1 o) (p := n))
    rw [hj, resultant_add_right_deg _ _ _ _ _ le_rfl, (hm o).1, one_pow, one_mul, ← (hm o).nat_degree_eq]
    exact resultant_ne_zero _ _ (hc o)
  let real_imag_entry_realizations : V.dedekind_fiber := ⟨fun o => ((resultant m n M n.natDegree).1 o)⁻¹,
    compatible_sections_subring.inv_mem_of_residue_ne_zero (resultant m n M n.natDegree).2⟩
  refine ⟨Polynomial.C real_imag_entry_realizations * q, fun o => ⟨?_, ?_⟩⟩
  · rw [degree_eq_natDegree (hm o).monic_of_monic_specializations.ne_zero, (hm o).nat_degree_eq,
      Polynomial.map_mul, map_C]
    rw [← smul_eq_C_mul]
    exact (degree_smul_le _ _).trans_lt (degree_map_le.trans_lt hq)
  · have h1 := congrArg (Polynomial.map (V.value_1 o)) hpq
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C] at h1
    have h_loc_5812 : Polynomial.C (V.value_1 o real_imag_entry_realizations) * Polynomial.C (V.value_1 o (resultant m n M n.natDegree)) = 1 := by
      rw [← map_mul]
      simp [real_imag_entry_realizations, hr0 o]
    refine ⟨Polynomial.C (V.value_1 o real_imag_entry_realizations) * p.map (V.value_1 o), ?_⟩
    rw [Polynomial.map_mul, map_C]
    linear_combination (-Polynomial.C (V.value_1 o real_imag_entry_realizations)) * h1 - h_loc_5812

end WeightedTranslationFamily

theorem WeightedTranslationFamily.exists_primitive_fraction_bounds (V : WeightedTranslationFamily s d Ω) (A B : s.σ.Γ)
    (hm : ∀ o, coeff_eq_one_and_nat_degree_le (s.σ.eight_times_genus_sub_one * s.σ.eight_times_genus_sub_one) ((V.C o).frame_polynomial A B))
    (hc : ∀ o, IsCoprime ((V.C o).frame_polynomial A B) ((V.C o).scaled_ball_mean_le_integral A)) :
    ∃ P : PrimitiveElementDerivationData V.dedekind_fiber, ∀ o, (V.C o).PrimitiveFractionBounds A B (P.map_abelian_variety_points (V.value_1 o)) := by
  classical
  obtain ⟨G, h_measurable_43, hG⟩ := exists_bivariate_model_with_specializations V A
  choose bounded_range_condition h_le_7275 h_arg_8990 using fun o => (V.C o).exists_bounded_bivariate_polynomial A B 1
  choose Non_101 h_loc_1758 hlo_126 using fun o => (V.C o).exists_bounded_bivariate_polynomial A B 0
  obtain ⟨num, hnum⟩ := exists_common_number_field V A (mul_mem (affine_mem_pair_generated_subring V A B 1) (chart_mem_pair_generated_subring V A A)) h_le_7275
  obtain ⟨den, hden⟩ := exists_common_number_field V A (mul_mem (affine_mem_pair_generated_subring V A B 0) (chart_mem_pair_generated_subring V A A)) h_loc_1758
  have h_loc_20711 : ∀ o, (V.C o).BoundedBivariateRepresentative A (num.map (mapRingHom (V.value_1 o)))
      ((V.C o).local_pair_coordinate A B 1 * (V.C o).regular_away_from_pole_criterion A) := fun o => by rw [hnum]; exact h_le_7275 o
  have h_loc_2886 : ∀ o, (V.C o).BoundedBivariateRepresentative A (den.map (mapRingHom (V.value_1 o)))
      ((V.C o).local_pair_coordinate A B 0 * (V.C o).regular_away_from_pole_criterion A) := fun o => by rw [hden]; exact h_loc_1758 o
  set power_bounds_of_rank_le : V.dedekind_fiber[X] := outer_coeff s.σ.eight_times_genus_sub_one G ^ s.weighted_basis_size with hnB
  have hn : ∀ o, power_bounds_of_rank_le.map (V.value_1 o) = (V.C o).scaled_ball_mean_le_integral A ^ s.weighted_basis_size := fun o => by
    rw [hnB, Polynomial.map_pow, ← outer_coeff_map, hG]
  obtain ⟨l, hl⟩ := compatible_sections_subring.exists_auxiliary_section_polynomial power_bounds_of_rank_le fun o => by
    rw [hn]
    exact pow_ne_zero _ ((V.C o).aeval_ne_zero_of_invariant_specialization A)
  choose coordinate_images_linear_independent h_lt_359 using exists_bounded_bivariate_representative_1 V A
  obtain ⟨pc, hpc⟩ := exists_common_number_field V A (pair_generated_subring.local_integrality_bound (aeval_mem_of_integral_coeffs V A power_bounds_of_rank_le)
    (pow_mem (chart_mem_pair_generated_subring V A A) _)) (N := coordinate_images_linear_independent) fun o => by
      rw [hn]
      exact h_lt_359 o
  obtain ⟨χ, h_arg_55⟩ := exists_uniform_characteristic_polynomial V A B
  let lc : V.dedekind_fiber := ⟨fun o => (((χ.coeff 0).coeff (s.σ.eight_times_genus_sub_one * s.σ.eight_times_genus_sub_one)).1 o)⁻¹,
    compatible_sections_subring.inv_mem_of_residue_ne_zero ((χ.coeff 0).coeff _).2⟩
  have hlc : ∀ o, V.value_1 o lc = (V.C o).distinguished_function A B := fun o => by
    simp only [lc, compatible_sections_subring.point_value_eq_map_aeval, LocalPolynomialData.distinguished_function, ← h_arg_55 o, coeff_map, coe_mapRingHom]
  have hpn : ∀ o, (Polynomial.C lc * χ.coeff 0).map (V.value_1 o) = (V.C o).frame_polynomial A B := fun o => by
    rw [Polynomial.map_mul, map_C, hlc, LocalPolynomialData.frame_polynomial, ← h_arg_55 o, coeff_map, coe_mapRingHom]
  have h_ne_zero_106 : ∀ o, (V.C o).distinguished_function A B ≠ 0 := fun o => by
    have h1 := (hm o).1
    rw [LocalPolynomialData.frame_polynomial, coeff_C_mul] at h1
    exact left_ne_zero_of_mul_eq_one h1
  choose iterated_twisted_derivation h_le_1960 using fun o => (V.C o).ternary_evaluation_quotient A B (h_loc_20711 o) (h_loc_2886 o) (h_ne_zero_106 o)
  have hw : (fun o => aeval ((V.C o).x_coord A)
      ((power_bounds_of_rank_le * (Polynomial.C lc * χ.coeff 0) ^ s.weighted_basis_size).map (V.value_1 o)) /
      aevalAeval ((V.C o).x_coord A) ((V.C o).affine_y A) (scalar_extension_ternary ((V.C o).G A)
        (den.map (mapRingHom (V.value_1 o))) (num.map (mapRingHom (V.value_1 o))))) ∈
      pair_generated_subring (fun o => (V.X o).F) V.J (fun o => (V.C o).x_coord A) fun o => (V.C o).affine_y A := by
    refine pair_generated_subring.local_integrality_bound (aeval_mem_of_integral_coeffs V A _) ?_
    convert pair_generated_subring.eval_mem_of_sup_inf_closed (F := fun o => (V.X o).F) (H := V.J) (x := fun o => (V.C o).x_coord A)
      (y := fun o => (V.C o).affine_y A) (scalar_extension_ternary G den num) using 1
    funext o
    rw [eval_section_eq_aeval_aeval, ← scalar_extension_ternary_map, hG]
  obtain ⟨exists_bounded_analytic_order, hwc⟩ := exists_common_number_field V A hw (N := iterated_twisted_derivation) fun o => by
    rw [Polynomial.map_mul, hn, Polynomial.map_pow, hpn]
    exact h_le_1960 o
  have hmo : ∀ o, coeff_eq_one_and_nat_degree_le (s.σ.eight_times_genus_sub_one * s.σ.eight_times_genus_sub_one * s.weighted_basis_size)
      (((Polynomial.C lc * χ.coeff 0) ^ s.weighted_basis_size).map (V.value_1 o)) := fun o => by
    rw [Polynomial.map_pow, hpn]
    refine degree_condition_of_monic ((hm o).monic_of_monic_specializations.pow _) ?_
    rw [(hm o).monic_of_monic_specializations.natDegree_pow, (hm o).nat_degree_eq]
    ring
  obtain ⟨a, ha⟩ := exists_resultant_bezout_coeffs V (by have := eight_times_genus_sub_one_pos (s := s); unfold WeightedBasisData.weighted_basis_size; positivity)
    _ power_bounds_of_rank_le hmo fun o => by
      rw [Polynomial.map_pow, hpn, hn]
      exact (hc o).pow
  refine ⟨⟨num, den, pc, exists_bounded_analytic_order, power_bounds_of_rank_le, l, power_bounds_of_rank_le.natDegree, a, χ, lc⟩, fun o => ?_⟩
  refine ⟨h_loc_20711 o, h_loc_2886 o, hn o, hl.map _, ?_, h_arg_55 o, hlc o, ?_, ?_, ?_⟩
  · show (V.C o).BoundedBivariateRepresentative A (pc.map _) (aeval _ (power_bounds_of_rank_le.map (V.value_1 o)) / _)
    rw [hpc, hn]
    exact h_lt_359 o
  · show (V.C o).BoundedBivariateRepresentative A (exists_bounded_analytic_order.map _) _
    rw [hwc, PrimitiveElementDerivationData.auxiliary_poly_map]
    convert h_le_1960 o using 2
    · show aeval _ (power_bounds_of_rank_le.map (V.value_1 o) * ((Polynomial.C lc * χ.coeff 0).map (V.value_1 o)) ^ s.weighted_basis_size) = _
      rw [hn, hpn]
    · rfl
  · rw [PrimitiveElementDerivationData.auxiliary_poly_map, ← Polynomial.map_pow]
    exact (ha o).1
  · rw [PrimitiveElementDerivationData.auxiliary_poly_map, ← Polynomial.map_pow]
    exact (ha o).2

end w_arith.scalar_extension_condition_1
