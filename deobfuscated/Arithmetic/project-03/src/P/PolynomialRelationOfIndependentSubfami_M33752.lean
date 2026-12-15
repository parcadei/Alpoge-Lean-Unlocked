module
public import P.Value_M01369
public import P.NestedAevalEqMapEval_M13499
public import P.WeightedPhaseMem_M37002

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace WeightedTranslationFamily

variable {s : WeightedBasisData} {d : ℕ} {Ω : Type} (V : WeightedTranslationFamily s d Ω)

abbrev fin_105 (c : s.σ.Γ) : Subring (∀ o, (V.X o).K) :=
  pair_generated_subring (fun o => (V.X o).F) V.J (fun o => (V.C o).x_coord c) fun o => (V.C o).affine_y c

theorem exists_labelled_polynomial (c : s.σ.Γ) (o : Ω) : ∃ G, (V.X o).labelled_polynomial_condition (V.e o) (V.eq_zero_of_grid_vanishing c) G :=
  ⟨_, (V.C o).smooth_coordinates_of_affine_open c⟩

theorem bounded_section_generators (o : Ω) : (V.X o).BoundedSectionGenerators (V.J o) (V.e o) :=
  (V.admissible o).toBoundedSectionGenerators

theorem level_bound_of_free_family (c : s.σ.Γ) : ∃ G : V.dedekind_fiber[X][Y], G.Monic ∧
    ∀ o, (V.C o).G c = G.map (mapRingHom (compatible_sections_subring.value_1 o)) := by
  obtain ⟨G, hm, -, hG⟩ := exists_labelled_polynomial_1 s.σ.two_le V.bounded_section_generators (V.exists_labelled_polynomial c)
  exact ⟨G, hm, fun o => ((V.C o).smooth_coordinates_of_affine_open c).coordinate_data_of_field_condition.plane_interpolation_bound (hG o).coordinate_data_of_field_condition⟩

theorem coordinate_finset_le (c c' : s.σ.Γ) : V.fin_105 c ≤ V.fin_105 c' := by
  obtain ⟨hx, hy⟩ := monomial_triple_mem_pair_generated_subring s.σ.two_le V.bounded_section_generators (V.exists_labelled_polynomial c') (V.eq_zero_of_grid_vanishing c)
  exact pair_generated_subring.mul_vec_coordinate_norm_le hx hy

theorem aeval_mem_of_integral_coeffs {x y w : ∀ o, (V.X o).K} (hw : w ∈ pair_generated_subring (fun o => (V.X o).F) V.J x y)
    (Q : V.dedekind_fiber[X]) :
    (fun o => aeval (w o) (Q.map (compatible_sections_subring.value_1 o))) ∈ pair_generated_subring (fun o => (V.X o).F) V.J x y := by
  convert pair_generated_subring.eval_pair_mem_generated_subring hw hw (Polynomial.C Q) using 1
  funext o
  rw [eval_section_eq_aeval_aeval, Polynomial.map_C, aevalAeval_C]
  rfl

theorem polynomial_relation_of_independent_subfamily : ∃ Q : V.dedekind_fiber[X], Q.natDegree ≤ s.β.d ∧ ∀ o, Q.map (compatible_sections_subring.value_1 o) = (V.C o).π :=
  compatible_sections_subring.exists_bounded_nonzero_polynomial _ _ (fun o => (V.C o).monic.2) V.pow_mul_aeval_mem_graded

theorem chart_mem_pair_generated_subring (c : s.σ.Γ) : (fun o => (V.C o).regular_away_from_pole_criterion c) ∈ V.fin_105 c := by
  obtain ⟨G, -, hG⟩ := V.level_bound_of_free_family c
  convert pair_generated_subring.eval_mem_of_sup_inf_closed (F := fun o => (V.X o).F) (H := V.J) (x := fun o => (V.C o).x_coord c)
    (y := fun o => (V.C o).affine_y c) (derivative G) using 1
  funext o
  rw [eval_section_eq_aeval_aeval, LocalPolynomialData.regular_away_from_pole_criterion, hG o, derivative_map]

theorem normalized_coordinate_mem_1 (η : s.polynomial_family_index_1) : (fun o => (V.C o).normalized_coordinate_value η) ∈ V.fin_105 s.σ.subfield_degree_condition_holds_1 := by
  rcases η with c | v
  · exact (monomial_triple_mem_pair_generated_subring s.σ.two_le V.bounded_section_generators (V.exists_labelled_polynomial s.σ.subfield_degree_condition_holds_1) (V.eq_zero_of_grid_vanishing c)).1
  · obtain ⟨Q, -, hQ⟩ := V.polynomial_relation_of_independent_subfamily
    have hπ := V.aeval_mem_of_integral_coeffs (pair_generated_subring.left_mem_pair_generated_subring (F := fun o => (V.X o).F) (H := V.J)
      (x := fun o => (V.C o).x_coord s.σ.subfield_degree_condition_holds_1) (y := fun o => (V.C o).affine_y s.σ.subfield_degree_condition_holds_1)) Q
    have ha : ∀ i, (fun o => algebraMap (V.X o).F (V.X o).K ((V.C o).a i)) ∈ V.fin_105 s.σ.subfield_degree_condition_holds_1 :=
      fun i => pair_generated_subring.algebra_map_mem_of_abs_le_one (⟨_, V.weighted_phase_mem i⟩ : V.dedekind_fiber)
    convert pair_generated_subring.local_integrality_bound (sub_mem hπ (ha v.1.2.1)) (sub_mem (ha v.1.2.2) (ha v.1.2.1)) using 1
    funext o
    simp [LocalPolynomialData.normalized_coordinate_value, hQ]

theorem frame_pole_value_mem_bound (η : s.polynomial_family_index_1) : (fun o => (V.C o).frame_pole_value η) ∈ V.fin_105 s.σ.subfield_degree_condition_holds_1 := by
  rcases η with c | v
  · exact pow_mem (V.coordinate_finset_le c _ (V.chart_mem_pair_generated_subring c)) _
  · let r : admissible_support_index (Fin s.β.r) → V.dedekind_fiber := fun q => ⟨fun o => FramePoleData.cross_ratio (V.C o).a q, by
      have ha := V.weighted_phase_mem
      convert mul_mem (sub_mem (ha q.1) (ha q.2.1)) (compatible_sections_subring.inv_mem_of_residue_ne_zero (sub_mem (ha q.2.2.1) (ha q.2.2.2)))
        using 1
      funext o
      simp [FramePoleData.cross_ratio, div_eq_mul_inv]⟩
    convert V.aeval_mem_of_integral_coeffs (V.normalized_coordinate_mem_1 (.inr v)) (polynomial_of_indexed_coefficients r v) using 1
    funext o
    rw [← map_indexed_polynomial]
    rfl

theorem trivialized_form_mem_bound (η : s.polynomial_family_index_1) {k : ℕ} {f : ∀ o, (V.X o).K}
    (hf : BoundedNormalizedSections V.X V.J V.e (V.eq_zero_of_grid_vanishing s.σ.subfield_degree_condition_holds_1) k f) :
    (fun o => ((V.C o).valuation_comparison_of_linear_forms η).triv k (f o)) ∈ V.fin_105 s.σ.subfield_degree_condition_holds_1 := by
  obtain ⟨G, -, hG⟩ := V.level_bound_of_free_family s.σ.subfield_degree_condition_holds_1
  have hr := pair_generated_subring.derivative_ratio_mem_subring (G := G) (fun o => by
    rw [← hG o]; exact ((V.C o).smooth_coordinates_of_affine_open _).coordinate_data_of_field_condition) (fun o => rat_func_derivation (V.X o).F (V.X o).x) (V.normalized_coordinate_mem_1 η)
  have := mul_mem (mul_mem hf.bounded (pow_mem (V.frame_pole_value_mem_bound η) k)) (pow_mem (pair_generated_subring.inv_mem_of_residue_ne_zero hr) k)
  convert this using 1
  funext o
  obtain ⟨h1, h2⟩ := (V.C o).normalized_derivation_mul_eq_one η
  have h0 := ((V.C o).smooth_coordinates_of_affine_open s.σ.subfield_degree_condition_holds_1).local_factor_congruence.2.2
  have hq := right_ne_zero_of_mul_eq_one h2
  have ht := eq_inv_of_mul_eq_one_left h2
  simp only [Frame.triv_eq_mul_pow, LocalPolynomialData.valuation_comparison_of_linear_forms, Pi.mul_apply, Pi.pow_apply]
  rw [ht]
  field_simp
  ring

theorem frame_product_polynomial_bound (hT : FramePoleHypotheses) (η : s.polynomial_family_index_1) {k m : ℕ} {b : Fin m → ∀ o, (V.X o).K}
    (hb : ∀ a, BoundedNormalizedSections V.X V.J V.e (V.eq_zero_of_grid_vanishing s.σ.subfield_degree_condition_holds_1) k (b a)) (γ : Fin m → ℕ) (i : ℕ) :
    (fun o => ((((V.C o).presentation_relation hT).frame η).polynomial_of_adjoin_element
      (∏ a, (((V.C o).presentation_relation hT).frame η).triv k (b a o) ^ γ a)).coeff i) ∈
        compatible_sections_subring (fun o => (V.X o).F) V.J := by
  rcases isEmpty_or_nonempty Ω with h_mem_2487 | ⟨⟨h_loc_18639⟩⟩
  · convert zero_mem (compatible_sections_subring (fun o => (V.X o).F) V.J)
  have hu : (fun o => ∏ a, ((V.C o).valuation_comparison_of_linear_forms η).triv k (b a o) ^ γ a) ∈ V.fin_105 (s.standard_chart η) := by
    refine V.coordinate_finset_le s.σ.subfield_degree_condition_holds_1 _ ?_
    convert prod_mem fun a (_ : a ∈ Finset.univ) => pow_mem (V.trivialized_form_mem_bound η (hb a)) (γ a) using 1
    funext o
    simp [Finset.prod_apply]
  have hreg : ∀ o, ((V.C o).valuation_comparison_of_linear_forms η).plane_parametrization_condition (∏ a, ((V.C o).valuation_comparison_of_linear_forms η).triv k (b a o) ^ γ a) := fun o =>
    IsIntegral.prod _ fun a _ => (((V.C o).genus_height_bound_3 hT k).isBounded η (b a o) ((hb a).mem o)).1.pow _
  obtain ⟨G, h_measurable_43, hG⟩ := V.level_bound_of_free_family (s.standard_chart η)
  have exists_weighted_homogeneous_monic_relation : G.natDegree = s.σ.eight_times_genus_sub_one := by
    rw [← h_measurable_43.natDegree_map (mapRingHom (compatible_sections_subring.value_1 h_loc_18639)), ← hG h_loc_18639,
      ((V.C h_loc_18639).smooth_coordinates_of_affine_open _).nat_degree_eq s.σ.two_le]
    rfl
  have h_loc_23519 : coeff_eq_one_and_nat_degree_le s.σ.eight_times_genus_sub_one G := ⟨by rw [← exists_weighted_homogeneous_monic_relation]; exact h_measurable_43.coeff_natDegree, exists_weighted_homogeneous_monic_relation.le⟩
  have hn : 0 < s.σ.eight_times_genus_sub_one := by
    have := s.σ.two_le
    unfold ValuativeRankOneBounds.eight_times_genus_sub_one
    omega
  have hxy : ∀ o, PlaneFunctionFieldPresentation ((V.C o).x_coord (s.standard_chart η)) ((V.C o).affine_y (s.standard_chart η))
      (G.map (mapRingHom (compatible_sections_subring.value_1 o))) := fun o => by
    rw [← hG o]
    exact ((V.C o).smooth_coordinates_of_affine_open _).coordinate_data_of_field_condition
  rcases η with c | v
  · let L : FiberLineRelation Empty V.dedekind_fiber := ⟨G, Polynomial.X, 0, 1, 1, 1, Empty.elim, Empty.elim⟩
    exact pair_generated_subring_estimate (L := L) hn one_pos ⟨h_loc_23519, ⟨coeff_X_one, natDegree_X_le⟩, mul_one 1⟩
      hxy (fun o => by simp [L, FiberLineRelation.map_abelian_variety_points, FiberLineRelation.exists_geometric_bound_of_generators, FiberLineRelation.one_or_variable_of_coordinate, LocalPolynomialData.valuation_comparison_of_linear_forms,
        LocalPolynomialData.normalized_coordinate_value, WeightedBasisData.standard_chart]) hu hreg i
  · obtain ⟨Q, h_loc_7783, hQ⟩ := V.polynomial_relation_of_independent_subfamily
    have ha := V.weighted_phase_mem
    have eva_108 : ∀ o, (V.C o).a v.1.2.2 - (V.C o).a v.1.2.1 ≠ 0 := fun o =>
      sub_ne_zero.2 ((V.C o).injective.ne (Ne.symm v.2.1))
    let L : FiberLineRelation Empty V.dedekind_fiber := ⟨G, Q, ⟨_, ha v.1.2.1⟩, ⟨_, sub_mem (ha v.1.2.2) (ha v.1.2.1)⟩,
      ⟨_, compatible_sections_subring.inv_mem_of_residue_ne_zero (sub_mem (ha v.1.2.2) (ha v.1.2.1))⟩, 1, Empty.elim, Empty.elim⟩
    have h_loc_23428 : coeff_eq_one_and_nat_degree_le s.β.d Q := ⟨Subtype.ext <| funext fun o => by
      simpa [coeff_map, (V.C o).monic.1] using congrArg (fun P => P.coeff s.β.d) (hQ o), h_loc_7783⟩
    have hunit : L.ρ * L.element_1 = 1 := Subtype.ext <| funext fun o => by
      simp [L, eva_108 o]
    exact pair_generated_subring_estimate (L := L) hn s.β.d_pos ⟨h_loc_23519, h_loc_23428, hunit⟩
      hxy (fun o => by simp [L, FiberLineRelation.map_abelian_variety_points, FiberLineRelation.exists_geometric_bound_of_generators, FiberLineRelation.one_or_variable_of_coordinate, LocalPolynomialData.valuation_comparison_of_linear_forms,
        LocalPolynomialData.normalized_coordinate_value, WeightedBasisData.standard_chart, hQ, div_eq_inv_mul]) hu hreg i

end WeightedTranslationFamily

end w_arith.scalar_extension_condition_1
