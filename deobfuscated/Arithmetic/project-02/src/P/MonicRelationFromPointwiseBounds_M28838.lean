module
public import P.Value_M67789
public import P.RingMapCompCompatible_M98814
public import P.LocalPresentationMonic_M16532

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {s : WeightedBasisData} {R S : Type} [CommRing R] [CommRing S]

theorem WeightedBasisData.polynomial_index_degree_pos (s : WeightedBasisData) (η : s.polynomial_family_index_1) : 0 < s.polynomial_index_degree η := by
  rcases η with c | v
  · simp [WeightedBasisData.polynomial_index_degree]
  · simpa [WeightedBasisData.polynomial_index_degree] using s.β.d_pos

theorem WeightedBasisData.index_degree_mul_lt (s : WeightedBasisData) (η : s.polynomial_family_index_1) : s.σ.eight_times_genus_sub_one * s.polynomial_index_degree η < s.scaled_genus_degree_succ := by
  have hd := s.β.d_pos
  rcases η with c | v
  · simp only [WeightedBasisData.polynomial_index_degree, WeightedBasisData.scaled_genus_degree_succ, Sum.elim_inl, mul_one]
    have := Nat.mul_le_mul_left s.σ.eight_times_genus_sub_one hd
    omega
  · simp [WeightedBasisData.polynomial_index_degree, WeightedBasisData.scaled_genus_degree_succ]

namespace BranchCoordinateData

variable (b : BranchCoordinateData s R) (f : R →+* S)

theorem hypersurface_presentation_map (c : s.σ.Γ) : (b.map_abelian_variety_points f).exists_local_hypersurface_presentation c = (b.exists_local_hypersurface_presentation c).map (mapRingHom f) :=
  ValuativeRankOneBounds.hypersurface_map_eq f b.core c

theorem auxiliary_transform_map (c : s.σ.Γ) (t : s.σ.FilteredRationalSection) : (b.map_abelian_variety_points f).auxiliary_variable_polynomial_transform c t = (b.auxiliary_variable_polynomial_transform c t).map (mapRingHom f) :=
  ValuativeRankOneBounds.map_auxiliary_transform f b.core c t

theorem map_point_value (i : Fin s.β.r) : (b.map_abelian_variety_points f).value_1 i = f (b.value_1 i) := rfl

theorem tangent_minor_map (q : admissible_support_index (Fin s.β.r)) : (b.map_abelian_variety_points f).tangent_minor_cross_identity q = f (b.tangent_minor_cross_identity q) := by
  simp only [tangent_minor_cross_identity, map_point_value, map_mul, map_sub]
  rfl

theorem restrict_to_line_map (η : s.polynomial_family_index_1) : (b.map_abelian_variety_points f).restrict_to_line η = (b.restrict_to_line η).map f := by
  rcases η with c | v
  · simp [restrict_to_line]
  · simp only [restrict_to_line, Sum.elim_inr]
    exact PolynomialDegreeParameters.finite_family_polynomial_map f b.branch

theorem map_affine_rescaling (η : s.polynomial_family_index_1) : (b.map_abelian_variety_points f).exists_balanced_affine_rescaling η = f (b.exists_balanced_affine_rescaling η) := by
  rcases η with c | v
  · simp [exists_balanced_affine_rescaling]
  · rfl

theorem map_error_bound (η : s.polynomial_family_index_1) : (b.map_abelian_variety_points f).exists_nonneg_error_bound η = f (b.exists_nonneg_error_bound η) := by
  rcases η with c | v
  · simp [exists_nonneg_error_bound]
  · simp only [exists_nonneg_error_bound, Sum.elim_inr, map_point_value, map_sub]

theorem map_indexed_coefficient_1 (η : s.polynomial_family_index_1) : (b.map_abelian_variety_points f).polynomial_index_coefficient η = f (b.polynomial_index_coefficient η) := by
  rcases η with c | v
  · simp [polynomial_index_coefficient]
  · rfl

theorem map_relation_polynomial (η : s.polynomial_family_index_1) : (b.map_abelian_variety_points f).one_or_variable_of_coordinate η = (b.one_or_variable_of_coordinate η).map f := by
  simp only [one_or_variable_of_coordinate, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, map_indexed_coefficient_1,
    restrict_to_line_map, map_affine_rescaling]

theorem map_bivariate_family (η : s.polynomial_family_index_1) :
    (b.map_abelian_variety_points f).auxiliary_bivariate_family η = (b.auxiliary_bivariate_family η).map (mapRingHom f) := by
  rcases η with c | v
  · simp only [auxiliary_bivariate_family, hypersurface_presentation_map, derivative_map, Polynomial.map_pow]
  · have hr : (b.map_abelian_variety_points f).tangent_minor_cross_identity = fun q => f (b.tangent_minor_cross_identity q) := funext (tangent_minor_map b f)
    simp only [auxiliary_bivariate_family, hr, map_indexed_polynomial, map_relation_polynomial, Polynomial.map_C, coe_mapRingHom,
      Polynomial.map_comp]

theorem map_linear_forms_comparison (sc : dimension_indexed_polynomial_indices s.σ.g → R) (η : s.polynomial_family_index_1) :
    (b.map_abelian_variety_points f).valuation_comparison_of_linear_forms (fun i => f (sc i)) η = (b.valuation_comparison_of_linear_forms sc η).map_abelian_variety_points f := by
  simp only [valuation_comparison_of_linear_forms, FiberLineRelation.map_abelian_variety_points, hypersurface_presentation_map, restrict_to_line_map, map_affine_rescaling, map_error_bound,
    map_indexed_coefficient_1, FiberLineRelation.mk.injEq, true_and]
  refine ⟨rfl, funext fun c => ?_, trivial⟩
  rcases c with i | _ | _
  · simp [auxiliary_transform_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
    rfl
  · simp [Polynomial.map_mul, Polynomial.map_C]
  · simp [map_bivariate_family, Polynomial.map_mul, Polynomial.map_C]

theorem comparison_relation_polynomial (sc : dimension_indexed_polynomial_indices s.σ.g → R) (η : s.polynomial_family_index_1) : (b.valuation_comparison_of_linear_forms sc η).one_or_variable_of_coordinate = b.one_or_variable_of_coordinate η := rfl

theorem map_points_comp {T : Type} [CommRing T] (g : S →+* T) : (b.map_abelian_variety_points f).map_abelian_variety_points g = b.map_abelian_variety_points (g.comp f) := by
  simp only [map_abelian_variety_points, RingHom.comp_apply, Polynomial.map_map, mapRingHom_comp]

theorem local_presentation_degree (c : s.σ.Γ) : coeff_eq_one_and_nat_degree_le s.σ.eight_times_genus_sub_one (b.exists_local_hypersurface_presentation c) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, by simp [Subsingleton.elim (b.exists_local_hypersurface_presentation c) 0]⟩
  · exact degree_condition_of_monic (ValuativeRankOneBounds.local_presentation_monic _ _) (ValuativeRankOneBounds.nat_degree_local_presentation _ _)

theorem restrict_to_line_degree (η : s.polynomial_family_index_1) : coeff_eq_one_and_nat_degree_le (s.polynomial_index_degree η) (b.restrict_to_line η) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, by simp [Subsingleton.elim (b.restrict_to_line η) 0]⟩
  rcases η with c | v
  · exact degree_condition_of_monic monic_X (by simp [restrict_to_line, WeightedBasisData.polynomial_index_degree])
  · exact degree_condition_of_monic (PolynomialDegreeParameters.finite_family_polynomial_monic _) (PolynomialDegreeParameters.nat_degree_family_polynomial _)

theorem exists_finite_descent_data : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ b' : BranchCoordinateData s A, b'.map_abelian_variety_points A.subtype = b := by
  refine ⟨Set.range b.core ∪ Set.range b.branch ∪
      Set.range (fun p : Σ k : ValuationUnitChart s.σ.g, Fin (two_mul_sub_one_mul_pred s.σ.g k.1) × degree_polynomial_data (k.1 * s.σ.eight_times_genus_sub_one ^ 2) =>
        b.left p.1 p.2.1 p.2.2) ∪ {b.U, b.size_le_2, b.q, b.computable_inv} ∪
      ⋃ η, specialization_set (b.polynomial_list_entry η) ∪ complex_coeff_set (b.denom η) ∪ complex_coeff_set (b.family_size_le η), ?_, fun A hA => ?_⟩
  · exact ((((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.toFinite _)).union (Set.finite_iUnion fun η =>
        ((specialization_set_finite _).union (finite_complex_coeff_set _)).union (finite_complex_coeff_set _))
  choose cof h_loc_11972 using fun η => exists_bivariate_lift (A := A) (q := b.polynomial_list_entry η) fun x hx =>
    hA (Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inl hx)⟩))
  choose den hden using fun η => exists_polynomial_over_subfield_1 (A := A) (q := b.denom η) fun x hx =>
    hA (Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inr hx)⟩))
  choose exists_bounded_degree_coefficients hwit using fun η => exists_polynomial_over_subfield_1 (A := A) (q := b.family_size_le η) fun x hx =>
    hA (Or.inr (Set.mem_iUnion.2 ⟨η, Or.inr hx⟩))
  refine ⟨⟨fun l => ⟨b.core l, hA (Or.inl (Or.inl (Or.inl (Or.inl ⟨l, rfl⟩))))⟩,
    fun l => ⟨b.branch l, hA (Or.inl (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩))))⟩,
    fun k a c => ⟨b.left k a c, hA (Or.inl (Or.inl (Or.inr ⟨⟨k, a, c⟩, rfl⟩)))⟩,
    ⟨b.U, hA (Or.inl (Or.inr (Or.inl rfl)))⟩, ⟨b.size_le_2, hA (Or.inl (Or.inr (Or.inr (Or.inl rfl))))⟩,
    ⟨b.q, hA (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩,
    ⟨b.computable_inv, hA (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩, cof, den, exists_bounded_degree_coefficients, b.index_le⟩, ?_⟩
  simp only [map_abelian_variety_points, h_loc_11972, hden, hwit]
  rfl

variable {b}

theorem polynomial_index_degree_conditions (h : PolynomialDegreeParameters.PolynomialIdentityWitness b.branch b.core) (sc : dimension_indexed_polynomial_indices s.σ.g → R) (η : s.polynomial_family_index_1) :
    (b.valuation_comparison_of_linear_forms sc η).PolynomialUnitConditions s.σ.eight_times_genus_sub_one (s.polynomial_index_degree η) := by
  refine ⟨b.local_presentation_degree _, b.restrict_to_line_degree η, ?_⟩
  rcases η with c | v
  · simp [valuation_comparison_of_linear_forms, exists_nonneg_error_bound, polynomial_index_coefficient]
  · exact h.inverse _ _ (Ne.symm v.2.1)

private theorem map_bivariate_relation (η : s.polynomial_family_index_1) :
    (b.polynomial_list_entry η * (derivative (b.exists_local_hypersurface_presentation (s.standard_chart η)) ^ s.σ.eight_times_genus_sub_one * C (derivative (b.restrict_to_line η))) -
      C (C (b.exists_nonneg_error_bound η)) * b.auxiliary_bivariate_family η * C ((b.denom η).comp (b.one_or_variable_of_coordinate η))).map (mapRingHom f) =
    (b.map_abelian_variety_points f).polynomial_list_entry η * (derivative ((b.map_abelian_variety_points f).exists_local_hypersurface_presentation (s.standard_chart η)) ^ s.σ.eight_times_genus_sub_one *
      C (derivative ((b.map_abelian_variety_points f).restrict_to_line η))) - C (C ((b.map_abelian_variety_points f).exists_nonneg_error_bound η)) * (b.map_abelian_variety_points f).auxiliary_bivariate_family η *
      C (((b.map_abelian_variety_points f).denom η).comp ((b.map_abelian_variety_points f).one_or_variable_of_coordinate η)) := by
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, coe_mapRingHom,
    derivative_map, hypersurface_presentation_map, restrict_to_line_map, map_error_bound, map_bivariate_family, map_relation_polynomial,
    Polynomial.map_comp]
  rfl

theorem IsNormalizedClassScaling.map (h : b.IsNormalizedClassScaling) : (b.map_abelian_variety_points f).IsNormalizedClassScaling := by
  refine ⟨h.core.map f, h.branch.map f, fun k => (h.independent k).map f, ?_, ?_, fun η => (h.nonzero η).map f,
    fun η => ?_⟩
  · change f b.U * f b.size_le_2 = 1
    rw [← map_mul, h.mul_inverse_eq_one, map_one]
  · change f b.q * f b.computable_inv = 1
    rw [← map_mul, h.mul_inverse, map_one]
  · have := Polynomial.map_dvd (mapRingHom f) (h.polynomial_list_entry η)
    rw [map_bivariate_relation, ← hypersurface_presentation_map] at this
    exact this

private theorem exists_separating_hom_subfamily {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)]
    {f : ∀ o, R →+* T o} (hf : ring_hom_family_condition f) :
    ∃ o : {r : R // r ≠ 0} → Ω, ring_hom_family_condition fun r => f (o r) := by
  have hex : ∀ r : {r : R // r ≠ 0}, ∃ o, f o r.1 ≠ 0 := fun r =>
    not_forall.1 fun hr => r.2 (hf _ hr)
  choose o ho using hex
  refine ⟨o, fun r hr => ?_⟩
  by_contra h0
  exact ho ⟨r, h0⟩ (hr ⟨r, h0⟩)

theorem IsNormalizedClassScaling.monic_relation_from_pointwise_bounds {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : ring_hom_family_condition f) (h : ∀ o, (b.map_abelian_variety_points (f o)).IsNormalizedClassScaling) : b.IsNormalizedClassScaling := by
  obtain ⟨o, ho⟩ := exists_separating_hom_subfamily hf
  refine ⟨?_, ?_, fun k => ?_, ?_, ?_, fun η => ?_, fun η => ?_⟩
  · exact (ValuativeRankOneBounds.closed_chart_core (ι := s.σ.ChartCoefficientIndex) id).monic_relation_from_pointwise_bounds _ ho (x := b.core) fun r => (h (o r)).core
  · exact (PolynomialDegreeParameters.closed_polynomial_identity_witness (ι := s.σ.ChartCoefficientIndex ⊕ s.β.RootVariable) Sum.inl Sum.inr).monic_relation_from_pointwise_bounds _ ho
      (x := Sum.elim b.core b.branch) fun r => (h (o r)).branch
  · exact (ValuativeRankOneBounds.closed_field_embedding_condition (ι := s.σ.ChartCoefficientIndex ⊕ Fin (two_mul_sub_one_mul_pred s.σ.g k.1) × degree_polynomial_data (k.1 * s.σ.eight_times_genus_sub_one ^ 2))
      (fun a => s.basis ⟨k, a⟩) Sum.inl fun a q => Sum.inr (a, q)).monic_relation_from_pointwise_bounds _ ho
      (x := Sum.elim b.core fun p => b.left k p.1 p.2) fun r => (h (o r)).independent k
  · refine hf.eq fun o => ?_
    rw [map_mul, map_one]
    exact (h o).mul_inverse_eq_one
  · refine hf.eq fun o => ?_
    rw [map_mul, map_one]
    exact (h o).mul_inverse
  · exact hf.polynomial_condition_descends fun o => (h o).nonzero η
  · refine hf.polynomial.galois_prime_set_estimate (ValuativeRankOneBounds.local_presentation_monic _ _) fun o => ?_
    rw [map_bivariate_relation, ← hypersurface_presentation_map]
    exact (h o).polynomial_list_entry η

end BranchCoordinateData

end w_arith.scalar_extension_condition_1
