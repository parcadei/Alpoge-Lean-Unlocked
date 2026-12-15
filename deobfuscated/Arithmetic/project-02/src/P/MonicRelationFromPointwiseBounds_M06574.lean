module
public import P.MonicRelationFromPointwiseBounds_M28838
public import P.EncardGeOfShortVector_M66300

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {s : WeightedBasisData} {R S : Type} [CommRing R] [CommRing S]

namespace PrimitiveElementDerivationData

variable (P : PrimitiveElementDerivationData R) (b : BranchCoordinateData s R) (A B : s.σ.Γ) (e : ℕ)

theorem map_points_comp {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (P.map_abelian_variety_points f).map_abelian_variety_points g = P.map_abelian_variety_points (g.comp f) := by
  simp only [PrimitiveElementDerivationData.map_abelian_variety_points, Polynomial.map_map, mapRingHom_comp, RingHom.comp_apply]

theorem auxiliary_poly_map (f : R →+* S) : (P.map_abelian_variety_points f).auxiliary_poly = P.auxiliary_poly.map f := by
  simp only [auxiliary_poly, PrimitiveElementDerivationData.map_abelian_variety_points, coeff_map, coe_mapRingHom, Polynomial.map_mul, map_C]

theorem finite_place_relation_bound : (P.relation_generator_set b A e).Finite := by
  exact (((((((((specialization_set_finite _).union (specialization_set_finite _)).union (specialization_set_finite _)).union
    (specialization_set_finite _)).union (specialization_set_finite _)).union (finite_complex_coeff_set _)).union (finite_complex_coeff_set _)).union
      (finite_complex_coeff_set _)).union (Set.finite_iUnion fun _ => specialization_set_finite _)).insert _

theorem map_relation_generator_set (f : R →+* S) : (P.map_abelian_variety_points f).relation_generator_set (b.map_abelian_variety_points f) A e = f '' P.relation_generator_set b A e := by
  have hG : (b.exists_local_hypersurface_presentation A).Monic := ValuativeRankOneBounds.local_presentation_monic b.core A
  simp only [relation_generator_set, Set.image_insert_eq, Set.image_union, Set.image_iUnion, ← specialization_set_map, ← complex_coeff_set_map,
    BranchCoordinateData.hypersurface_presentation_map, BranchCoordinateData.auxiliary_transform_map, auxiliary_poly_map, ← Polynomial.map_pow,
    ← map_modByMonic _ hG]
  rfl

theorem exists_finite_descent_data : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ P' : PrimitiveElementDerivationData A, P'.map_abelian_variety_points A.subtype = P := by
  refine ⟨specialization_set P.num ∪ specialization_set P.den ∪ specialization_set P.size_le_4 ∪ specialization_set P.size_le_1 ∪
    complex_coeff_set P.n ∪ complex_coeff_set P.solution_size_le ∪ complex_coeff_set P.a ∪ specialization_set P.χ ∪ {P.lcInv}, ?_, fun A hA => ?_⟩
  · exact ((((((((specialization_set_finite _).union (specialization_set_finite _)).union (specialization_set_finite _)).union
      (specialization_set_finite _)).union (finite_complex_coeff_set _)).union (finite_complex_coeff_set _)).union (finite_complex_coeff_set _)).union
        (specialization_set_finite _)).union (Set.finite_singleton _)
  simp only [Set.union_subset_iff, Set.singleton_subset_iff] at hA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, abv_100⟩, h7⟩, h_loc_9582⟩, h_loc_102⟩ := hA
  obtain ⟨num, hnum⟩ := exists_bivariate_lift h1
  obtain ⟨den, hden⟩ := exists_bivariate_lift h2
  obtain ⟨pc, hpc⟩ := exists_bivariate_lift h3
  obtain ⟨exists_bounded_analytic_order, hwc⟩ := exists_bivariate_lift h4
  obtain ⟨n, hn⟩ := exists_polynomial_over_subfield_1 h5
  obtain ⟨w, hw⟩ := exists_polynomial_over_subfield_1 abv_100
  obtain ⟨a, ha⟩ := exists_polynomial_over_subfield_1 h7
  obtain ⟨χ, hχ⟩ := exists_bivariate_lift h_loc_9582
  refine ⟨⟨num, den, pc, exists_bounded_analytic_order, n, w, P.index_le, a, χ, ⟨P.lcInv, h_loc_102⟩⟩, ?_⟩
  simp only [PrimitiveElementDerivationData.map_abelian_variety_points, hnum, hden, hpc, hwc, hn, hw, ha, hχ, Subring.coe_subtype]

variable {P b A B e}

theorem IsNormalizedClassScaling.map (h : P.IsNormalizedClassScaling b A B e) (f : R →+* S) :
    (P.map_abelian_variety_points f).IsNormalizedClassScaling (b.map_abelian_variety_points f) A B e := by
  have hE : (b.map_abelian_variety_points f).exists_local_hypersurface_presentation = fun c => (b.exists_local_hypersurface_presentation c).map (mapRingHom f) :=
    funext (BranchCoordinateData.hypersurface_presentation_map b f)
  have hN : (b.map_abelian_variety_points f).auxiliary_variable_polynomial_transform A = fun t => (b.auxiliary_variable_polynomial_transform A t).map (mapRingHom f) :=
    funext (BranchCoordinateData.auxiliary_transform_map b f A)
  have hD {x y : R[X][Y]} (hxy : x ∣ y) : x.map (mapRingHom f) ∣ y.map (mapRingHom f) :=
    Polynomial.map_dvd _ hxy
  refine ⟨?_, h.nonzero.map f, ?_, ?_, h.genus_polynomial_condition_2.map _, fun j => ?_, ?_, ?_, ?_⟩
  · rw [hE, hN]
    simpa [PrimitiveElementDerivationData.map_abelian_variety_points] using hD h.fraction
  · rw [hE]
    simpa [PrimitiveElementDerivationData.map_abelian_variety_points, derivative_map] using hD h.polar
  · rw [hE, auxiliary_poly_map]
    simpa [PrimitiveElementDerivationData.map_abelian_variety_points, scalar_extension_ternary_map] using hD h.wronskian
  · simp only [PrimitiveElementDerivationData.map_abelian_variety_points, coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans (h.coeff_nat_degree_le j)
  · rw [hE, hN]
    simpa [PrimitiveElementDerivationData.map_abelian_variety_points, Polynomial.map_sum, ValuativeRankOneBounds.bivariate_polynomial_map] using hD h.eqn
  · rw [auxiliary_poly_map]
    exact h.weighted_coeff.map f
  · rw [auxiliary_poly_map]
    simpa [PrimitiveElementDerivationData.map_abelian_variety_points] using Polynomial.map_dvd f h.exists_integer_of_power_basis_exists_root

theorem IsNormalizedClassScaling.monic_relation_from_pointwise_bounds {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : ring_hom_family_condition f)
    (h : ∀ o, (P.map_abelian_variety_points (f o)).IsNormalizedClassScaling (b.map_abelian_variety_points (f o)) A B e) : P.IsNormalizedClassScaling b A B e := by
  have hF := hf.polynomial
  have hG : (b.exists_local_hypersurface_presentation A).Monic := ValuativeRankOneBounds.local_presentation_monic b.core A
  have hE (o : Ω) : (b.map_abelian_variety_points (f o)).exists_local_hypersurface_presentation = fun c => (b.exists_local_hypersurface_presentation c).map (mapRingHom (f o)) :=
    funext (BranchCoordinateData.hypersurface_presentation_map b (f o))
  have hN (o : Ω) : (b.map_abelian_variety_points (f o)).auxiliary_variable_polynomial_transform A = fun t => (b.auxiliary_variable_polynomial_transform A t).map (mapRingHom (f o)) :=
    funext (BranchCoordinateData.auxiliary_transform_map b (f o) A)
  have hnorm : coeff_eq_one_and_nat_degree_le (s.σ.eight_times_genus_sub_one * s.σ.eight_times_genus_sub_one) P.auxiliary_poly :=
    hf.projective_coordinate_polynomial_bound fun o => auxiliary_poly_map P (f o) ▸ (h o).weighted_coeff
  refine ⟨hF.galois_prime_set_estimate hG fun o => ?_, hf.polynomial_condition_descends fun o => (h o).nonzero, hF.galois_prime_set_estimate hG fun o => ?_,
    hF.galois_prime_set_estimate hG fun o => ?_, hF.projective_coordinate_polynomial_bound fun o => (h o).genus_polynomial_condition_2, fun j => hf.minpoly_nat_degree_le_of_size fun o => ?_,
    hF.galois_prime_set_estimate hG fun o => ?_, hnorm, hf.galois_prime_set_estimate (hnorm.monic_of_monic_specializations.pow e) fun o => ?_⟩
  · have h1 := (h o).fraction
    rw [hE, hN] at h1
    simpa [PrimitiveElementDerivationData.map_abelian_variety_points] using h1
  · have h1 := (h o).polar
    rw [hE] at h1
    simpa [PrimitiveElementDerivationData.map_abelian_variety_points, derivative_map] using h1
  · have h1 := (h o).wronskian
    rw [hE, auxiliary_poly_map] at h1
    simpa [PrimitiveElementDerivationData.map_abelian_variety_points, scalar_extension_ternary_map] using h1
  · simpa [PrimitiveElementDerivationData.map_abelian_variety_points, coeff_map] using (h o).coeff_nat_degree_le j
  · have h1 := (h o).eqn
    rw [hE, hN] at h1
    simpa [PrimitiveElementDerivationData.map_abelian_variety_points, Polynomial.map_sum, ValuativeRankOneBounds.bivariate_polynomial_map] using h1
  · have h1 := (h o).exists_integer_of_power_basis_exists_root
    rw [auxiliary_poly_map] at h1
    simpa [PrimitiveElementDerivationData.map_abelian_variety_points] using h1

end PrimitiveElementDerivationData

end w_arith.scalar_extension_condition_1
