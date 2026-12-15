module
public import P.Value_M32450

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {κ : Type} {N n m : ℕ} {R S : Type} [CommRing R] [CommRing S] {L : FiberLineRelation κ R} {t : AdjoinedPolynomialFamily κ N R}

theorem FiberLineRelation.indexed_relation_polynomial_map (L : FiberLineRelation κ R) (f : R →+* S) : (L.map_abelian_variety_points f).one_or_variable_of_coordinate = L.one_or_variable_of_coordinate.map f := by
  simp [FiberLineRelation.one_or_variable_of_coordinate, FiberLineRelation.map_abelian_variety_points, Polynomial.map_mul, Polynomial.map_sub]

theorem FiberLineRelation.PolynomialUnitConditions.map (h : L.PolynomialUnitConditions n m) (f : R →+* S) : (L.map_abelian_variety_points f).PolynomialUnitConditions n m := by
  refine ⟨h.generator_polynomial_condition.map (mapRingHom f), h.projection_polynomial_condition.map f, ?_⟩
  simp only [FiberLineRelation.map_abelian_variety_points]
  rw [← map_mul, h.unit, map_one]

theorem AdjoinedPolynomialFamily.ring_map_comp_compatible {T : Type} [CommRing T] (t : AdjoinedPolynomialFamily κ N R) (f : R →+* S) (g : S →+* T) :
    (t.map_abelian_variety_points f).map_abelian_variety_points g = t.map_abelian_variety_points (g.comp f) := by
  simp only [AdjoinedPolynomialFamily.map_abelian_variety_points, Polynomial.map_map, mapRingHom_comp]

theorem AdjoinedPolynomialFamily.finite_adjoined_polynomial_family [Finite κ] (t : AdjoinedPolynomialFamily κ N R) : t.exists_sum_mul_of_mem_gen.Finite := by
  exact (Set.finite_iUnion fun c => specialization_set_finite (t.χ c)).union
    (Set.finite_iUnion fun γ => finite_complex_coeff_set (t.τ γ))

theorem AdjoinedPolynomialFamily.generators_map_eq_image (t : AdjoinedPolynomialFamily κ N R) (f : R →+* S) : (t.map_abelian_variety_points f).exists_sum_mul_of_mem_gen = f '' t.exists_sum_mul_of_mem_gen := by
  simp only [AdjoinedPolynomialFamily.exists_sum_mul_of_mem_gen, AdjoinedPolynomialFamily.map_abelian_variety_points, specialization_set_map, complex_coeff_set_map, Set.image_union, Set.image_iUnion]

theorem AdjoinedPolynomialFamily.exists_polynomial_over_subfield_1 {A : Subring R} (h : t.exists_sum_mul_of_mem_gen ⊆ A) :
    ∃ t' : AdjoinedPolynomialFamily κ N A, t'.map_abelian_variety_points A.subtype = t := by
  choose χ' hχ' using fun c => exists_bivariate_lift (A := A) (q := t.χ c) fun x hx =>
    h (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, hx⟩))
  choose τ' hτ' using fun γ => w_arith.scalar_extension_condition_1.exists_polynomial_over_subfield_1 (A := A) (q := t.τ γ) fun x hx =>
    h (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, hx⟩))
  refine ⟨⟨χ', τ'⟩, ?_⟩
  cases t
  simp only [AdjoinedPolynomialFamily.map_abelian_variety_points, hχ', hτ']

private theorem map_weighted_polynomial_sum (t : AdjoinedPolynomialFamily κ N R) (L : FiberLineRelation κ R) (f : R →+* S) (c : κ) :
    (∑ j ∈ Finset.range (n * m + 1), C (((t.χ c).coeff j).comp L.one_or_variable_of_coordinate) * L.num c ^ j *
      C (L.D.comp L.one_or_variable_of_coordinate) ^ (L.wt c * (n * m - j))).map (mapRingHom f) =
    ∑ j ∈ Finset.range (n * m + 1), C ((((t.map_abelian_variety_points f).χ c).coeff j).comp (L.map_abelian_variety_points f).one_or_variable_of_coordinate) *
      (L.map_abelian_variety_points f).num c ^ j *
        C ((L.map_abelian_variety_points f).D.comp (L.map_abelian_variety_points f).one_or_variable_of_coordinate) ^ ((L.map_abelian_variety_points f).wt c * (n * m - j)) := by
  rw [FiberLineRelation.indexed_relation_polynomial_map]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C, coe_mapRingHom,
    Polynomial.map_comp, AdjoinedPolynomialFamily.map_abelian_variety_points, FiberLineRelation.map_abelian_variety_points, coeff_map]

private theorem weighted_coordinate_map [Fintype κ] (hm : 0 < m) (hL : L.PolynomialUnitConditions n m) (t : AdjoinedPolynomialFamily κ N R)
    (f : R →+* S) (γ : κ → Fin N) :
    (t.τ γ * L.D ^ (∑ c, L.wt c * γ c)).map f =
      (t.map_abelian_variety_points f).τ γ * (L.map_abelian_variety_points f).D ^ (∑ c, (L.map_abelian_variety_points f).wt c * γ c) ∧
    ((bivariate_auxiliary_univariate_polynomial n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)).map f =
      (bivariate_auxiliary_univariate_polynomial n m (L.map_abelian_variety_points f).G (L.map_abelian_variety_points f).π (∏ c, (L.map_abelian_variety_points f).num c ^ (γ c : ℕ))).comp
        (C (L.map_abelian_variety_points f).ρ * X + C (L.map_abelian_variety_points f).b) := by
  refine ⟨by simp only [Polynomial.map_mul, Polynomial.map_pow, AdjoinedPolynomialFamily.map_abelian_variety_points, FiberLineRelation.map_abelian_variety_points], ?_⟩
  have hP : (∏ c, (L.map_abelian_variety_points f).num c ^ (γ c : ℕ)) = (∏ c, L.num c ^ (γ c : ℕ)).map (mapRingHom f) := by
    simp only [Polynomial.map_prod, Polynomial.map_pow, FiberLineRelation.map_abelian_variety_points]
  rw [hP, show (L.map_abelian_variety_points f).G = L.G.map (mapRingHom f) from rfl, show (L.map_abelian_variety_points f).π = L.π.map f from rfl,
    map_adjoin_polynomial f hm hL.generator_polynomial_condition.monic_of_monic_specializations hL.projection_polynomial_condition, Polynomial.map_comp]
  simp [FiberLineRelation.map_abelian_variety_points]

variable [Fintype κ]

theorem AdjoinedPolynomialFamily.MonicRelationCertificate.map (hm : 0 < m) (hL : L.PolynomialUnitConditions n m) (h : t.MonicRelationCertificate L n m) (f : R →+* S) :
    (t.map_abelian_variety_points f).MonicRelationCertificate (L.map_abelian_variety_points f) n m := by
  refine ⟨fun c => (h.monic c).map (mapRingHom f), fun c => ?_, fun γ => ?_⟩
  · rw [← map_weighted_polynomial_sum]
    exact Polynomial.map_dvd _ (h.eqn c)
  · obtain ⟨h1, h2⟩ := weighted_coordinate_map hm hL t f γ
    rw [← h1, ← h2, h.trace γ]

theorem AdjoinedPolynomialFamily.MonicRelationCertificate.monic_relation_from_pointwise_bounds {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : ring_hom_family_condition f) (hm : 0 < m) (hL : L.PolynomialUnitConditions n m)
    (h : ∀ o, (t.map_abelian_variety_points (f o)).MonicRelationCertificate (L.map_abelian_variety_points (f o)) n m) : t.MonicRelationCertificate L n m := by
  refine ⟨fun c => hf.polynomial.projective_coordinate_polynomial_bound fun o => (h o).monic c, fun c => ?_, fun γ => ?_⟩
  · refine hf.polynomial.galois_prime_set_estimate hL.generator_polynomial_condition.monic_of_monic_specializations fun o => ?_
    rw [map_weighted_polynomial_sum]
    exact (h o).eqn c
  · refine hf.polynomial.eq fun o => ?_
    obtain ⟨h1, h2⟩ := weighted_coordinate_map hm hL t (f o) γ
    simp only [coe_mapRingHom]
    rw [h1, h2]
    exact (h o).trace γ

end w_arith.scalar_extension_condition_1
