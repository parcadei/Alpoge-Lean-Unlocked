module
public import P.DedekindDomainExtensionCondition_M78959

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.FixedPairDecomposition
open Polynomial

namespace bivariate_irreducibility_criterion

theorem is_unit_of_map_is_unit {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] (f : R →+* S)
    (hf : Function.Injective f) (hu : ∀ r, IsUnit (f r) → IsUnit r) (p : R[X]) (h : IsUnit (p.map f)) :
    IsUnit p := by
  obtain ⟨s, hs, hps⟩ := Polynomial.isUnit_iff.mp h
  have exists_weighted_homogeneous_monic_relation : p.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective hf p, ← hps, natDegree_C]
  rw [eq_C_of_natDegree_eq_zero exists_weighted_homogeneous_monic_relation, isUnit_C]
  apply hu
  have hcoeff := congrArg (coeff · 0) hps
  simp only [coeff_C_zero, coeff_map] at hcoeff
  rwa [← hcoeff]

theorem is_unit_of_rat_cast_complex (r : ℚ) (h : IsUnit (algebraMap ℚ ℂ r)) : IsUnit r :=
  isUnit_iff_ne_zero.mpr fun h0 => by simp [h0] at h

theorem is_local_hom_nested_poly_map : IsLocalHom (mapRingHom (mapRingHom (algebraMap ℚ ℂ))) where
  map_nonunit p h := is_unit_of_map_is_unit _ (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective)
    (is_unit_of_map_is_unit _ (algebraMap ℚ ℂ).injective is_unit_of_rat_cast_complex) p h

end bivariate_irreducibility_criterion

theorem bivariate_irreducibility : bivariate_irreducibility_criterion := fun G hG => by
  have := bivariate_irreducibility_criterion.is_local_hom_nested_poly_map
  exact Irreducible.of_map (f := mapRingHom (mapRingHom (algebraMap ℚ ℂ))) hG

end w_arith.PolynomialMeasure_10.FixedPairDecomposition
