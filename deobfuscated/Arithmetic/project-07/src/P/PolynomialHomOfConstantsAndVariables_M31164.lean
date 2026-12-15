module
public import P.DedekindDomainExtensionCondition_M78959

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.FixedPairDecomposition
open Polynomial

namespace absolute_irreducibility_shift_condition

def singular_cubic_translation_equiv {R : Type*} [CommRing R] (a b : R) : R[X][X] ≃+* R[X][X] :=
  (mapEquiv (algEquivAevalXAddC a).toRingEquiv).trans (algEquivAevalXAddC (C b)).toRingEquiv

theorem shift_eq_map_comp {R : Type*} [CommRing R] (a b : R) (G : R[X][X]) :
    singular_cubic_translation_equiv a b G = (G.map (compRingHom (X + C a))).comp (X + C (C b)) := by
  have h : ((algEquivAevalXAddC a).toRingEquiv : R[X] →+* R[X]) = compRingHom (X + C a) := by
    refine RingHom.ext fun p => ?_
    simp [algEquivAevalXAddC_apply, comp_eq_aeval]
  simp [singular_cubic_translation_equiv, mapEquiv_apply, h, algEquivAevalXAddC_apply, comp_eq_aeval]

theorem map_comp_translation (a : ℚ) :
    (mapRingHom (algebraMap ℚ ℂ)).comp (compRingHom (X + C a)) =
      (compRingHom (X + C (algebraMap ℚ ℂ a))).comp (mapRingHom (algebraMap ℚ ℂ)) := by
  refine RingHom.ext fun p => ?_
  simp [map_comp]

theorem polynomial_hom_of_constants_and_variables (G : ℚ[X][X]) (a b : ℚ) :
    (shift G a b).map (mapRingHom (algebraMap ℚ ℂ)) =
      singular_cubic_translation_equiv (algebraMap ℚ ℂ a) (algebraMap ℚ ℂ b) (G.map (mapRingHom (algebraMap ℚ ℂ))) := by
  rw [shift_eq_map_comp, shift, map_comp, map_map, map_comp_translation, ← map_map]
  simp

end absolute_irreducibility_shift_condition

open absolute_irreducibility_shift_condition in
theorem polynomial_matrix_estimate_1 : absolute_irreducibility_shift_condition := by
  intro G a b hG
  unfold rational_bivariate_condition at hG ⊢
  rw [polynomial_hom_of_constants_and_variables]
  exact (MulEquiv.irreducible_iff (singular_cubic_translation_equiv (algebraMap ℚ ℂ a) (algebraMap ℚ ℂ b))).2 hG

end w_arith.PolynomialMeasure_10.FixedPairDecomposition
