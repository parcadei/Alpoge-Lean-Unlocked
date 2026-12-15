import P.FieldValuedPointCoordinateCondition_M08415
import P.FilteredNilpotentGenerators_M14463
import P.UniversalWittCoeff_M41683

noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
open Ari_102.Pri_101.PolynomialElimination_2 Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents MvPolynomial

namespace polynomial_vanishing_condition_2

private theorem map_witt_component_transform {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (hS : (p : S) = 0) (hS' : (p : S') = 0) (i : ℕ) (ξ : WittVector p S) :
    WittVector.map f (witt_component_transform p i ξ) = witt_component_transform p i (WittVector.map f ξ) := by
  ext k
  rw [WittVector.map_coeff, witt_component_transform, witt_component_transform, PolynomialIdentities_4.coeff_iterate_frobenius_1 hS,
    PolynomialIdentities_4.coeff_iterate_frobenius_1 hS', map_pow, WittVector.map_coeff]

private theorem witt_transform_cancel_shift {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    {a b e : ℕ} {ξ η : WittVector p K} (h : witt_component_transform p (a + e) ξ = witt_component_transform p (b + e) η) :
    witt_component_transform p a ξ = witt_component_transform p b η := by
  refine ((WittVector.frobenius_bijective p K).injective.iterate e) ?_
  simpa only [witt_component_transform, ← Function.iterate_add_apply, add_comm e] using h

end polynomial_vanishing_condition_2

open polynomial_vanishing_condition_2 in
theorem vanishing_of_prime_fintype (h : polynomial_atlas_condition_14) : polynomial_vanishing_condition_2 := by
  intro p _ ι _ _ dep c K _ _ _ A _ _ F D n hB hc y x hxy
  rw [exists_galois_equivariant_injection, map_prod, encard_bounded_polynomial_pairs_le, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hj : β.1.2 < dep β.1.1 := β.2
  have e : β.1.2 - (β.1.2 + 1 - 1 - k) = k := by omega
  rw [h p dep c A (char_cast_eq_zero K), e, witt_eval_stable_of_nilpotent hc.zero β.2 _ (hB.nil β _), WittCoordinateLift.map,
    ← map_witt_component_transform _ (CharP.cast_eq_zero K p) (char_cast_eq_zero K)]
  congr 2
  refine witt_transform_cancel_shift (e := β.1.2 - k) ?_
  rw [show dep β.1.1 - 1 - (β.1.2 + 1 - 1 - k) + (β.1.2 - k) = dep β.1.1 - 1 by omega,
    show D + k + (β.1.2 - k) = D + β.1.2 by omega]
  exact (hxy β).symm

end w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
