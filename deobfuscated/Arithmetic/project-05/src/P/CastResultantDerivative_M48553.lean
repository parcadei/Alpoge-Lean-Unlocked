module
public import P.FiniteEvaluationCondition_M00949

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
open Polynomial

namespace resultant_derivative_bezout

theorem cast_resultant_derivative (f : ℤ[X]) :
    Int.castRingHom ℚ (f.resultant (derivative f) f.natDegree (f.natDegree - 1)) =
      (f.map (Int.castRingHom ℚ)).resultant (derivative (f.map (Int.castRingHom ℚ))) := by
  have exists_weighted_homogeneous_monic_relation : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) f
  rw [← resultant_map_map, ← derivative_map, natDegree_derivative, exists_weighted_homogeneous_monic_relation]

theorem resultant_derivative_ne_zero_of_separable (f : ℤ[X]) (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    f.resultant (derivative f) f.natDegree (f.natDegree - 1) ≠ 0 := by
  intro h
  have h' := cast_resultant_derivative f
  rw [h, map_zero] at h'
  exact resultant_ne_zero _ _ hsep h'.symm

end resultant_derivative_bezout

open resultant_derivative_bezout in
theorem bezout_resultant_derivative : resultant_derivative_bezout := by
  intro f hsep exists_weighted_homogeneous_monic_relation
  refine ⟨resultant_derivative_ne_zero_of_separable f hsep, ?_⟩
  obtain ⟨p, q, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant (m := f.natDegree) (n := f.natDegree - 1) f
    (derivative f) le_rfl (natDegree_derivative_le f) (Or.inl (by omega))
  exact ⟨p, q, by rw [mul_comm p, mul_comm q, h]⟩

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
