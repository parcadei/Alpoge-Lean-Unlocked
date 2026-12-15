import Mathlib
import P.NumberFieldNormBound_M08264
import P.DedekindZetaMulCorrectionEqProd_M04336
import P.FinitePlacesNeOneOnOneAddSumOrCoords_M05590
import P.EqOnPuncturedPlaneOfEqOnHalfPlane_M59122

namespace Deduction_1

namespace SchemeSetting_1

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem dirichlet_continuation_of_statement (h : Statement_3) : dirichlet_continuation_condition := by
  intro N _ χ s hs0 hs1 house_zero_2
  let K := CyclotomicField N ℚ
  have : IsCyclotomicExtension {N} ℚ K := CyclotomicField.isCyclotomicExtension N ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {N} ℚ K
  have hN : N ≠ 0 := NeZero.ne N
  obtain ⟨Z, h_diff_52, h_loc_625, h_arg_12826⟩ := h K
  have hs : s ≠ 1 := by
    intro h1
    rw [h1] at hs1
    simp at hs1
  have hF : DifferentiableOn ℂ (fun t ↦ Z t * dedekind_zeta_factor N K t) {(1 : ℂ)}ᶜ :=
    (h_diff_52.mul (differentiable_finite_euler_product (K := K) hN)).differentiableOn
  have hG : DifferentiableOn ℂ
      (fun t ↦ (t - 1) * ∏ χ' : DirichletCharacter ℂ N, χ'.LFunction t) {(1 : ℂ)}ᶜ := by
    intro t ht
    have ht' : t ≠ 1 := ht
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.mul (differentiableAt_id.sub_const 1)
    have := DifferentiableAt.fun_finsetProd (u := Finset.univ)
      (f := fun (χ' : DirichletCharacter ℂ N) t ↦ χ'.LFunction t) (x := t)
      (fun χ' _ ↦ DirichletCharacter.differentiableAt_LFunction χ' t (Or.inl ht'))
    simpa using this
  have h_loc_5482 : ∀ t : ℂ, 1 < t.re →
      Z t * dedekind_zeta_factor N K t = (t - 1) * ∏ χ' : DirichletCharacter ℂ N, χ'.LFunction t := by
    intro t ht
    rw [h_loc_625 t ht, mul_assoc, dedekind_zeta_mul_correction_eq_prod (N := N) (K := K) ht]
  have key := eq_on_punctured_plane_of_eq_on_half_plane hF hG h_loc_5482 (s := s) hs
  have height_bound_prod : ∏ χ' : DirichletCharacter ℂ N, χ'.LFunction s = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ χ) house_zero_2
  simp only [height_bound_prod, mul_zero] at key
  rcases mul_eq_zero.mp key with int_109 | hB
  · exact h_arg_12826 s hs0 int_109
  · exact absurd hB (finite_euler_product_ne_zero (K := K) hN hs0)

end SchemeSetting_1

end Deduction_1
