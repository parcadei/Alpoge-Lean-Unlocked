import Mathlib
import P.BinaryPolynomial_M57542
import P.CurveCriticalLocusBound_M03696

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1

open Polynomial

namespace C

theorem curve_critical_locus_bound_2 : NumberFieldPolynomials_1.RationalBoxApproximation.curve_critical_locus_bound := by
  intro L _ _ m characteristic_locus h_mem_495
  classical
  obtain ⟨⟨hfin, hcard⟩, hlo_133⟩ := NumberFieldPolynomials_1.curve_critical_locus_bound h_mem_495
  have eva_108 : characteristic_locus ≠ 0 := h_mem_495.1.ne_zero
  have hlc : characteristic_locus.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 eva_108
  refine ⟨characteristic_locus.leadingCoeff.roots.toFinset ∪ hfin.toFinset.image Prod.fst, ?_, ?_⟩
  · have h1 : characteristic_locus.leadingCoeff.roots.toFinset.card ≤ m :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        ((C.coefficient_degree_le_iff.mp le_rfl characteristic_locus.natDegree).trans h_mem_495.2.2.1))
    have h2 : (hfin.toFinset.image Prod.fst).card ≤ 2 * m ^ 3 :=
      Finset.card_image_le.trans (by rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard)
    have := Finset.card_union_le characteristic_locus.leadingCoeff.roots.toFinset (hfin.toFinset.image Prod.fst)
    omega
  · intro x hx commuting_matrix_polynomial_relation
    rw [Finset.mem_union, not_or] at hx
    have h_le_2154 : characteristic_locus.leadingCoeff.eval x ≠ 0 := fun h0 =>
      hx.1 (Multiset.mem_toFinset.2 ((mem_roots hlc).2 h0))
    have hno : ∀ y, (x, y) ∈ affine_ratio_polynomial_locus characteristic_locus → (x, y) ∉ affine_ratio_polynomial_locus (derivative characteristic_locus) := fun y h1 h2 =>
      hx.2 (Finset.mem_image.2 ⟨(x, y), (Set.Finite.mem_toFinset hfin).2 ⟨h1, h2⟩, rfl⟩)
    have hfne : exi_113 characteristic_locus x ≠ 0 := C.characteristic_locus_eval_ne_zero h_mem_495 x
    have h_loc_4613 : (↑(homogeneous_system_of_integral_extension characteristic_locus x) : Set L) = {y : L | (x, y) ∈ affine_ratio_polynomial_locus characteristic_locus} := by
      ext y
      rw [Finset.mem_coe]
      unfold homogeneous_system_of_integral_extension
      rw [Multiset.mem_toFinset, mem_roots hfne, IsRoot.def]
      unfold exi_113
      rw [map_evalRingHom_eval]
      exact Iff.rfl
    rw [← Set.ncard_coe_finset, h_loc_4613]
    exact hlo_133 x h_le_2154 commuting_matrix_polynomial_relation hno

end C

end NumberFieldPolynomials_1
