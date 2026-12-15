import P.NumberFieldCoordinateConditions_M62711
import P.ExistsUniformValuationBoundOfIsAlgebra_M59301
import P.IsIntegralOfMemSubalgebra_M75655
import P.MapPowAndAevalOfMapMulRight_M99448
import P.ExistsBoundedLocalIdealExpansion_M22613
set_option autoImplicit false
open MvPolynomial w_arith.IntegralPolynomialCoordinates in
theorem CanonicalHeights_1.P.exists_homogeneous_decomposition_2 (canonical_height_bound : CanonicalHeights_1.uniform_height_difference_bound) : CanonicalHeights_1.number_field_absolute_bound_4 := by
  intro ι _ R S hι hS hz
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial ι CanonicalHeights_1.Q) S).1 (IsNoetherian.noetherian _)
  choose h d e using fun i => number_field_integrality_condition_holds_4 algebraic_integrality polynomial_size_majorant CanonicalHeights_1.Q ι (Option s) (R + 1) (fun o => o.elim (X i - 1) Subtype.val) (by
      rintro (_ | P)
      · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (totalDegree_one.trans_le (by omega)))
      · obtain ⟨e, l, p⟩ := hS _ (s1 P.2)
        exact p.totalDegree_le.trans (by omega)) fun y => by_contra fun z => by
      obtain ⟨x, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := CanonicalHeights_1.Q) (K := AlgebraicClosure CanonicalHeights_1.Q)).2.comp_left y
      simp only [aeval_algebraMap_apply, map_ne_zero, not_exists, not_not] at z
      have := z none
      rw [hz x fun P a => (Submodule.span_le (p := RingHom.ker (eval x))).2 (fun Q c => z (some ⟨Q, c⟩)) (s2.le (Submodule.subset_span a))] at this
      simp at this
  refine ⟨_, (CanonicalHeights_1.P.PolynomialSupport_1.exists_exponential_counting_parameters hι (show R + 5 ≤ R + 65536 by omega)).trans (canonical_height_bound.2.2.1 0 R _ (canonical_height_bound.2.1 0 R)),
    CanonicalHeights_1.P.PolynomialSupport_1.all fun i => CanonicalHeights_1.P.PolynomialSupport_1.exists_uniform_valuation_bound_of_is_algebraic (fun P m => (hS P m).imp fun _ q => q.2) (d i none) ?_⟩
  have := e i
  rw [Fintype.sum_option] at this
  exact (sub_eq_of_eq_add' this.symm).symm.subst (motive := (· ∈ Ideal.span S)) (Ideal.sum_mem _ fun P _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (s1 P.2)))
