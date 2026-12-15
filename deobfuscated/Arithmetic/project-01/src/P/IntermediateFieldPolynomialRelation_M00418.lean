import P.CoprimeProductDvdExponentBound_M51435
import P.NotAlgebraicIndependentOfCommonFactor_M16367
import P.SectionValueSpecMapComp_M25626
import P.BihomogeneousRenameInl_M43236
import P.CrossRatioCriterionOfContradiction_M06570
import P.PolynomialRelationOfRationality_M12546
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.admissible_local_sections
open MvPolynomial IntermediateField E291425
open ValuedFieldExtensions_6 (exists_intermediate_field_with_indep_generators)
variable {κ : Type} [Field κ]

theorem intermediate_field_polynomial_relation_4 : polynomial_field_dependence_condition := fun eventually_distance_bound_of_rationality pair_property_of_singleton κ _ _ _ f d2 T O E cont_diff_at_smul_fderiv_apply hE even_coordinate_form valuation_eq_uniformizer_pow_2 hT => by
  classical
  have cp : ∀ i j, i ≠ j → IsRelPrime ((f.pow i).pull E) ((f.pow j).pull E) := fun i j ne => by
    wlog l : i < j generalizing i j
    · exact (this j i ne.symm (by omega)).symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
    rw [add_assoc, pull_pow_add_1]
    exact (eventually_distance_bound_of_rationality.1 κ 2 _).2 _ _ (hE.irreducible.isRelPrime_iff_not_dvd.2 fun h => valuation_eq_uniformizer_pow_2 ⟨even_coordinate_form, fun E' _ d =>
      ⟨E, 0, ⟨hE, even_coordinate_form, k + 1, k.succ_pos, h⟩, by rwa [DifferentialLieComparison.pow_zero_eq_valuation_unit, DifferentialLieComparison.pull_identity]⟩⟩)
  obtain ⟨H, hH⟩ : ∃ H, H = fun i : Fin 4 => (f.pow i).pull E ^ f.d ^ (3 - i : ℕ) := ⟨_, rfl⟩
  have H0 : ∀ i, H i ≠ 0 := fun i => hH ▸ pow_ne_zero _ ((f.pow i).singular_etale_pull_degree even_coordinate_form).1.1
  have H1 : ∀ i j, i ≠ j → IsRelPrime (H i) (H j) := fun i j ne => hH ▸ (cp i j (Fin.val_ne_of_ne ne)).pow
  have H2 : ∀ i, ¬ IsUnit (H i) := fun i u => by
    have := (isUnit_iff_totalDegree_of_isReduced.1 ((isUnit_pow_iff (pow_pos f.d_pos _).ne').1 (hH ▸ u :))).2
    rw [((f.pow i).singular_etale_pull_degree even_coordinate_form).2, mul_eq_zero, or_iff_right (f.pow i).d_pos.ne', totalDegree_eq_zero_iff_eq_C] at this
    exact hE.not_unit (this ▸ (Ne.isUnit fun z => hE.ne_zero (this.trans (by simp [z]))).map C)
  have hh : ∀ i, (H i).IsHomogeneous (f.d ^ 3 * E.totalDegree) := fun i => by
    have := ((f.pow i).is_homogeneous_pull even_coordinate_form.2).pow (f.d ^ (3 - i : ℕ))
    rwa [f.iterate_degree, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ i.2), ← congrFun hH i] at this
  have hG : ∀ i, H i ∣ (∏ i ∈ Finset.range 4, (f.pow i).pull E) ^ f.d ^ 3 := fun i => by
    rw [congrFun hH i]
    exact (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun i => (f.pow i).pull E) (Finset.mem_range.2 i.2)) _).trans
      (pow_dvd_pow _ (Nat.pow_le_pow_right f.d_pos (Nat.sub_le _ _)))
  obtain ⟨m, A, B, hA, hB, constantZero_1, quotient_valuation_subring, nonarchimedean_sum_le_one_mul⟩ := coprime_divisors_degree_bound cont_diff_at_smul_fderiv_apply hh H0 H1 H2 hG fun A n h => hT A (f.d ^ 3 * n) 4 (by rwa [pow_mul])
  have inj := IsFractionRing.injective (GeneratedDegreeBound κ 2) (DifferentialGeneratingSystem κ)
  have local_condition_of_not_dvd : Transcendental κ (exists_fraction_of_adjoin_eq A B) := fun h => by
    obtain ⟨a, z⟩ := normalized_inverse_modular_branch_1 h
    refine nonarchimedean_sum_le_one_mul a (inj ?_)
    rw [map_mul]
    exact ((eq_div_iff ((map_ne_zero_iff _ inj).2 constantZero_1)).1 ((IsScalarTower.algebraMap_apply κ (GeneratedDegreeBound κ 2) (DifferentialGeneratingSystem κ) a).symm.trans z)).symm
  have projection_relations_vanish : local_pair_relation κ ≤ adjoin κ (exists_intermediate_field_with_indep_generators fun i : Fin (2 + 1) => algebraMap (GeneratedDegreeBound κ 2) (DifferentialGeneratingSystem κ) (X i)) :=
    adjoin.mono κ _ _ fun a ⟨i, h⟩ => ⟨i.1, i.2, h.symm⟩
  exact polynomial_relation_of_rationality (AlgebraicClosure (DifferentialGeneratingSystem κ)) eventually_distance_bound_of_rationality pair_property_of_singleton d2 hA hB local_condition_of_not_dvd (section_value_spec_map_comp (IsScalarTower.toAlgHom κ (DifferentialGeneratingSystem κ) (AlgebraicClosure (DifferentialGeneratingSystem κ)))
    (transcendence_of_valuation_pair cont_diff_at_smul_fderiv_apply.lt cont_diff_at_smul_fderiv_apply.vanishing_of_monomial_relations (fun a m => not_algebraic_independent_frame_triple _ a fun i => projection_relations_vanish (m i)) quotient_valuation_subring (cont_diff_at_smul_fderiv_apply.pull _ _ quotient_valuation_subring) local_condition_of_not_dvd))

theorem cross_ratio_field_criterion : analytic_extension_of_field_generators := cross_ratio_criterion_of_contradiction false_of_generating_weights

end AlgebraicCoordinates_1.admissible_local_sections
