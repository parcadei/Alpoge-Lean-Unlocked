import P.ExistsIterateCloseToConstant_M94610
set_option autoImplicit false

namespace SmoothHypersurfaces_1.centralizes_rational_vector
open MvPolynomial
variable {ι S : Type} [Fintype ι] [NormedAddCommGroup S] [InnerProductSpace ℂ S] {X X' Y Y' : Module.End ℂ S}
theorem prime_level_subgroup_1.pol_100 {e e' a a' : ι → Module.End ℂ S} (he : ∀ i, SplitLieQuotient (e i) (e' i)) (ha : ∀ i, SplitLieQuotient (a i) (a' i)) (c : ∀ i, Commute (e' i) (a' i)) :
    SplitLieQuotient (∑ i, e i * a i) (∑ i, e' i * a' i) := fun u v => by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(c i).eq, Module.End.mul_apply, Module.End.mul_apply, he i, ha i]
theorem prime_level_subgroup_1.add (h : SplitLieQuotient X X') (h' : SplitLieQuotient Y Y') : SplitLieQuotient (X + Y) (X' + Y') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, h u v, h' u v]
theorem prime_level_subgroup_1.fg_adjoin_and_is_transcendence_basis (h : SplitLieQuotient X X') (h' : SplitLieQuotient Y Y') : SplitLieQuotient (X - Y) (X' - Y') := fun u v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, h u v, h' u v]

theorem analytic_measure_of_radial_contraction : EquivariantRadialContraction → paired_operator_anticommutator_identity → analytic_measure_condition_2 := by
  intro l _ n S _ _ M F
  have l := l n S M
  obtain ⟨⟨a1, a2⟩, ⟨evr_100, blm_100, def_100, par_102⟩, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := projective_image_homogenization_principle.all (projective_image_homogenization_principle.partial_derivative_relations l F) (D := M.D F) (D' := M.D' F) (P := M.P F) (P' := M.P' F) rfl rfl rfl rfl rfl
  exact ⟨prime_level_subgroup_1.fg_adjoin_and_is_transcendence_basis (prime_level_subgroup_1.pol_100 (fun i => M.operator_relations_of_anticommutation.adj (.inl i)) (fun i => M.map_mem_of_mem_adjoin_1 (pderiv i F)) fun i => (l.em _ _).2.2.2)
      (prime_level_subgroup_1.pol_100 (fun i => M.operator_relations_of_anticommutation.adj (.inr i)) (fun i => (l.split_lie_quotient_1 i).symm) fun i => (l.f670928 _ _).2.2.1), evr_100,
    prime_level_subgroup_1.add (prime_level_subgroup_1.pol_100 (fun i => M.operator_relations_of_anticommutation.adj (.inl i)) l.split_lie_quotient_1 fun i => (l.f670928 _ _).2.2.2)
      (prime_level_subgroup_1.pol_100 (fun i => M.operator_relations_of_anticommutation.adj (.inr i)) (fun i => (M.map_mem_of_mem_adjoin_1 (pderiv i F)).symm) fun i => (l.em _ _).2.2.1), blm_100, def_100, par_102, c1, c2, (add_comm _ _).trans curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, a2.trans a1.symm⟩
end SmoothHypersurfaces_1.centralizes_rational_vector
