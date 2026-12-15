import P.FiniteRelationWitnesses_M18392
import P.EventuallyAndOfFieldExtensions_M32523

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix
open finite_scale_index PeriodDomainRepresentation is_admissible_matrix

theorem algebraic_independence_of_dense_image : correspondence_growth_of_chart_regularity := by
  intro co exists_invariant_of_bounded_degree wz ar em local_congruence_of_intertwining _ _ permuted_coordinate_valuation_gap S sp definable_formula_forall_of_reindex g
  refine ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (wz S g) (ar S g)) (em S g)) (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (local_congruence_of_intertwining g) (permuted_coordinate_valuation_gap g)) (ThresholdIndexedPath.eve_100 (sp g) (definable_formula_forall_of_reindex g)))) ?_
  rintro M M0 ⟨⟨⟨wz, ar⟩, em⟩, ⟨local_congruence_of_intertwining, permuted_coordinate_valuation_gap⟩, sp, definable_formula_forall_of_reindex⟩ r 𝔲 𝒟 h3 B
  have f : ∀ a : FiniteRelationWitnesses g M, Nonempty (IsQuasiperiodicLift S a) := fun a => by
    have b := ((S.C a.B.D).base M M0 h3).1
    obtain ⟨𝒯, m⟩ := (local_congruence_of_intertwining a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b).1
    obtain ⟨ζ, z, s⟩ := sp a.r a.𝔲 a.𝒟 h3 a.B
    exact ⟨⟨𝒯, ζ, m, s, z, permuted_coordinate_valuation_gap a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b, definable_formula_forall_of_reindex a.r a.𝔲 a.𝒟 h3 a.B⟩⟩
  exact exists_invariant_of_bounded_degree _ (fun a => (f a).some.map_aeval_eq_zero_of_ker_le) ⟨r, 𝔲, 𝒟, B⟩ (co _ _ fun a => ⟨wz h3 _ a, ar h3 _ a⟩) (em h3 _ _)
end ArithmeticMatrix
