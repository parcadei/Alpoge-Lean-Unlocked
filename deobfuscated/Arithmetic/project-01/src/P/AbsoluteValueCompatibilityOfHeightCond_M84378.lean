import P.UniformHypersurfaceHypotheses_M11232
import P.AlgebraicIndependentOfAdjoinEqTop_M75009
set_option autoImplicit false

namespace ProjectiveVarieties_1.K
open Set IntermediateField IntermediateFieldPolynomialRing_1

theorem absolute_value_compatibility_of_height_condition : UniformHypersurfaceHypotheses → absolute_value_valuation_compatibility_1 := fun o k E _ _ _ _ n r z D η f l _ h => by
  have := fg_top_iff.1 f.fg
  have : CharZero (algebraic_relation_of_cofinite_specializations η) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have d := fun S y => ((o.smooth_hypersurface_condition_1 (algebraic_relation_of_cofinite_specializations η) E).1 S y).1
  obtain ⟨y, t⟩ := is_transcendence_basis_sum_elim η f.tb l (fun g => (h g).elim fun P u => flat η u.1 u.2) d
  obtain ⟨D', u, -⟩ := (o.exists_homogeneous_of_bounded_polynomial (algebraic_relation_of_cofinite_specializations η) E (fg_top_iff.2 (.of_comp k _ E)) (Fin r) y t).1
  exact ⟨algebraic_relation_of_cofinite_specializations η, y, D', fun _ m => m, fg_top_iff.2 (fg_adjoin_and_is_transcendence_basis _ f.tb), fun a m => mem_bot.2 ⟨⟨a, fun i => d ∅ a (m.tower_top _) (bounded_polynomial_projection η i) fun _ => False.elim⟩, rfl⟩, u⟩

end ProjectiveVarieties_1.K
