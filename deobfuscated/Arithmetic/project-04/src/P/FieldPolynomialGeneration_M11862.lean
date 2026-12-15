import P.WeightedFramePolynomials_M56032
import P.PointTransferHypotheses_M36082

open MvPolynomial

namespace w_arith.Hyperbolic_1

def field_polynomial_generation : Prop := ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ] (N : ℕ)
  (G : Set (MvPolynomial (Fin N) k)), (⊤ : IntermediateField ℚ k).FG → (∀ g ∈ G, ∃ e, g.IsHomogeneous e) →
  NoEntireCurve_1 {y : Space_1 N | y ≠ 0 ∧ ∀ g ∈ G, aeval y g = 0} →
  ∀ (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F],
    {x : Projectivization F (Fin N → F) | ∀ g ∈ G, aeval x.rep g = 0}.Finite

def finite_projective_locus_over_finite_extensions : Prop := ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ] (N : ℕ)
  (G H : Set (MvPolynomial (Fin N) k)), (⊤ : IntermediateField ℚ k).FG → (∀ g ∈ G ∪ H, ∃ e, g.IsHomogeneous e) →
  height_exceptional_set_condition {y : Space_1 N | y ≠ 0 ∧ ∀ g ∈ G, aeval y g = 0} {y | ∀ h ∈ H, aeval y h = 0} →
  ∀ (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F],
    {x : Projectivization F (Fin N → F) | (∀ g ∈ G, aeval x.rep g = 0) ∧ ∃ h ∈ H, aeval x.rep h ≠ 0}.Finite

def intermediate_field_relation_condition_1 : Prop :=
  dyadic_derivation_condition.finite_generic_points_off_hypersurface → bombieri_lang_condition → bombieri_lang_reduction → field_polynomial_generation

def intermediate_field_degree_condition_25 : Prop := dyadic_derivation_condition.finite_generic_points_off_hypersurface → bombieri_lang_condition → bombieri_lang_height_bound_1 → finite_projective_locus_over_finite_extensions

end w_arith.Hyperbolic_1
