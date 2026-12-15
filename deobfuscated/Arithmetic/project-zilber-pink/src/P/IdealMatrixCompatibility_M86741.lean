import P.DifferentialGeneratingSystem_M30939

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix
def ideal_matrix_compatibility : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ (P P' : WittCoordinateLift e) b x h k x' h' k' Y,
  P.a ∈ exists_subgroup_matrix_decomposition D p 3 → DifferentialWeierstrassCoordinates a P x h k → rational_matrix_point_condition P P' → DifferentialGeneratingSystem P' h' b → matrix_lift_condition a (Ideal.span {(p : e.W)}) x x' Y → valuation_transform_condition e.H ⊤ k' →
  RingBifiltration e.H e.μ k' → h' * (k' * Y).map e.W.subtype = h * k.map e.W.subtype →
  ∃ Q, Eq P' Q ∧ Q.a ∈ exists_subgroup_matrix_decomposition D p 3 ∧ matrix_congruent_at_level (3 * M ^ 2) P.a Q.a ∧ DifferentialWeierstrassCoordinates a Q x' h' k'

end finite_scale_index.RankedValueSpace
