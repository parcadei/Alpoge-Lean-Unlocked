import P.EventualResidueModel_M46456
import P.CanonicalDeterminantEquations_M61107
import P.ProjectiveImageCriterion_M17294
import P.ResidueDerivationIndependentSum_M37072

namespace w_arith.G
open Ari_102 Ari_102.Pri_101 Ari_102.number_field_zeta_condition

theorem nonempty_eventual_residue_model (h : exponent_growth_condition) (R : UltrafilterScale) : Nonempty (EventualResidueModel canonical_determinant_equations R) := by
  obtain ⟨m⟩ := h
  obtain ⟨A⟩ := nonempty_dense_rational_places m
  obtain ⟨d⟩ := nonempty_subspace_degree A
  obtain ⟨C, hA⟩ := d.exists_uniform_box_bounds_1
  obtain ⟨S, -, -, hS⟩ := exists_residue_data_block_normal d hA (θ := 1 / 2) le_rfl one_half_lt_one R
  exact ⟨⟨S, hS, hS.mono fun _ hp => hp.normal⟩⟩

end w_arith.G
