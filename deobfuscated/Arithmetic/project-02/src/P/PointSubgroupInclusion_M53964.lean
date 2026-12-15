module
public import P.OneMatrixAction_M60378

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_bound_8
open Pointwise

theorem point_subgroup_inclusion (S : SmoothHomogeneousPresentation) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {P : S.G.FieldValuedPoint K} {H : AddSubgroup (S.G.FieldValuedPoint S.E)} (hH : H ≤ S.point_subgroup P)
    (height_ratio_le : add_subgroup_condition H) {R : ℕ} (hR : R ≠ 0) : H ≤ S.point_subgroup (R • P) := by
  obtain ⟨K₀, P₀, hgen, rfl⟩ := S.exists_field_of_definition P
  intro s hs
  obtain ⟨s', h_arg_11148, rfl⟩ := height_ratio_le R hR s hs
  have h_mem_1560 : s' ∈ S.point_subgroup P₀ := by
    have h := hH h_arg_11148
    rwa [SmoothHomogeneousPresentation.point_subgroup, S.witt_polynomials_map_invariant] at h
  obtain ⟨τ, hτ⟩ := SmoothHomogeneousPresentation.projective_polynomial_condition.exists_translation_action S hgen
  have key : S.G.map S.homogeneous ((τ (.ofAdd ⟨s', h_mem_1560⟩) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (R • P₀) =
      R • P₀ + S.const K₀ (R • s') := by
    rw [map_nsmul, hτ, nsmul_add, map_nsmul]
  rw [SmoothHomogeneousPresentation.point_subgroup, AddAction.mem_stabilizer_iff, ← map_nsmul, S.witt_polynomials_map_invariant,
    ← SmoothHomogeneousPresentation.IntermediateNumberFields_2.witt_polynomials_add_const, ← key, S.witt_polynomials_map_invariant]

end Corollaries_1.LogCotangent_1.number_field_valuation_bound_8
