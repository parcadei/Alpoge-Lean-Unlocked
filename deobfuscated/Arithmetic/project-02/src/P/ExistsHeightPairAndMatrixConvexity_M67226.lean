module
public import P.PoleBoundData_M68380
public import P.ExistsHeightPairMatrixConvexity_M98187

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights

theorem exists_height_pair_and_matrix_convexity : pole_bound_height_hypothesis := fun P m k N f hf =>
  pole_bound_height_hypothesis.exists_height_pair_matrix_convexity P m k N f hf

end w_arith.NumberFieldProjectiveHeights
