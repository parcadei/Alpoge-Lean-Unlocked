module
public import P.ExistsBoundedProjectiveScaling_M83858
public import P.ExistsMultipleOfEigenvalueMem_M18644

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open ExtendedRiemannHypothesis_1.PrimeMeasureTheory

open Classical in
def projective_residues_1 (p : ℕ) : Finset (OnePoint (ZMod p)) := Finset.univ.image fun v : Fin 3 => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (faithful_killing_representation v)

open Classical in
def projective_residue_class (p : ℕ) (x : OnePoint (ZMod p)) : Fin 3 :=
  if x = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (faithful_killing_representation 0) then 0 else if x = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (faithful_killing_representation 1) then 1 else 2

end ExtendedRiemannHypothesis_1.Filter
