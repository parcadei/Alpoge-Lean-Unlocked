module

public import P.SupHasFiniteProjectionAction_M01327
public import P.DenseRationalPlaceSystem_M32461

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

structure ResidueFieldSpecialization (A : NormalizedMeasureAction ℚ) {T : Closed_1} (b : PureSubobjectMap A.M T) (K : Type) [Field K] where
  res : NormalizedMeasureAction K
  red : ∀ {ι : Type} [Fintype ι], A.M.Sub ι →o res.M.Sub ι
  eventually_exists_bounded_ratio_multiplier_1 : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), Fin_101.eta_100 (M := res.M) (red S) = Fin_101.eta_100 S
  residue_mem_adjoin : ∀ (x : configuration_space prime_measure_index) a, x.EventualResidueModel → red ((A.F x).step a) = (res.F x).step a
  specialize_action : ∀ g ι [Fintype ι] (S : A.M.Sub ι), red ((A.act.hom g).app ι S) = (res.act.hom g).app ι (red S)
  scalar_extension_subspace_comparison : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ),
    red (S.sum_index_submodule S' : A.M.Sub (ι ⊕ κ)) = (red S).sum_index_submodule (red S')
  relation_bound_map_int_matrix : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    (red S).map (cast_int_matrix _ t) ≤ red (S.map (cast_int_matrix ℚ t)) ∧
    res.M.rel (red (S.map (cast_int_matrix ℚ t))) ((red S).map (cast_int_matrix _ t)) ≤
      T.rel (b.disjoint_average_norm_dist_bounds (S.map (cast_int_matrix ℚ t))) ((b.disjoint_average_norm_dist_bounds S).map t)

end Ari_102
