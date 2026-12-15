module

public import P.ResidueFieldSpecialization_M48605
import P.GaloisFamilyEstimate_M09177

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

private theorem map_algebra_map_cast_int_matrix {ι κ : Type} (t : Matrix κ ι ℤ) : (cast_int_matrix K t).map (algebraMap K K') = cast_int_matrix K' t := by
  ext k i
  simp

namespace Fin_101.BaseChange
variable {M : Fin_101.{0} K} {N : Fin_101.{0} K'} (B : Fin_101.BaseChange M N) {ι : Type} [Fintype ι]

private def valuation_pow_degree_le_of_total_degree_le (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι := ⟨B.app ι, OrderHomClass.mono _⟩

private theorem rel_app_app (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [rel_eq_of_real, Con_101.rel, val_eq_ratio_multiplier, ← InfHomClass.map_inf, B.app_preserves_bound]
end Fin_101.BaseChange

variable [Algebra.IsAlgebraic K K']

private theorem NormalizedMeasureAction.equivariant_rank_of_action (A : NormalizedMeasureAction K) {N : Fin_101.{0} K'} (B : Fin_101.BaseChange A.M N)
    {b : Fin_101.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.EquivariantRankPreservingMap N (B.valuation_pow_degree_le_of_total_degree_le Unit) b where
  eta_100 := B.app_preserves_bound Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.app_preserves_bound Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (configuration_space.combine_configurations (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem ResidueFieldSpecialization.formally_etale_derivation_extension {A : NormalizedMeasureAction ℚ} {T : Closed_1} {b : PureSubobjectMap A.M T} (r : ResidueFieldSpecialization A b K) :
    Nonempty (ResidueFieldSpecialization A b K') := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.exists_finite_rank_base_change (K' := K')
  obtain ⟨a, ha⟩ := B.base_preserving_action_on_lattice ⟨r.res.act, r.res.ratio_multiplier_eq⟩
  refine ⟨{ res := (r.res.equivariant_rank_of_action B fun g => ha g Unit).lifted_constraint_subspace
            red := (B.valuation_pow_degree_le_of_total_degree_le _).comp r.red
            eventually_exists_bounded_ratio_multiplier_1 S := (B.app_preserves_bound _ _).trans (r.eventually_exists_bounded_ratio_multiplier_1 S)
            residue_mem_adjoin x c hx := congrArg (B.app Unit) (r.residue_mem_adjoin x c hx)
            specialize_action g ι _ S := (congrArg (B.app ι) (r.specialize_action g ι S)).trans (ha g ι _).symm
            scalar_extension_subspace_comparison S S' := (congrArg (B.app _) (r.scalar_extension_subspace_comparison S S')).trans (B.map_sum_index_submodule _ _)
            relation_bound_map_int_matrix t S := ?_ }⟩
  obtain ⟨le, rel⟩ := r.relation_bound_map_int_matrix t S
  have e := B.map_polynomial_action (cast_int_matrix K t) (r.red S)
  rw [map_algebra_map_cast_int_matrix] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((B.rel_app_app _ _).trans_le rel)⟩

end Ari_102
