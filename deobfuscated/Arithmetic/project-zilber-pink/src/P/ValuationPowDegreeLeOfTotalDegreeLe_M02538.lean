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

private theorem map_algebra_map_cast_int_matrix {ι κ : Type} (t : Matrix κ ι ℤ) : (cast_int_matrix K t).map (algebraMap K K') = cast_int_matrix K' t :=
  Matrix.ext fun i j => map_intCast (algebraMap K K') (t i j)

namespace Fin_101.BaseChange
variable {M : Fin_101.{0} K} {N : Fin_101.{0} K'} (B : Fin_101.BaseChange M N) {ι : Type} [Fintype ι]

private theorem rel_app_app (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  refine (ENNReal.toReal_eq_toReal_iff' (Fin_101.rel_ne_top_of_generic_fiberwise _ _) (Fin_101.rel_ne_top_of_generic_fiberwise _ _)).1 ?_
  rw [Fin_101.rel_to_real_eq_sub, Fin_101.rel_to_real_eq_sub]
  show val (B.app ι S) - val (B.app ι S ⊓ B.app ι S') = val S - val (S ⊓ S')
  rw [← InfHomClass.map_inf]
  exact congrArg₂ (· - ·) (B.app_preserves_bound ι S) (B.app_preserves_bound ι _)

end Fin_101.BaseChange

variable [Algebra.IsAlgebraic K K']

private theorem equivariant_rank_preserving_base_change (A : NormalizedMeasureAction K) {N : Fin_101.{0} K'} (B : Fin_101.BaseChange A.M N)
    {b : Fin_101.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.EquivariantRankPreservingMap N ⟨B.app Unit, OrderHomClass.mono _⟩ b where
  eta_100 := B.app_preserves_bound Unit
  top := TopHomClass.map_top (B.app Unit)
  act := hb
  pair := fun _ _ _ _ _ _ =>
    (congrArg val (InfHomClass.map_inf (B.app Unit) _ _)).symm.trans (B.app_preserves_bound Unit _)
  power := by
    intro m c ρ κ _ _ v x a hx
    exact B.congr (fun i => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (configuration_space.combine_configurations (List.ofFn (x i)))).step (a i))
      (fun t a' => A.power c t (fun j => x (a' j)) (fun j => a (a' j)) fun j => hx (a' j)) v id

theorem ResidueFieldSpecialization.formally_etale_derivation_extension {A : NormalizedMeasureAction ℚ} {T : Closed_1} {b : PureSubobjectMap A.M T} (r : ResidueFieldSpecialization A b K) :
    Nonempty (ResidueFieldSpecialization A b K') := by
  obtain ⟨N, ⟨B⟩⟩ := Fin_101.exists_finite_rank_base_change (K' := K') r.res.M
  obtain ⟨b', hb'⟩ := B.base_preserving_action_on_lattice ⟨r.res.act, r.res.ratio_multiplier_eq⟩
  have h := equivariant_rank_preserving_base_change r.res B (b := b') fun g S => hb' g Unit S
  have e : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : r.res.M.Sub ι),
      (B.app ι X).map (cast_int_matrix K' t) = B.app κ (X.map (cast_int_matrix K t)) := fun t X => by
    rw [B.map_polynomial_action, map_algebra_map_cast_int_matrix]
  exact ⟨{ res := h.lifted_constraint_subspace
           red := fun {ι} _ => ⟨fun S => B.app ι (r.red S), fun _ _ hS => OrderHomClass.mono _ (r.red.monotone hS)⟩
           eventually_exists_bounded_ratio_multiplier_1 := fun S => (B.app_preserves_bound _ _).trans (r.eventually_exists_bounded_ratio_multiplier_1 S)
           residue_mem_adjoin := fun x a hx => (congrArg (B.app Unit) (r.residue_mem_adjoin x a hx)).trans (Mri_100.map_filtration_step
             (⟨B.app Unit, OrderHomClass.mono _⟩ : _ →o _) h.eta_100 h.top (r.res.F x) a).symm
           specialize_action := fun g ι _ S => (congrArg (B.app ι) (r.specialize_action g ι S)).trans (hb' g ι _).symm
           scalar_extension_subspace_comparison := fun S S' => (congrArg (B.app _) (r.scalar_extension_subspace_comparison S S')).trans (B.map_sum_index_submodule _ _)
           relation_bound_map_int_matrix := fun t S =>
             ⟨(e t (r.red S)).trans_le (OrderHomClass.mono _ (r.relation_bound_map_int_matrix t S).1),
              ((congrArg (N.rel (B.app _ (r.red (S.map (cast_int_matrix ℚ t))))) (e t (r.red S))).trans
                (B.rel_app_app _ _)).trans_le (r.relation_bound_map_int_matrix t S).2⟩ }⟩

end Ari_102
