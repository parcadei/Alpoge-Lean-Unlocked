import P.SubspaceMultiplierBound_M70428
import P.BasePreservingActionOnLattice_M88240
import P.RelNeTopOfGenericFiberwise_M49735

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102

theorem left_mul_matrix_map_equiv {K F n : Type} [Field K] [Field F] [Algebra K F] [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F) (φ : F ≃ₐ[K] F) (x : F) :
    Algebra.leftMulMatrix (b.map φ.toLinearEquiv) (φ x) = Algebra.leftMulMatrix b x := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, ← map_mul]

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

def base_change_order_hom {M : Fin_101.{0} K} {N : Fin_101.{0} K'} (B : Fin_101.BaseChange M N) (ι : Type) [Fintype ι] :
    M.Sub ι →o N.Sub ι :=
  ⟨B.app ι, OrderHomClass.mono _⟩

theorem relation_preserved_by_equivalence {M : Fin_101.{0} K} {N : Fin_101.{0} K'} (B : Fin_101.BaseChange M N) {ι : Type} [Fintype ι]
    (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [Fin_101.rel_eq_of_real, Con_101.rel, Fin_101.val_eq_ratio_multiplier, ← InfHomClass.map_inf, B.app_preserves_bound]

variable [Algebra.IsAlgebraic K K']

theorem equivariant_rank_of_action (A : NormalizedMeasureAction K) {N : Fin_101.{0} K'} (B : Fin_101.BaseChange A.M N)
    {b : Fin_101.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.EquivariantRankPreservingMap N (base_change_order_hom B Unit) b where
  eta_100 := B.app_preserves_bound Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.app_preserves_bound Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (configuration_space.combine_configurations (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem matrix_image_rank_comparison [Fintype K] {M : Fin_101.{0} K} {N : Fin_101.{0} K'} (B : Fin_101.BaseChange M N)
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : M.Sub ι) :
    Fin_101.eta_100 (M := N) ((B.app ι S).map (t.map fun x => x ^ Fintype.card K)) = Fin_101.eta_100 (M := N) ((B.app ι S).map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := ProjectiveMatrix.exists_common_field_of_definition t (⊥ : IntermediateField K K')
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K F
  let b := Module.finBasis K F
  have hs : (s.map F.val).map (fun x => x ^ Fintype.card K) = (s.map φ).map F.val := by
    ext k i
    simp [φ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [hs]
  refine mul_left_cancel₀ (ProjectiveMatrix.basis_card_pos b).ne' ?_
  rw [B.reg F (b.map φ.toLinearEquiv) (s.map φ) S, B.reg F b s S]
  congr 2
  ext k i
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [left_mul_matrix_map_equiv]

theorem uniform_matrix_image_rank_bound [Fintype K] {A : NormalizedMeasureAction ℚ} {T : Closed_1} {b : PureSubobjectMap A.M T} (r : ResidueFieldSpecialization A b K) :
    ∃ r' : ResidueFieldSpecialization A b K', ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : A.M.Sub ι),
      Fin_101.eta_100 (M := r'.res.M) ((r'.red S).map (t.map fun x => x ^ Fintype.card K)) =
        Fin_101.eta_100 (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.exists_finite_rank_base_change (K' := K')
  obtain ⟨a, ha⟩ := B.base_preserving_action_on_lattice ⟨r.res.act, r.res.ratio_multiplier_eq⟩
  refine ⟨{ res := (equivariant_rank_of_action r.res B fun g => ha g Unit).lifted_constraint_subspace
            red := (base_change_order_hom B _).comp r.red
            eventually_exists_bounded_ratio_multiplier_1 := fun S => (B.app_preserves_bound _ _).trans (r.eventually_exists_bounded_ratio_multiplier_1 S)
            residue_mem_adjoin := fun x c hx => congrArg (B.app Unit) (r.residue_mem_adjoin x c hx)
            specialize_action := fun g ι _ S => (congrArg (B.app ι) (r.specialize_action g ι S)).trans (ha g ι _).symm
            scalar_extension_subspace_comparison := fun S S' => (congrArg (B.app _) (r.scalar_extension_subspace_comparison S S')).trans (B.map_sum_index_submodule _ _)
            relation_bound_map_int_matrix := fun t S => ?_ }, fun t S => matrix_image_rank_comparison B t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.relation_bound_map_int_matrix t S
  have e := B.map_polynomial_action (cast_int_matrix K t) (r.red S)
  rw [map_cast_int_matrix_algebra_map] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((relation_preserved_by_equivalence B _ _).trans_le rel)⟩

end w_arith.AllDegreesForm_1
