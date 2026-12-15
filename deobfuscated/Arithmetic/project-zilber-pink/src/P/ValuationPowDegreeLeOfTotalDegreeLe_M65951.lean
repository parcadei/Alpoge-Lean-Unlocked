module

public import P.ExistsAlgClosedValuationExtension_M27266
public import P.MatrixRankMeasureBound_M83735
import P.SupHasFiniteProjectionAction_M01327
import P.GaloisFamilyEstimate_M09177
import P.DistLeOfRareResidueError_M50916

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

section h_arg_1346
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


end h_arg_1346

theorem ResidueFieldSpecialization.exists_matrix_rank_model (P : Nat.Primes) [Fact P.1.Prime] {A : NormalizedMeasureAction ℚ} {T : Closed_1} {b : PureSubobjectMap A.M T}
    (r : ResidueFieldSpecialization A b (ZMod P.1)) : ∃ r' : ResidueFieldSpecialization A b (prime_field_alg_closure P), ∀ {κ κ' : Type} [Fintype κ] [Fintype κ']
      (t : Matrix κ' κ (prime_field_alg_closure P)) (S : A.M.Sub κ),
      Fin_101.eta_100 (M := r'.res.M) ((r'.red S).map (t.map (· ^ P.1))) = Fin_101.eta_100 (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.exists_finite_rank_base_change (K' := prime_field_alg_closure P)
  obtain ⟨a, ha⟩ := B.base_preserving_action_on_lattice ⟨r.res.act, r.res.ratio_multiplier_eq⟩
  refine ⟨{ res := (r.res.equivariant_rank_of_action B fun g => ha g Unit).lifted_constraint_subspace
            red := (B.valuation_pow_degree_le_of_total_degree_le _).comp r.red
            eventually_exists_bounded_ratio_multiplier_1 := fun S => (B.app_preserves_bound _ _).trans (r.eventually_exists_bounded_ratio_multiplier_1 S)
            residue_mem_adjoin := fun x c hx => congrArg (B.app Unit) (r.residue_mem_adjoin x c hx)
            specialize_action := fun g ι _ S => (congrArg (B.app ι) (r.specialize_action g ι S)).trans (ha g ι _).symm
            scalar_extension_subspace_comparison := fun S S' => (congrArg (B.app _) (r.scalar_extension_subspace_comparison S S')).trans (B.map_sum_index_submodule _ _)
            relation_bound_map_int_matrix := fun t S => ?_ }, fun t S => B.matrix_rank_measure_bound P t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.relation_bound_map_int_matrix t S
  have e := B.map_polynomial_action (cast_int_matrix (ZMod P.1) t) (r.red S)
  rw [map_algebra_map_cast_int_matrix] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((B.rel_app_app _ _).trans_le rel)⟩

theorem Full_1.average_norm_matrix_bound (Z : Full_1) : ∃ A : DenseRationalPlaceSystem,
    (∀ ℓ : Nat.Primes, ∀ U ∈ A.arithmetic_bounds_of_common_scale, ∀ U' ∈ A.arithmetic_bounds_of_common_scale, A.disjoint_average_norm_dist_bounds ℓ (U ⊔ U') = A.disjoint_average_norm_dist_bounds ℓ U ⊔ A.disjoint_average_norm_dist_bounds ℓ U') ∧
    ∀ (P : Nat.Primes) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (prime_field_alg_closure P)) (S : A.M.Sub κ),
      Fin_101.eta_100 ((A.red P S).map (t.map (· ^ (P : ℕ)))) = Fin_101.eta_100 ((A.red P S).map t) := by
  have D : ∀ ℓ : Nat.Primes, Z.Local_1 ℓ := fun ℓ => (Z.exists_chart_denominator_outside_prime ℓ.2).some
  have ex : ∀ P : Nat.Primes, ∃ r' : ResidueFieldSpecialization Z.rational_measure_action (D P).prime_measure_data_1 (prime_field_alg_closure P), ∀ {κ κ' : Type} [Fintype κ] [Fintype κ']
      (t : Matrix κ' κ (prime_field_alg_closure P)) (S : Z.rational_measure_action.M.Sub κ),
      Fin_101.eta_100 (M := r'.res.M) ((r'.red S).map (t.map (· ^ P.1))) = Fin_101.eta_100 (M := r'.res.M) ((r'.red S).map t) :=
    fun P => haveI : Fact P.1.Prime := ⟨P.2⟩; ResidueFieldSpecialization.exists_matrix_rank_model P (D P).residue_field_specialization_mod_prime.some
  choose r hr using ex
  refine ⟨{
    toNormalizedMeasureAction := Z.rational_measure_action
    prod := Z.prod
    dense := fun ι _ S => (Z.gen ι).ge (Set.mem_univ S)
    pl := fun ℓ => (D ℓ).prime_measure_data_1.exists_alg_closed_valuation_extension Z.rep.mass
    pointwise_refl := fun _ => rfl
    exists_monic_annihilator_of_commute := fun ℓ => (D ℓ).prime_condition_of_integral_family ℓ.2
    disjoint_average_norm_dist_bounds := fun ℓ => (D ℓ).prime_measure_data_1.disjoint_average_norm_dist_bounds
    pointwise_eq := fun _ _ => rfl
    prime_congruence_1 := fun ℓ => (D ℓ).prime_measure_data_1.pure
    prime_comparison_eq := fun ℓ => (D ℓ).prime_measure_data_1.sum_index_submodule
    local_lattice_map_eq_inf := fun ℓ => (D ℓ).prime_measure_data_1.comap
    local_subspace_map := fun ℓ => (D ℓ).prime_measure_data_1.map
    exists_universal_polynomial_system := fun ℓ => (D ℓ).act
    finite_set_identity_at_prime := fun ℓ g _ _ S => (D ℓ).average_equivariant ℓ.2 g S
    exists_prime_matrix := Z.arithmetic_bounds_generated_family D
    res := fun P => (r P).res
    red := fun P => (r P).red
    eventually_exists_bounded_ratio_multiplier_1 := fun P => (r P).eventually_exists_bounded_ratio_multiplier_1
    residue_mem_adjoin := fun P => (r P).residue_mem_adjoin
    specialize_action := fun P => (r P).specialize_action
    scalar_extension_subspace_comparison := fun P => (r P).scalar_extension_subspace_comparison
    relation_bound_map_int_matrix := fun P => (r P).relation_bound_map_int_matrix }, ?_, fun P _ _ _ _ t S => hr P t S⟩
  rintro ℓ U ⟨x, a, hx, rfl⟩ U' ⟨x', a', hx', rfl⟩
  exact Full_1.Local_1.step_bound_le_sup ℓ.2 (D ℓ) hx hx' a a'

end Ari_102
