module

public import P.Place_M18843
public import P.LocalSubspaceMap_M12628
public import P.Core_M98024
import P.UniformTestBounds_M09174

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

abbrev prime_field_alg_closure (P : Nat.Primes) : Type := @AlgebraicClosure (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
instance (P : Nat.Primes) : Field (prime_field_alg_closure P) :=
  @AlgebraicClosure.instField (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
instance (P : Nat.Primes) : Infinite (prime_field_alg_closure P) := IsAlgClosed.instInfinite
instance (P : Nat.Primes) : CharP (prime_field_alg_closure P) P.1 :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  (inferInstance : CharP (AlgebraicClosure (ZMod P.1)) P.1)

structure DenseRationalPlaceSystem extends NormalizedMeasureAction ℚ where
  prod : configuration_measure_condition_1 configuration_space.EventualResidueModel F
  dense : ∀ ι [Fintype ι] (S : M.Sub ι), ∀ ε > 0, ∃ S', toNormalizedMeasureAction.GeneratedSublattice S' ∧ Con_101.is_term_conditional_prod S S' < ε
  pl : Nat.Primes → Place_1 (M.Sub Unit)
  pointwise_refl : ∀ ℓ, (pl ℓ).B = Set.univ
  exists_monic_annihilator_of_commute : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 →
    int_102.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ q) S
  disjoint_average_norm_dist_bounds : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.toint_102.Sub ι
  pointwise_eq : ∀ ℓ S, disjoint_average_norm_dist_bounds ℓ S = (pl ℓ).disjoint_average_norm_dist_bounds S
  prime_congruence_1 : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι),
    (pl ℓ).T.PrincipalPartBasis (disjoint_average_norm_dist_bounds ℓ S) ∧ (pl ℓ).T.exi_111 (disjoint_average_norm_dist_bounds ℓ S) = Fin_101.eta_100 S
  prime_comparison_eq : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    disjoint_average_norm_dist_bounds ℓ (S.sum_index_submodule S' : M.Sub (ι ⊕ κ)) = (disjoint_average_norm_dist_bounds ℓ S).sum_index_submodule (disjoint_average_norm_dist_bounds ℓ S')
  local_lattice_map_eq_inf : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    disjoint_average_norm_dist_bounds ℓ (S ⊓ S'.exi_108 (cast_int_matrix ℚ t)) = disjoint_average_norm_dist_bounds ℓ S ⊓ (disjoint_average_norm_dist_bounds ℓ S').exi_108 t
  local_subspace_map : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (disjoint_average_norm_dist_bounds ℓ S).map t ≤ disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix ℚ t))
  exists_universal_polynomial_system : ∀ ℓ, (pl ℓ).T.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index)
  finite_set_identity_at_prime : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι),
    (exists_universal_polynomial_system ℓ).app g (disjoint_average_norm_dist_bounds ℓ S) = disjoint_average_norm_dist_bounds ℓ ((act.hom g).app ι S)
  exists_prime_matrix : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ) (U : ρ → M.Sub Unit)
    (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ), (∀ j, U j ∈ toNormalizedMeasureAction.arithmetic_bounds_of_common_scale) → S 0 = weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U →
    (∀ i : Fin n, S (i + 1) = S i ⊔ int_102.Sub.homogeneous_gradient_estimate (fun j => (v j i : ℚ)) ⊤) → S n = ⊤ →
    ∃ w, SupportedStochasticMatrix (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => Fin_101.eta_100 (U j)) fun i : Fin n => Fin_101.eta_100 (S (i + 1)) - Fin_101.eta_100 (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (pl ℓ).T.rel (disjoint_average_norm_dist_bounds ℓ (S (i + 1)))
        (disjoint_average_norm_dist_bounds ℓ (S i) ⊔ int_102.Sub.homogeneous_gradient_estimate (fun j => v j i) (pl ℓ).T.o) ≤
      ENNReal.ofReal (int_real_matrix_pairing (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w)
  res : ∀ P : Nat.Primes, NormalizedMeasureAction (prime_field_alg_closure P)
  red : ∀ P {ι : Type} [Fintype ι], M.Sub ι →o (res P).M.Sub ι
  eventually_exists_bounded_ratio_multiplier_1 : ∀ P {ι} [Fintype ι] (S : M.Sub ι), Fin_101.eta_100 (M := (res P).M) (red P S) = Fin_101.eta_100 S
  residue_mem_adjoin : ∀ P (x : configuration_space prime_measure_index) a, x.EventualResidueModel → red P ((F x).step a) = ((res P).F x).step a
  specialize_action : ∀ P g ι [Fintype ι] (S : M.Sub ι),
    red P ((act.hom g).app ι S) = ((res P).act.hom g).app ι (red P S)
  scalar_extension_subspace_comparison : ∀ P {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red P (S.sum_index_submodule S' : M.Sub (ι ⊕ κ)) = (red P S).sum_index_submodule (red P S')
  relation_bound_map_int_matrix : ∀ P {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (red P S).map (cast_int_matrix _ t) ≤ red P (S.map (cast_int_matrix ℚ t)) ∧
    (res P).M.rel (red P (S.map (cast_int_matrix ℚ t))) ((red P S).map (cast_int_matrix _ t)) ≤
      (pl P).T.rel (disjoint_average_norm_dist_bounds P (S.map (cast_int_matrix ℚ t))) ((disjoint_average_norm_dist_bounds P S).map t)

namespace DenseRationalPlaceSystem
variable (A : DenseRationalPlaceSystem) {ι κ : Type} [Fintype ι] [Fintype κ]
def prime_subspace_weight (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix ℚ t))) ((A.disjoint_average_norm_dist_bounds ℓ S).map t)).toReal
def local_component_lifting (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_subspace_weight ℓ t S
theorem reduction_top (P : Nat.Primes) : A.red P (⊤ : A.M.Sub Unit) = ⊤ :=
  CompleteValuedLattice.eq_top_of_le_val ((A.res P).mass.trans (A.mass.symm.trans (A.eventually_exists_bounded_ratio_multiplier_1 P ⊤).symm)).le
def map_105 (P : Nat.Primes) (y : A.M.F) : (A.res P).M.F :=
  Mri_100.ultraproduct_order_hom_transfer (L' := (A.res P).M.Sub Unit) (A.red P) (A.eventually_exists_bounded_ratio_multiplier_1 P) (A.reduction_top P) y
def type_a_weight_parity_condition (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.toNormalizedMeasureAction.GeneratedSublattice (y.step a)
abbrev X (ℓ : Nat.Primes) := (A.pl ℓ).T.toCommensurableSublatticeFamily.X
instance (ℓ : Nat.Primes) : MulAction (configuration_permutation_subgroup prime_measure_index) (A.X ℓ) := (A.exists_universal_polynomial_system ℓ).weight_space_action
instance (ℓ : Nat.Primes) : IsIsometricSMul (configuration_permutation_subgroup prime_measure_index) (A.X ℓ) := ⟨(A.exists_universal_polynomial_system ℓ).isometry_action⟩
theorem density_smul (ℓ) (g : configuration_permutation_subgroup prime_measure_index) (n : A.X ℓ) :
    (A.pl ℓ).compact_chart_density_gluing (g • n) = (A.pl ℓ).compact_chart_density_gluing n ∧ g • (ProjectiveKobayashiChain.o : A.X ℓ) = ProjectiveKobayashiChain.o :=
  ⟨(A.exists_universal_polynomial_system ℓ).compact_chart_density_gluing g n.pt.2, (A.exists_universal_polynomial_system ℓ).action_fixes_origin g⟩
theorem prime_condition_of_integral_family (ℓ : Nat.Primes) : (A.pl ℓ).T.matrix_measure_condition ℓ :=
  A.exists_monic_annihilator_of_commute ℓ
theorem fixed_point_component_zero (y : A.M.F) (h : ∀ g : configuration_permutation_subgroup prime_measure_index, A.toNormalizedMeasureAction.aeval_preserves_congruence g y = y) : y.exists_maximal_ideal_of_valuation = 0 :=
  A.toNormalizedMeasureAction.fixed_point_component_zero A.prod (A.dense Unit) y h
def prime_measure_data_1 (ℓ : Nat.Primes) : PureSubobjectMap A.M (A.pl ℓ).T :=
  ⟨A.disjoint_average_norm_dist_bounds ℓ, A.prime_congruence_1 ℓ, A.prime_comparison_eq ℓ, A.local_lattice_map_eq_inf ℓ, A.local_subspace_map ℓ⟩
theorem map_to_residue_field_apply_of_eventual_model (P : Nat.Primes) {x : configuration_space prime_measure_index} (h : x.EventualResidueModel) : A.map_105 P (A.F x) = (A.res P).F x :=
  Mri_100.ext (funext fun a => A.residue_mem_adjoin P x a h)
private theorem ordered_iso_filtration_point_mem (ℓ) (g : configuration_permutation_subgroup prime_measure_index) {y : A.M.F} (hy : (Set.range y.step).Finite) :
    (A.pl ℓ).filtration_point (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) = (A.exists_universal_polynomial_system ℓ).ordered_iso_apply_mem g ((A.pl ℓ).filtration_point y) := by
  have lub := (A.pl ℓ).finite_range_condition (A.toNormalizedMeasureAction.aeval_preserves_congruence g y)
    ((hy.image _).subset (Set.range_comp _ y.step).le)
  have disjoint_average_norm_dist_bounds : ∀ S, (A.pl ℓ).disjoint_average_norm_dist_bounds ((A.act.hom g).app Unit S) = (A.exists_universal_polynomial_system ℓ).app g ((A.pl ℓ).disjoint_average_norm_dist_bounds S) :=
    fun S => by rw [← A.pointwise_eq, ← A.pointwise_eq, A.finite_set_identity_at_prime]
  simp only [NormalizedMeasureAction.action_step, disjoint_average_norm_dist_bounds] at lub
  have pure := fun S => ((A.pl ℓ).pure S).1
  refine ProjectiveKobayashiChain.ext (Subtype.ext ((A.exists_universal_polynomial_system ℓ).compare_lubs_of_sequences g
    (fun β => (A.pl ℓ).T.iterate_mem_ratio_closure _ _ (pure _)) ((A.pl ℓ).T.matrix_card_le _ ((A.pl ℓ).filtration_point y).pt.2)
    ((A.pl ℓ).T.matrix_card_le _ ((A.pl ℓ).filtration_point _).pt.2) ((A.pl ℓ).finite_range_condition y hy) ?_))
  simp only [(A.exists_universal_polynomial_system ℓ).exists_uniform_valuation_bound_of_is_algebraic g _ _ (pure _)]
  exact lub
theorem action_equivariant_and_weight_invariant (ℓ) (g : configuration_permutation_subgroup prime_measure_index) (y z : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).exists_fixed_tripotent_of_idempotent (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) = g • (A.pl ℓ).exists_fixed_tripotent_of_idempotent y ∧
    (A.pl ℓ).b (A.toNormalizedMeasureAction.aeval_preserves_congruence g z) (g • n) = (A.pl ℓ).b z n := by
  have h := (A.pl ℓ).filtration_transport_of_isometry _ ((A.exists_universal_polynomial_system ℓ).isometry_action g) _
    (A.toNormalizedMeasureAction.isometry_configuration_permutation g).continuous (A.toNormalizedMeasureAction.permutation_smul g)
    (fun y => by simp only [Mri_100.exists_maximal_ideal_of_valuation, NormalizedMeasureAction.permutation_scalar_action, NormalizedMeasureAction.projection_coloring_invariant])
    fun _ => A.ordered_iso_filtration_point_mem ℓ g
  exact ⟨(h y n).1, (h z n).2⟩
end DenseRationalPlaceSystem

end Ari_102
