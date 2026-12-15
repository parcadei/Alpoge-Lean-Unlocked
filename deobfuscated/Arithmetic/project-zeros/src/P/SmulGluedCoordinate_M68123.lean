module

public import P.ModularMatrixBound_M34014
public import P.ExistsReindexDisjointDependencies_M76533
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.ExistsRootReflectionMatrix_M22305
public import P.ExistsValuationComparisonFamily_M93186
public import P.ExistsSimultaneousValuationWitness_M33960
public import P.DisjointAverageNormDistBounds_M28661
public import P.FinsetSumCharacterCongr_M94857

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open ExtendedRiemannHypothesis_1.PrimeReduction_3 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

private theorem split_lie_equations_polynomial {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (α : σ) :
    witt_family_invariant ((1 : Matrix σ σ (witt_vector_ring p)) α) = assemble_polynomial_family (lie_preservation_equations (split_two_indices σ α) : weighted_polynomial_submodule_of_lattice_pairs p m) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  unfold witt_family_invariant assemble_polynomial_family
  rw [Finset.sum_eq_single α (fun k _ hk => by simp [Matrix.one_apply_ne' hk]) (by simp)]
  simp only [Matrix.one_apply_eq, lie_preservation_equations, Finsupp.mapRange_single, ZMod.val_one, Nat.cast_one]

private theorem split_lie_equations_zero_1 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    (lie_preservation_equations (split_two_indices σ α) : weighted_polynomial_submodule_of_lattice_pairs p m) 0 = 0 := by
  simp [split_two_indices]

private theorem split_index_lie_relation {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    matrix_absolute_value_condition_1 (lie_preservation_equations (split_two_indices σ α) : weighted_polynomial_submodule_of_lattice_pairs p m) :=
  primitive_of_coordinate_one (l := split_two_indices σ α) (by simp)

private theorem smul_glued_coordinate {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} [W.IsDense] (S : DerivationEmbeddingInvariance D)
    {U : Set ℝ} {lam : ℝ≥0} (ok : AffineRelationSystem p (recursive_weight_bound U) lam) {m : ℕ} (g : configuration_permutation_subgroup) {a : weighted_polynomial_submodule_of_lattice_pairs p m} (ha : matrix_absolute_value_condition_1 a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.blo_106 (recursive_weight_bound U) lam (Function.Embedding.refl ℕ) (homogeneous_gluing_base_change a i) =
      S.G (recursive_weight_bound U) (m + 1) i (prime_power_lift_condition_reindex g (exists_valuation_comparison_family (Function.Embedding.refl ℕ) a)) := by
  rw [S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg a i), S.gluing_component_eq_comparison ok.pf ha hi, (S.equivariant_filtration_of_le ok.pf hi).eqv g _ (uniformization_of_residue_condition ha)]

theorem finite_modular_property : modular_matrix_condition_23 := by
  intro hC p _ _ W _ D S U lam m _ _ ok R σ _ _ E a hE
  unfold theta_residue_matrix DerivationEmbeddingInvariance.exists_simultaneous_valuation_witness
  rw [PrimeLocalAnalysis.smul_finset_sum_character_1]
  refine PrimeLocalAnalysis.finset_sum_character_congr_1 fun α _ => ?_
  rw [PrimeLocalAnalysis.smul_finset_sum_character_1]
  refine PrimeLocalAnalysis.finset_sum_character_congr_1 fun j _ => ?_
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  rw [smul_comm, split_lie_equations_polynomial m, R.Λ.int _ _ (split_lie_equations_zero_1 m α) (split_index_lie_relation m α) hj,
    R.val _ (.inl (homogeneous_base_change_fg _ _)), smul_glued_coordinate S ok _ (split_index_lie_relation m α) hj, hC p m E hE α]

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
