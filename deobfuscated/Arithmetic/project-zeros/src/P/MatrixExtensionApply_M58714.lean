module
public import P.ValuationOfDirectionalDifference_M48067
public import P.RelToRealEqSub_M97063

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace Ari_102

variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {Q : configuration_space N → Prop} {J f : prime_measure_space_type N} {Δ : ℕ → prime_measure_space_type N}
  {hQ : ConfigurationCone Q} {h : IntegralProjectiveFamily Q J Δ} {hf : DominatedFunctional Q J f} (W : (hf.weighted_witness_shift_action hQ h).Real)

namespace DominatedFunctional
theorem witness_eq_shift_zero_weight (l : WeightedWitness Q) : W.U l = W.C.exists_uniform_valuation_bound_of_is_algebraic (-l.β) (W.U ⟨l.x, l.mem, 0⟩) := by
  rw [← W.map_shift]
  exact congrArg W.U (show l = WeightedWitness.valuation_of_directional_difference l.β ⟨l.x, l.mem, 0⟩ by cases l; simp [WeightedWitness.valuation_of_directional_difference])

theorem witness_matrix_mem_lattice {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q)
    (wed_100 : (WeightedWitness.exists_bounded_rational_witness v l).theta_value_entry_nonvanishing Q) : int_102.Sub.is_unit_of_specialized_block_matrix v (fun i => W.U (l i)) ∈ W.C.L ρ ∧
      W.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => W.U (l i)) = f (WeightedWitness.exists_bounded_rational_witness v l) := by
  have hC := Closed_1.block_subobject_mem v fun i => W.mem (l i)
  have hvol : ∀ φ, W.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (W.C.exists_group_factorization φ (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => W.U (l i))) =
      f ((WeightedWitness.exists_bounded_rational_witness v l).exists_group_factorization φ) := fun φ => by
    rw [W.value]
    show WeightedWitness.finrank_add_one_of_cyclic_ker f φ v l - _ = _
    rw [WeightedWitness.weighted_witness_expansion]
    ring
  have hL := Closed_1.mem_lattice_of_uniform_bound hC fun φ => by rw [hvol]; exact hf.exists_bihomogeneous_coordinates.le_factorized_value hQ.zero wed_100 φ
  exact ⟨hL, tendsto_nhds_unique (Closed_1.tendsto_chart_density hL)
    ((DominatedFunctional.tendsto_factorization_value hQ h hf wed_100).congr fun φ => (hvol φ).symm)⟩

theorem witness_mem_unit_lattice (l : WeightedWitness Q) : W.U l ∈ W.C.L Unit := by
  have wed_100 : (WeightedWitness.exists_bounded_rational_witness (1 : Matrix Unit Unit ℤ) fun _ => l).theta_value_entry_nonvanishing Q :=
    DerivationEmbeddingInvariance.normalized_gap_basis_of_forall (fun _ => l.mem) _
  simpa only [int_102.Sub.specialized_block_unit_eq] using (witness_matrix_mem_lattice W 1 (fun _ => l) wed_100).1

open Classical in
def configuration_subspace_1 (x : configuration_space N) : W.C.Sub Unit := if hx : Q x then W.U ⟨x, hx, 0⟩ else ⊥

theorem matrix_extension_apply {x : configuration_space N} (hx : Q x) : configuration_subspace_1 W x = W.U ⟨x, hx, 0⟩ := by simp [configuration_subspace_1, hx]

theorem witness_at_origin : configuration_subspace_1 W configuration_space.exists_bounded_local_ideal_expansion = W.C.o := by rw [matrix_extension_apply W hQ.zero]; exact W.shift_origin

theorem general_position_of_scaled_family : W.C.toCommensurableSublatticeFamily.GeneralPosition_1 fun p : {x // Q x} × ℝ => W.C.exists_uniform_valuation_bound_of_is_algebraic p.2 (configuration_subspace_1 W p.1.1) := by
  refine ⟨fun p => ?_, fun ι _ S hS ε hε => ?_⟩
  · show W.C.exists_uniform_valuation_bound_of_is_algebraic p.2 (configuration_subspace_1 W p.1.1) ∈ W.C.L Unit
    rw [matrix_extension_apply W p.1.2]; exact Closed_1.transform_mem_of_mem _ (witness_mem_unit_lattice W _)
  obtain ⟨e, he⟩ := W.gen.2 ι S hS ε hε
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := MatrixExpression.exists_relation_variable_specialization (U := fun p : WeightedWitness Q × ℝ => W.C.exists_group_factorization p.2 (W.U p.1)) (fun a => by
    obtain ⟨d, hd⟩ := MatrixExpression.exists_matrix_expression_sup (fun p : {x // Q x} × ℝ => W.C.exists_uniform_valuation_bound_of_is_algebraic p.2 (configuration_subspace_1 W p.1.1))
      (⟨a.1.x, a.1.mem⟩, -a.1.β) (⟨configuration_space.exists_bounded_local_ideal_expansion, hQ.zero⟩, a.2)
    refine ⟨d, hd.trans ?_⟩
    dsimp only
    rw [Closed_1.exists_group_factorization, Closed_1.pow_unit_1, witness_at_origin, matrix_extension_apply W a.1.mem, ← witness_eq_shift_zero_weight W a.1]) e
  exact ⟨e', by rw [lie_bracket_eq_zero_of_ne]; exact he⟩

def closed_configuration_of_witnesses : ClosedConfigurationModel Q f where
  T := W.C
  U := configuration_subspace_1 W
  U_zero := witness_at_origin W
  mem _ hx := by rw [matrix_extension_apply W hx]; exact W.mem _
  gen := general_position_of_scaled_family W
  value s hs := by
    have e : (fun i => W.C.exists_uniform_valuation_bound_of_is_algebraic (-s.β i) (configuration_subspace_1 W (s.x i))) = fun i => W.U ⟨s.x i, hs.1 i, s.β i⟩ :=
      funext fun i => by rw [matrix_extension_apply W (hs.1 i)]; exact (witness_eq_shift_zero_weight W ⟨s.x i, hs.1 i, s.β i⟩).symm
    show W.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix s.v fun i => W.C.exists_uniform_valuation_bound_of_is_algebraic (-s.β i) (configuration_subspace_1 W (s.x i))) = f s
    rw [e]; exact (witness_matrix_mem_lattice W s.v (fun i => ⟨s.x i, hs.1 i, s.β i⟩) hs).2
end DominatedFunctional

end Ari_102
