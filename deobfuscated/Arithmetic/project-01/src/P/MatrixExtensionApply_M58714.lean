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
  exact congrArg W.U (by simp [DominatedFunctional.weighted_witness_shift_action, WeightedWitness.valuation_of_directional_difference])

theorem witness_matrix_mem_lattice {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q)
    (wed_100 : (WeightedWitness.exists_bounded_rational_witness v l).theta_value_entry_nonvanishing Q) : int_102.Sub.is_unit_of_specialized_block_matrix v (fun i => W.U (l i)) ∈ W.C.L ρ ∧
      W.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => W.U (l i)) = f (WeightedWitness.exists_bounded_rational_witness v l) := by
  have e : ∀ φ, W.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (W.C.exists_group_factorization φ (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => W.U (l i))) = f ((WeightedWitness.exists_bounded_rational_witness v l).exists_group_factorization φ) :=
    fun φ => (W.value φ v l).trans (sub_eq_iff_eq_add.2 (WeightedWitness.weighted_witness_expansion φ v l))
  have hL := Closed_1.mem_lattice_of_uniform_bound (Closed_1.block_subobject_mem v fun i => W.mem (l i))
    fun φ => (hf.exists_bihomogeneous_coordinates.le_factorized_value hQ.zero wed_100 φ).trans (e φ).ge
  exact ⟨hL, tendsto_nhds_unique ((Closed_1.tendsto_chart_density hL).congr e) (hf.tendsto_factorization_value hQ h wed_100)⟩

theorem witness_mem_unit_lattice (l : WeightedWitness Q) : W.U l ∈ W.C.L Unit := by
  have := (witness_matrix_mem_lattice W 1 (fun _ : Unit => l) (DerivationEmbeddingInvariance.normalized_gap_basis_of_forall (fun _ => l.mem) _)).1
  rwa [int_102.Sub.specialized_block_unit_eq] at this

open Classical in
def configuration_subspace_1 (x : configuration_space N) : W.C.Sub Unit := if hx : Q x then W.U ⟨x, hx, 0⟩ else ⊥

theorem matrix_extension_apply {x : configuration_space N} (hx : Q x) : configuration_subspace_1 W x = W.U ⟨x, hx, 0⟩ := dite_eq_left hx

theorem witness_at_origin : configuration_subspace_1 W configuration_space.exists_bounded_local_ideal_expansion = W.C.o := (matrix_extension_apply W hQ.zero).trans W.shift_origin

theorem general_position_of_scaled_family : W.C.toCommensurableSublatticeFamily.GeneralPosition_1 fun p : {x // Q x} × ℝ => W.C.exists_uniform_valuation_bound_of_is_algebraic p.2 (configuration_subspace_1 W p.1.1) := by
  refine ⟨fun p => Closed_1.transform_mem_of_mem _ (matrix_extension_apply W p.1.2 ▸ witness_mem_unit_lattice W _), fun ι _ S hS ε hε => ?_⟩
  obtain ⟨e, he⟩ := W.gen.2 ι S hS ε hε
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := MatrixExpression.exists_relation_variable_specialization (V := fun p : {x // Q x} × ℝ => W.C.exists_uniform_valuation_bound_of_is_algebraic p.2 (configuration_subspace_1 W p.1.1))
    (U := fun p : WeightedWitness Q × ℝ => W.C.exists_group_factorization p.2 (W.U p.1)) (fun p => by
      have := MatrixExpression.exists_matrix_expression_sup (fun p : {x // Q x} × ℝ => W.C.exists_uniform_valuation_bound_of_is_algebraic p.2 (configuration_subspace_1 W p.1.1)) (⟨p.1.x, p.1.mem⟩, -p.1.β)
        (⟨_, hQ.zero⟩, p.2)
      rwa [witness_at_origin, matrix_extension_apply W p.1.mem, ← witness_eq_shift_zero_weight, ← int_102.Sub.pow_unit_1 W.C.o] at this) e
  exact ⟨e', lie_bracket_eq_zero_of_ne ▸ he⟩

def closed_configuration_of_witnesses : ClosedConfigurationModel Q f where
  T := W.C
  U := configuration_subspace_1 W
  U_zero := witness_at_origin W
  mem _ hx := matrix_extension_apply W hx ▸ W.mem _
  gen := general_position_of_scaled_family W
  value s hs := by
    have := (witness_matrix_mem_lattice W s.v (fun i => ⟨s.x i, hs.1 i, s.β i⟩) hs).2
    simp only [witness_eq_shift_zero_weight W ⟨_, _, s.β _⟩, ← matrix_extension_apply] at this
    exact this
end DominatedFunctional

end Ari_102
