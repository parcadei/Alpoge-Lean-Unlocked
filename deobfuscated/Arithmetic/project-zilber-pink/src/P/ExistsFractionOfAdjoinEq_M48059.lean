module

public import P.ExistsChartForParameterFiber_M92508
public import P.SmallRangeSequence_M57919

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (norm_kronecker_eq_mul)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

def even_embedding : ℕ ↪ ℕ := ⟨fun l => 2 * l, fun _ _ h => by simpa using h⟩
def scale_embedding : ℕ ↪ ℕ := ⟨fun l => 2 * l + 1, fun _ _ h => by simpa using h⟩
abbrev weighted_polynomial_submodule_of_lattice_pairs (p j : ℕ) : Type := ℕ →₀ ZMod (p ^ (j + 1))
abbrev fib_100 (p j : ℕ) := finitary_linear_group (ZMod (p ^ (j + 1)))
abbrev even_coordinate_form (a : weighted_polynomial_submodule_of_lattice_pairs p j) : characteristic_locus → ZMod (p ^ (j + 1)) := gram_form_eq_quadratic_of_sum _ even_embedding a
abbrev lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p j := Finsupp.single l 1
abbrev exists_fraction_of_adjoin_eq (g : fib_100 p j) (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p j := g.1 (lie_preservation_equations l)
def fiber_nilpotent_generators_1 (ι : ℕ ↪ ℕ) (g : fib_100 p j) (l : ℕ) : FilteredNilpotentGenerators := ⟨lie_representation_of_adjoint_generation _ ι g, {sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι l)}⟩
def reindexed_weighted_element (W : prime_measure_space_2 p) (ι : ℕ ↪ ℕ) (g : fib_100 p j) (β : ℕ →₀ ℝ) : W.M.F :=
  prime_power_fiber_scaling_finset_sum β.support fun l => norm_kronecker_eq_mul ((fiber_nilpotent_generators_1 ι g l).top W) ((fiber_nilpotent_generators_1 ι g l).exi_106 W) (β l)
def fiber_reduction_term (G : ReductionCompatible W j) (g : fib_100 p j) (s : Finset ℕ) : W.M.F :=
  prime_power_fiber_scaling_finset_sum s fun l => G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g l))
def lifting_coefficient_condition (G : ReductionCompatible W j) (d : ℕ) : W.M.F := fiber_reduction_term G 1 (Finset.range d)
def WeightedTriangularSubstitution (p j d : ℕ) (σ : residue_coordinate_space) : Prop :=
  Renaming σ.1 (prime_measure_indices (p ^ (j + 1)) even_embedding d ∪ prime_measure_indices (p ^ (j + 1)) scale_embedding d) ∧ ∀ l < d,
    prime_power_lift_condition_reindex σ (exists_geometric_bound_of_generators (p ^ (j + 1)) (even_embedding l)) =
      (fun ω => exists_geometric_bound_of_generators (p ^ (j + 1)) (even_embedding l) ω + exists_geometric_bound_of_generators (p ^ (j + 1)) (scale_embedding l) ω) ∧
    prime_power_lift_condition_reindex σ (exists_geometric_bound_of_generators (p ^ (j + 1)) (scale_embedding l)) = exists_geometric_bound_of_generators (p ^ (j + 1)) (scale_embedding l)
def prime_power_level_avoidance (p j : ℕ) (u : W.M.F) : Prop := ∃ I, supported_on_variables I u ∧ ∀ l, sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (scale_embedding l) ∉ I
def prime_level_condition_1 (p j : ℕ) (u : W.M.F) : Prop := ∃ I, supported_on_variables I u ∧ ∀ l, sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) l ∉ I
def characteristic_label_condition (p j : ℕ) {Δ : Type} (Z : characteristic_locus → Δ) : Prop :=
  ∃ I : Finset prime_measure_index, DependsOn Z (I : Set prime_measure_index) ∧ ∀ l, sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) l ∉ I
def fiber_weight_condition (d : ℕ) (g : fib_100 p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  prime_power_level_avoidance p j u ∧
    Mri_100.weighted_witt_matrix_condition ((FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (j + 1)) even_embedding d)).top W) (finite_coordinate_element W (prime_measure_indices (p ^ (j + 1)) even_embedding d)) u ∧
    ∀ σ, WeightedTriangularSubstitution p j d σ → σ • (u ⊞₂ reindexed_weighted_element W scale_embedding g β) = u ⊞₂ reindexed_weighted_element W scale_embedding g β
def fiber_weight_condition_1 (G : ReductionCompatible W j) (g : fib_100 p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  ∀ᶠ d in atTop, fiber_weight_condition d g β u ∧ matrix_family_bilinear_form (lifting_coefficient_condition G d) u = matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g β)
def local_model_submodule_2 (G : ReductionCompatible W j) (g : fib_100 p j) : Set W.M.F := closure {u | ∃ β, fiber_weight_condition_1 G g β u}
theorem adjoint_eq_lie_action (W : prime_measure_space_2 p) (j : ℕ) :
    ∃ a : AdmissibleSubobjectAction (fib_100 p j) W.M, ∀ g y, a.adjoint_sub_eq_smul_imaginary_unit g y = lie_representation_of_adjoint_generation _ even_embedding g • y :=
  ⟨⟨W.act.exi_108 _, fun _ => W.ratio_multiplier_eq _⟩, fun _ _ => rfl⟩
def fiber_subobject_action (W : prime_measure_space_2 p) (j : ℕ) : AdmissibleSubobjectAction (fib_100 p j) W.M := (adjoint_eq_lie_action W j).choose
theorem fiber_action_eq_lie_smul (g : fib_100 p j) (y : W.M.F) : (fiber_subobject_action W j).adjoint_sub_eq_smul_imaginary_unit g y = lie_representation_of_adjoint_generation _ even_embedding g • y :=
  (adjoint_eq_lie_action W j).choose_spec g y
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
