module

public import P.DisjointAverageNormDistBounds_M28661

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

class NormalizedMeasureAction.IsDense {K : Type} [Field K] (W : NormalizedMeasureAction K) : Prop where
  dense : ∀ (ι : Type) [Fintype ι], W.M.SubspaceDivisorData W.arithmetic_bounds_of_common_scale ι = Set.univ
  exi_138 : ∃ α : K, α ≠ 0 ∧ α ≠ 1

namespace PrimeLocalAnalysis
variable {K : Type} [Field K] (W : NormalizedMeasureAction K) {Γ Δ : Type}

theorem residue_smul_comm : ∀ (g : residue_coordinate_space) (c : ℝ≥0) (y : W.M.F), g • c • y = c • g • y :=
  W.permutation_smul
instance : SMulCommClass residue_coordinate_space ℝ≥0 W.M.F := ⟨residue_smul_comm W⟩

def witt_lift_matrix_condition (Z : characteristic_locus → Γ) : W.M.F := W.F (configuration_space.F (Setoid.ker Z))
def finite_coordinate_element (I : Finset prime_measure_index) : W.M.F := W.F (configuration_space.finite_family_element ⊤ I)
def FilteredNilpotentGenerators.top (B : FilteredNilpotentGenerators) : W.M.F := W.F (configuration_space.F B.exists_complex_lattice_realization)
def FilteredNilpotentGenerators.exi_106 (B : FilteredNilpotentGenerators) : W.M.F := B.g • finite_coordinate_element W B.I
def integrable_vector_condition (y : W.M.F) : Prop := ∀ t, y.step t ∈ W.M.SubspaceDivisorData W.arithmetic_bounds_of_common_scale Unit
def indexed_subobject_set (I : Finset prime_measure_index) : Set (W.M.Sub Unit) :=
  {U | ∃ I', Disjoint I I' ∧ U ∈ configuration_subspaces configuration_space.EventualResidueModel W.F I'}
def finite_prime_integrability_condition (I : Finset prime_measure_index) {ι : Type} [Fintype ι] (S : W.M.Sub ι) : Prop :=
  S ∈ W.M.SubspaceDivisorData (indexed_subobject_set W I) ι
def finite_prime_integrable_all_steps (I : Finset prime_measure_index) (y : W.M.F) : Prop := ∀ t, finite_prime_integrability_condition W I (y.step t)
def FilteredNilpotentGenerators.uniform_polynomial_criterion (B : FilteredNilpotentGenerators) (y : W.M.F) : Prop := finite_prime_integrable_all_steps W B.I (B.g⁻¹ • y)
def filtration_integrability_condition {L : Type} [CompleteValuedLattice L] (x : Mri_100 L) : Prop :=
  ∀ k : ℕ, Integrable (fun t : ℝ => t ^ (2 * k)) x.exists_computable_theta_level ∧
  ∫ t, t ^ (2 * k) ∂x.exists_computable_theta_level ≤ (Nat.doubleFactorial (2 * k - 1) : ℝ) * isi_100 x ^ (2 * k)

end PrimeLocalAnalysis
end Ari_102
