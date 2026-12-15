module

public import P.EvalWeightedHomogeneousScale_M73749

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option warn.classDefReducibility false
noncomputable section
namespace Ari_102.PrimeLocalAnalysis

abbrev characteristic_locus := local_residue_space prime_measure_index
abbrev residue_coordinate_space := configuration_permutation_subgroup prime_measure_index
def IntegralFieldRealization : Measure characteristic_locus :=
  Measure.infinitePi fun m => (PMF.uniformOfFintype (Fin (SizedAtLeastTwo.size m))).toMeasure
instance : IsProbabilityMeasure IntegralFieldRealization := by unfold IntegralFieldRealization; infer_instance
def thi_100 (A : characteristic_locus → Prop) : ℝ := IntegralFieldRealization.real {ω | A ω}
open Classical in
def finite_event_weight (I : Finset prime_measure_index) (A : characteristic_locus → Prop) : ℝ :=
  complex_function_condition_2.thi_100 fun x : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index)) => A (exists_countable_compatible_extension I x)

section Defs
variable {Γ Δ Θ : Type}
def Loc (Z : characteristic_locus → Γ) : Prop := ∃ I : Finset prime_measure_index, DependsOn Z (I : Set prime_measure_index)
abbrev exi_114 (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : characteristic_locus → Γ × Δ := fun ω => (Z ω, Z' ω)
abbrev prime_power_lift_condition_reindex (g : residue_coordinate_space) (Z : characteristic_locus → Γ) : characteristic_locus → Γ := Z ∘ g.1.symm
def fin_110 (I : Finset prime_measure_index) : characteristic_locus → ((n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))) := fun ω n => ω n
def siegel_uniformization_1 [Fintype Γ] (E : characteristic_locus → Γ) : Prop := Loc E ∧ ∀ c, thi_100 (fun ω => E ω = c) = 1 / Fintype.card Γ
def Indep (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : Prop :=
  Loc Z ∧ Loc Z' ∧ ∀ c z, thi_100 (fun ω => Z ω = c ∧ Z' ω = z) = thi_100 (fun ω => Z ω = c) * thi_100 (fun ω => Z' ω = z)
def joint_observable_condition {σ : Type} [Fintype σ] {Γ : σ → Type} (Z : ∀ α, characteristic_locus → Γ α) : Prop :=
  (∀ α, Loc (Z α)) ∧ ∀ c : ∀ α, Γ α, thi_100 (fun ω => ∀ α, Z α ω = c α) = ∏ α, thi_100 (fun ω => Z α ω = c α)
def characteristic_locus_compatibility_1 (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) (E : characteristic_locus → Θ) : Prop :=
  Loc Z ∧ Loc Z' ∧ Loc E ∧ ∀ c z e, thi_100 (fun ω => Z ω = c ∧ Z' ω = z ∧ E ω = e) * thi_100 (fun ω => E ω = e) =
    thi_100 (fun ω => Z ω = c ∧ E ω = e) * thi_100 (fun ω => Z' ω = z ∧ E ω = e)
def residue_families_compatible (Z Z' : characteristic_locus → Γ) : Prop := ∀ c, thi_100 (fun ω => Z ω = c) = thi_100 (fun ω => Z' ω = c)
def observable_relation (Z' : characteristic_locus → Δ) (Z : characteristic_locus → Γ) : Prop := ∀ ω ω', Z ω = Z ω' → Z' ω = Z' ω'
def H (Z : characteristic_locus → Γ) : ℝ := ∑ᶠ c, Real.negMulLog (thi_100 fun ω => Z ω = c)
def padic_coefficient_condition [Fintype Γ] [Fintype Δ] (f : Γ → Δ) : Prop :=
  ∀ c, Nat.card {a // f a = c} * Fintype.card Δ = Fintype.card Γ
end Defs

def permute_prime_index (τ : ℕ → Equiv.Perm ℕ) (n : prime_measure_index) : prime_measure_index := (n.1, τ n.1 n.2)
def coordinatewise_perm (τ : ℕ → Equiv.Perm ℕ) : Equiv.Perm characteristic_locus where
  toFun ω n := ω (n.1, (τ n.1).symm n.2)
  invFun ω n := ω (n.1, τ n.1 n.2)
  left_inv ω := funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) ((τ n.1).symm_apply_apply n.2)
  right_inv ω := funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) ((τ n.1).apply_symm_apply n.2)
def residue_index_sets_compatible (g : residue_coordinate_space) (I I' : Finset prime_measure_index) : Prop :=
  ∃ τ : ℕ → Equiv.Perm ℕ, g.1 = coordinatewise_perm τ ∧ (∀ n, permute_prime_index τ (permute_prime_index τ n) = n) ∧ I.image (permute_prime_index τ) = I' ∧
    ∀ n, n ∉ I → n ∉ I' → permute_prime_index τ n = n

structure FilteredNilpotentGenerators where
  g : residue_coordinate_space
  I : Finset prime_measure_index
namespace FilteredNilpotentGenerators
def exists_complex_lattice_realization (B : FilteredNilpotentGenerators) : RelationTerm prime_measure_index := RelationTerm.move B.g.1 (exists_integral_tuple_of_valuation_bound B.I)
def local_orbit_comparison (B : FilteredNilpotentGenerators) : RelationTerm prime_measure_index := RelationTerm.move B.g.1 (exists_common_exceptional_integer B.I)
def Is {Γ : Type} (B : FilteredNilpotentGenerators) (Z : characteristic_locus → Γ) : Prop := Setoid.ker Z = B.exists_complex_lattice_realization
def filtered_generator_condition_1 {Γ : Type} (B : FilteredNilpotentGenerators) (Z : characteristic_locus → Γ) : Prop := B.exists_complex_lattice_realization ≤ Setoid.ker Z
def filtered_generator_condition {Γ : Type} (B : FilteredNilpotentGenerators) (Z : characteristic_locus → Γ) : Prop := Loc Z ∧ B.local_orbit_comparison ≤ Setoid.ker Z
def move (g : residue_coordinate_space) (B : FilteredNilpotentGenerators) : FilteredNilpotentGenerators := ⟨g * B.g, B.I⟩
def extract_weighted_indices (I : Finset prime_measure_index) : FilteredNilpotentGenerators := ⟨1, I⟩
def MatrixSplittingConditions (B B₁ B₂ : FilteredNilpotentGenerators) : Prop :=
  ∃ (g : residue_coordinate_space) (I₁ I₂ : Finset prime_measure_index), Disjoint I₁ I₂ ∧ B₁.exists_complex_lattice_realization = (FilteredNilpotentGenerators.mk g I₁).exists_complex_lattice_realization ∧ B₁.local_orbit_comparison = (FilteredNilpotentGenerators.mk g I₁).local_orbit_comparison ∧
    B₂.exists_complex_lattice_realization = (FilteredNilpotentGenerators.mk g I₂).exists_complex_lattice_realization ∧ B₂.local_orbit_comparison = (FilteredNilpotentGenerators.mk g I₂).local_orbit_comparison ∧
    B.exists_complex_lattice_realization = (FilteredNilpotentGenerators.mk g (I₁ ∪ I₂)).exists_complex_lattice_realization ∧ B.local_orbit_comparison = (FilteredNilpotentGenerators.mk g (I₁ ∪ I₂)).local_orbit_comparison
end FilteredNilpotentGenerators

def sum_sq_norm_inner_matrix_mul_vec_eq (q l : ℕ) : prime_measure_index := (q - 2, l)
def exists_geometric_bound_of_generators (q l : ℕ) : characteristic_locus → ZMod q := fun ω => ((ω (sum_sq_norm_inner_matrix_mul_vec_eq q l) : ℕ) : ZMod q)

end Ari_102.PrimeLocalAnalysis
