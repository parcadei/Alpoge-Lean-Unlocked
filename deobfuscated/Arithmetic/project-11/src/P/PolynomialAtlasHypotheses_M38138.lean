import P.AffineRelationSystem_M56484
import P.ExistsResidueSpecialization_M57832
import P.CanonicalDeterminantEquations_M61107

open Filter Topology
open scoped NNReal
noncomputable section
namespace w_arith.G
open Ari_102 Ari_102.number_field_zeta_condition
open Ari_102.Pri_101 (BoundedLatticePairs determinant_product_equations RationalUltrascale)

section h_arg_3823
variable {ι : Type} (dep : ι → ℕ)

abbrev FilteredNilpotentGenerators : Type := Pri_101.PolynomialElimination_2.RelationTerm dep

def FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain {dep : ι → ℕ} (β : FilteredNilpotentGenerators dep) : ι := β.1.1

def FilteredNilpotentGenerators.mul_mem_of_compatible_extension {dep : ι → ℕ} (β : FilteredNilpotentGenerators dep) : ℕ := β.1.2

abbrev NormalizedWeightCoordinates : Type := FilteredNilpotentGenerators dep × Bool

def exists_fraction_of_adjoin_eq {A M : Type} [SMul A M] [Add M] (y : ι → A) (E : NormalizedWeightCoordinates dep → M) : NormalizedWeightCoordinates dep → M
  | (β, false) => E (β, false) + y (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : FilteredNilpotentGenerators dep → ℝ≥0) : NormalizedWeightCoordinates dep × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = FilteredNilpotentGenerators.mul_mem_of_compatible_extension q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0

open Classical in
def o097893 [Fintype ι] (T : Finset ι) : ℕ := (Finset.univ.filter fun β : FilteredNilpotentGenerators dep => FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β ∈ T).card

structure WeightedResidueData (V : Type) where
  y : V
  s : FilteredNilpotentGenerators dep → ℝ≥0
  t : FilteredNilpotentGenerators dep → ℝ≥0
  β : ℝ

variable {dep}

def WeightedResidueData.map {V V' : Type} (f : V → V') (x : WeightedResidueData dep V) : WeightedResidueData dep V' := ⟨f x.y, x.s, x.t, x.β⟩

def independent_residue_weight [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p}
    {n : ℕ} (ζ : number_field_zeta_condition.IndependentSum W n) (E : NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)) (σ : ℝ)
    (x : WeightedResidueData dep (ι → ZMod (p ^ n))) : W.M.Sub Unit :=
  (ζ (exists_fraction_of_adjoin_eq dep x.y E) (wt dep x.s x.t)).step (x.β * σ)

def map_weierstrass_point {V V' : Type} (f : V → V') : SevenIndexConstraint ι V → SevenIndexConstraint ι V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ

namespace RationalUltrascale
variable (dep) (s : RationalUltrascale) [Fintype ι] [DecidableEq ι] {V : Type} [Zero V]

def compact_chart_density_gluing (β : FilteredNilpotentGenerators dep) (α : ℝ) : WeightedResidueData dep V := ⟨0, Pi.single β 1, Pi.single β 1, α⟩

def mat_100 (ω : ι → ℝ≥0) (γ : ℝ) : WeightedResidueData dep V := ⟨0, 0, fun β => ω (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β), γ * s.N⟩

def mab_100 (z : V) (T : Finset ι) (θ : ℝ) : WeightedResidueData dep V :=
  ⟨z, fun β => if FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β ∈ T then 1 else 0, 0, o097893 dep T * s.A - θ * s.N⟩

def generator_lattice_pairs (β : FilteredNilpotentGenerators dep) : BoundedLatticePairs (WeightedResidueData dep V) := .atom (compact_chart_density_gluing dep β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩

def M : BoundedLatticePairs (WeightedResidueData dep V) :=
  match (Finset.univ : Finset (FilteredNilpotentGenerators dep)).toList with
  | [] => .atom ⟨0, 0, 0, s.A⟩
  | β :: l => .combine_lattice_pairs (generator_lattice_pairs dep s β) (l.map (generator_lattice_pairs dep s))

def Pol_101 : BoundedLatticePairs (WeightedResidueData dep V) :=
  M dep s ⊓ .fold_lattice_pairs (.atom (mat_100 dep s 1 1)) ((Finset.univ : Finset (FilteredNilpotentGenerators dep)).toList.map fun β =>
    .atom (compact_chart_density_gluing dep β (s.A + s.ε * s.N)))

def S : SevenIndexConstraint ι V → BoundedLatticePairs (WeightedResidueData dep V)
  | .t z T θ => (M dep s ⊓ .atom (mab_100 dep s z T θ)) ⊔ Pol_101 dep s
  | .c ω γ => (M dep s ⊓ .atom (mat_100 dep s ω γ)) ⊔ Pol_101 dep s

end RationalUltrascale

end h_arg_3823

section Mod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ}

def residue_weighted_subobject (s : RationalUltrascale) (ζ : number_field_zeta_condition.IndependentSum W n) (E : NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)) (σ : ℝ)
    {V : Type} (y : V → ι → ℤ) (x : BoundedLatticePairs (SevenIndexConstraint ι V)) : W.M.Sub Unit :=
  (x.is_homogeneous_bind_bihomogeneous fun a => RationalUltrascale.S dep s (map_weierstrass_point (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval
    (independent_residue_weight ζ E σ)

end Mod

end w_arith.G
