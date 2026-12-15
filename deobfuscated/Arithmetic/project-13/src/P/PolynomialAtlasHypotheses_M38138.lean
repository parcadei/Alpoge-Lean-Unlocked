import P.AffineRelationSystem_M56484
import P.ExistsResidueSpecialization_M57832
import P.CanonicalDeterminantEquations_M61107

open Filter Topology
open scoped NNReal BigOperators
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
def WeightedResidueData.AlgebraicCoordinateData {V : Type} (x : WeightedResidueData dep V) : Prop := x.s ≠ 0 ∨ x.t ≠ 0

def independent_residue_weight [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ}
    (ζ : number_field_zeta_condition.IndependentSum W n) (E : NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)) (σ : ℝ)
    (x : WeightedResidueData dep (ι → ZMod (p ^ n))) :
    W.M.Sub Unit :=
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

section FlatUltrafilterModel
variable {ι : Type}

def BoundedAdjointLattice (R : UltrafilterScale) (τ : ι → ℝ≥0) (x : ι → prime_measure_index_1) : Prop :=
  ∀ l, R.finite_family_count_condition (x l) ∧ R.hom_100 (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l
def ultrafilter_scale_condition (R : UltrafilterScale) (x : ι → prime_measure_index_1) : Prop :=
  ∀ l, R.finite_family_count_condition (x l) ∧ R.hom_100 (fun i => Real.log (max 1 |(x l i : ℝ)|)) = 0
def residue_coordinates_1 (i m : ℕ) (x : ι → prime_measure_index_1) : ι → ZMod m := fun l => (x l i : ZMod m)

variable [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
structure WeightedResidueLattice (X : determinant_product_equations) (R : UltrafilterScale) (τ : ι → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : CompleteValuedLattice 𝔏]
  val : WeightedResidueData dep (ι → prime_measure_index_1) → 𝔏
  Tight : (ι → prime_measure_index_1) → Set 𝔏
  reindex_sigma_of_admissible : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, BoundedAdjointLattice R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : FilteredNilpotentGenerators dep → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  val_mem_of_small_range : ∀ x : WeightedResidueData dep (ι → prime_measure_index_1), BoundedAdjointLattice R τ x.y → x.AlgebraicCoordinateData → val x ∈ Tight x.y
  val_mem_zero : ∀ x : WeightedResidueData dep (ι → prime_measure_index_1), ultrafilter_scale_condition R x.y → x.AlgebraicCoordinateData → val x ∈ Tight 0
  tight_sup_closed : ∀ z, BoundedAdjointLattice R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  inf_mem_tight : ∀ z, BoundedAdjointLattice R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  reindexed_sum_le_depth_mul_rel : ∀ u g S S', (PadicComplexValuation.fin u).AffineRelationSystem R → 0 ≤ g → reindex_sigma_of_admissible u g S S' ≤
      (PadicComplexValuation.fin u).depth R * g * Con_101.rel S S'
  reindexed_sum_triangle : ∀ u g S S' S'', (PadicComplexValuation.fin u).AffineRelationSystem R → 0 ≤ g → reindex_sigma_of_admissible u g S S'' ≤ reindex_sigma_of_admissible u g S S' + reindex_sigma_of_admissible u g S' S''
  sup_le_add : ∀ u g z S', (PadicComplexValuation.fin u).AffineRelationSystem R → 0 ≤ g → BoundedAdjointLattice R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    reindex_sigma_of_admissible u g (S₁ ⊔ S₂) S' ≤ reindex_sigma_of_admissible u g S₁ S' + reindex_sigma_of_admissible u g S₂ S'
  inf_le_add : ∀ u g z S, (PadicComplexValuation.fin u).AffineRelationSystem R → 0 ≤ g → BoundedAdjointLattice R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    reindex_sigma_of_admissible u g S (S₁ ⊓ S₂) ≤ reindex_sigma_of_admissible u g S S₁ + reindex_sigma_of_admissible u g S S₂
  con : ∀ u g z s β (l : ι), dep l = 1 → (PadicComplexValuation.fin u).AffineRelationSystem R → 0 < (PadicComplexValuation.fin u).depth R →
      2 * (PadicComplexValuation.fin u).depth R < τ l →
    0 ≤ g → BoundedAdjointLattice R τ z → z l = algebraic_relation_of_cofinite_specializations u → (∀ b, s b = if FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain b = l then 1 else 0) →
    reindex_sigma_of_admissible u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  pairwise_independent_family_bound : ∀ {κ : Type} [Fintype κ] (u : κ → ℕ → ℕ) (g : κ → ℝ) z (ω : ι → ℝ≥0)
      (γ : ℝ) S K,
    (∀ f, (PadicComplexValuation.fin (u f)).AffineRelationSystem R ∧ 0 ≤ g f) →
        Pairwise (fun f f' => (PadicComplexValuation.fin (u f)).places_coprime R (.fin (u f'))) →
    BoundedAdjointLattice R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z →
        K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β), 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β), γ⟩ ≤ K →
    (∑ f, (PadicComplexValuation.fin (u f)).depth R * g f - γ) * Con_101.rel S K ≤ ∑ f, reindex_sigma_of_admissible (u f) (g f) S K
  W : ∀ P : Nat.Primes, PrimeLocalAnalysis.prime_measure_space_2 P
  ζ : ∀ p : ℕ × Nat.Primes, IndependentSum (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.prime_scale_filter, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ PrimeLocalAnalysis.siegel_uniformization_1 fun ω α => E p α ω
  exi_138 : Tendsto σ R.prime_scale_filter atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.prime_scale_filter, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : BoundedLatticePairs (WeightedResidueData dep (ι → prime_measure_index_1)), x.box_parametrization_principle (fun a => BoundedAdjointLattice R τ a.y ∧ a.AlgebraicCoordinateData) →
    x'.box_parametrization_principle (fun a => BoundedAdjointLattice R τ a.y ∧ a.AlgebraicCoordinateData) →
    Tendsto (fun p : ℕ × Nat.Primes => Con_101.rel
        ((x.map (WeightedResidueData.map (residue_coordinates_1 p.1 _))).eval (independent_residue_weight (ζ p) (E p) (σ p)))
      ((x'.map (WeightedResidueData.map (residue_coordinates_1 p.1 _))).eval (independent_residue_weight (ζ p) (E p) (σ p)))) R.prime_scale_filter
      (𝓝 (Con_101.rel (x.eval val) (x'.eval val)))

attribute [instance] WeightedResidueLattice.rk

variable {dep}
def WeightedResidueLattice.eval {X : determinant_product_equations} {R : UltrafilterScale} {τ : ι → ℝ≥0} (W : WeightedResidueLattice dep X R τ) (s : RationalUltrascale)
    {V : Type} (Y : V → ι → prime_measure_index_1)
    (x : BoundedLatticePairs (SevenIndexConstraint ι V)) : W.𝔏 :=
  (x.is_homogeneous_bind_bihomogeneous fun a => RationalUltrascale.S dep s (map_weierstrass_point Y a)).eval W.val
end FlatUltrafilterModel

section Mod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ}
def residue_weighted_subobject (s : RationalUltrascale) (ζ : number_field_zeta_condition.IndependentSum W n) (E : NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)) (σ : ℝ)
    {V : Type}
    (y : V → ι → ℤ) (x : BoundedLatticePairs (SevenIndexConstraint ι V)) : W.M.Sub Unit :=
  (x.is_homogeneous_bind_bihomogeneous fun a => RationalUltrascale.S dep s (map_weierstrass_point (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval
      (independent_residue_weight ζ E σ)
def weighted_residue_sum (s : RationalUltrascale) (ζ : number_field_zeta_condition.IndependentSum W n) (E : NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)) (σ : ℝ) : ℝ :=
  Con_101.rel ((RationalUltrascale.M dep s (V := ι → ZMod (p ^ n))).eval (independent_residue_weight ζ E σ))
      ((RationalUltrascale.Pol_101 dep s (V := ι → ZMod (p ^ n))).eval (independent_residue_weight ζ E σ))
end Mod

end w_arith.G
