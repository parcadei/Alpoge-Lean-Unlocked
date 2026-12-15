module
public import P.ExistsFractionOfAdjoinEq_M48059
public import P.FiniteFiberMapEqModification_M81457
public import P.TendstoCenteredValueLog_M64399

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101
open _root_.Ari_102
open MetricCone Had_100 PrimeLocalAnalysis

section Modules
variable {p m : ℕ}

abbrev WeightedIrreducibilityBounds (p m : ℕ) : Type := Submodule (ZMod (p ^ (m + 1))) (weighted_polynomial_submodule_of_lattice_pairs p m)

def FiniteIndexStabilizerSubgroup (N : WeightedIrreducibilityBounds p m) : Prop := ∀ᶠ l in atTop, lie_preservation_equations l ∈ N

def weighted_bound_condition (N : WeightedIrreducibilityBounds p m) : Prop := N.FG ∨ FiniteIndexStabilizerSubgroup N

def weighted_pair_bound (A B : WeightedIrreducibilityBounds p m) : ℝ := Real.logb p (B.toAddSubgroup.relIndex A.toAddSubgroup)

def aeval_preserves_congruence (g : fib_100 p m) (N : WeightedIrreducibilityBounds p m) : WeightedIrreducibilityBounds p m := N.map g.1.toLinearMap

def homogeneous_gluing_base_change (a : weighted_polynomial_submodule_of_lattice_pairs p m) (j : ℕ) : WeightedIrreducibilityBounds p m := Submodule.span _ {(p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a}

def exists_rational_shift_diagonal (g : fib_100 p m) {d : ℕ} (j : Fin d → ℕ) : WeightedIrreducibilityBounds p m := ⨆ l : Fin d, homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) (j l)

def nonproportional_of_distinct_unit_residues (g : fib_100 p m) (d : ℕ) : WeightedIrreducibilityBounds p m := Submodule.span _ (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g '' Set.Ici d)

def hyp (g : fib_100 p m) (l : ℕ) : WeightedIrreducibilityBounds p m := Submodule.span _ (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g '' {l}ᶜ)

def MatrixSplittingConditions (g : fib_100 p m) (N : WeightedIrreducibilityBounds p m) : Prop :=
  ∃ (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ (N = exists_rational_shift_diagonal g j ∨ N = exists_rational_shift_diagonal g j ⊔ nonproportional_of_distinct_unit_residues g d)

def fiber_irreducibility_condition (g : fib_100 p m) (l : ℕ) (N : WeightedIrreducibilityBounds p m) : Prop := (N.FG ∧ N ≤ hyp g l) ∨ (FiniteIndexStabilizerSubgroup N ∧ PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l ∈ N)

def fiber_residue_data (g : fib_100 p m) (s : ZMod (p ^ (m + 1))) : WeightedIrreducibilityBounds p m :=
  Submodule.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0 + s • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1, (p : ZMod (p ^ (m + 1))) • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1}

end Modules

inductive Cone {L : Type} [CompleteValuedLattice L] (gen : Set (Mri_100 L)) : Mri_100 L → Prop
  | gen {y} : y ∈ gen → Cone gen y
  | zero : Cone gen 0
  | box {y y'} : Cone gen y → Cone gen y' → Cone gen (y ⊞₂ y')
  | smul {y} (c : ℝ≥0) : Cone gen y → Cone gen (c • y)

def RelatedMatrixImages {L : Type} [CompleteValuedLattice L] (y : Mri_100 L) : Prop := y.exists_computable_theta_level = gaussianReal 0 (isi_100 y ^ 2).toNNReal

variable {p : ℕ} [Fact p.Prime]

open Classical in
def theta_triple_profile {M : Fin_101.{0} (padic_matrix_set_transform p)} (a b c : M.F) (v : OnePoint (padic_matrix_set_transform p)) : M.F :=
  if v = ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) then a else if v = ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) then b else c

open Classical in
def projective_residue_finset (p : ℕ) [Fact p.Prime] : Finset (OnePoint (padic_matrix_set_transform p)) :=
  {((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)), ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)), OnePoint.infty}

structure NormalizedWeightHypotheses (m : ℕ) {M : Fin_101.{0} (padic_matrix_set_transform p)} (κ : ℝ) (ζ : WeightedIrreducibilityBounds p m → M.F) : Prop where
  mass : M.paired_integrals_eq_diagonal = 1
  pos : 0 < κ
  bot : ζ ⊥ = 0
  top : ζ ⊤ = 0
  mod : ∀ N N', weighted_bound_condition N → weighted_bound_condition N' → ζ N ⊞₂ ζ N' = ζ (N ⊔ N') ⊞₂ ζ (N ⊓ N')
  pairing_eq_scaled_inf : ∀ N N' : WeightedIrreducibilityBounds p m, N.FG → N'.FG → matrix_family_bilinear_form (ζ N) (ζ N') = κ * weighted_pair_bound (N ⊓ N') ⊥
  bilinear_form_prime_submodules : ∀ N C : WeightedIrreducibilityBounds p m, N.FG → FiniteIndexStabilizerSubgroup C → matrix_family_bilinear_form (ζ N) (ζ C) = -(κ * weighted_pair_bound N C)
  bilinear_form_eq_profile_mul_join : ∀ C C' : WeightedIrreducibilityBounds p m, FiniteIndexStabilizerSubgroup C → FiniteIndexStabilizerSubgroup C' → matrix_family_bilinear_form (ζ C) (ζ C') = κ * weighted_pair_bound ⊤ (C ⊔ C')

structure FlatNormalSpectralCones (m : ℕ) {M : Fin_101.{0} (padic_matrix_set_transform p)} (κ : ℝ) (ζ : WeightedIrreducibilityBounds p m → M.F) : Prop extends NormalizedWeightHypotheses m κ ζ where
  flat : ∀ g, AdditivePairingCone {y | Cone (ζ '' {N | MatrixSplittingConditions g N}) y}
  normal : ∀ g y, Cone (ζ '' {N | MatrixSplittingConditions g N}) y → RelatedMatrixImages y
  base : ∀ g, linear_relation_space p (projective_residue_finset p) (theta_triple_profile (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0})) (ζ (fiber_residue_data g 1)) (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1}))) =
    linear_relation_space p (projective_residue_finset p) (theta_triple_profile (ζ (fiber_residue_data g 0)) (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0 + PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1})) (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1})))
  residue_condition_1 : ∀ g (s : ZMod p),
    finite_point_modification p (projective_residue_finset p) (theta_triple_profile (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0})) (ζ (fiber_residue_data g 1)) (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1}))) (exists_intermediate_field_with_indep_generators p s) =
      ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1}) ⊞₂ ζ (fiber_residue_data g s.val)

structure EquivariantPrimeFamily (m : ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ) where
  act : Fin_101.AdmissibleSubobjectAction (fib_100 p m) Ω
  ζ : WeightedIrreducibilityBounds p m → Ω.F
  exists_bihomogeneous_coordinates : FlatNormalSpectralCones m κ ζ
  modular_action_equivariance : ∀ g N, weighted_bound_condition N → act.adjoint_sub_eq_smul_imaginary_unit g (ζ N) = ζ (aeval_preserves_congruence g N)
  matrix_map_mul_1 : ∀ g l j, j ≤ m + 1 → ∃ (M : Fin_101.{0} (padic_matrix_set_transform p)) (φ : Ω.toint_102.Hom M.toint_102) (h : Fin_101.is_measure_preserving φ) (o : M.F),
    Mri_100.compatible_ring_filtrations (Fin_101.map_mem_cone_of_maps_generators φ (h Unit) (ζ (homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) j))) o ∧
    ∀ N, (∃ j' ≤ j, N = homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) j') ∨ fiber_irreducibility_condition g l N →
      Mri_100.weighted_witt_matrix_condition (Fin_101.map_mem_cone_of_maps_generators φ (h Unit) (ζ (homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) j))) o (Fin_101.map_mem_cone_of_maps_generators φ (h Unit) (ζ N))

variable [NeZero p] {W : prime_measure_space_2 p} {n : ℕ}

structure ResidueMeasureFamily (ζ : number_field_zeta_condition.IndependentSum W n) (κ : ℝ) {σ : Type} (j : σ → ℕ) (E : σ × Bool → characteristic_locus → ZMod (p ^ n)) where
  Ω : σ → Fin_101.{0} (padic_matrix_set_transform p)
  X : ∀ β, EquivariantPrimeFamily (j β) (Ω β) κ
  φ : ∀ β, (Ω β).toint_102.Hom W.M.toint_102
  eta_100 : ∀ β, Fin_101.is_measure_preserving (φ β)
  ske_100 : ∀ β β' N N', β ≠ β' → weighted_bound_condition N → weighted_bound_condition N' →
    matrix_family_bilinear_form (Fin_101.map_mem_cone_of_maps_generators (φ β) (eta_100 β Unit) ((X β).ζ N)) (Fin_101.map_mem_cone_of_maps_generators (φ β') (eta_100 β' Unit) ((X β').ζ N')) = 0
  residue_index_condition : ∀ β (y : ZMod (p ^ n)) (i : Fin n), (i : ℕ) ≤ j β →
    Fin_101.map_mem_cone_of_maps_generators (φ β) (eta_100 β Unit) ((X β).ζ (homogeneous_gluing_base_change (lie_preservation_equations 0 + dist_le_of_rare_residue_error p (j β + 1) y • lie_preservation_equations 1) (i + 1))) =
      ζ (fun _ : Unit => E (β, false) + y • E (β, true)) (Pi.single ((), i) 1)
  rational_field_element : ∀ β (i : Fin n), (i : ℕ) ≤ j β →
    Fin_101.map_mem_cone_of_maps_generators (φ β) (eta_100 β Unit) ((X β).ζ (homogeneous_gluing_base_change (lie_preservation_equations 1) (i + 1))) = ζ (fun _ : Unit => E (β, true)) (Pi.single ((), i) 1)

structure BlockNormalForm (ζ : number_field_zeta_condition.IndependentSum W n) (κ : ℝ) : Prop where
  pos : 0 < κ
  zeta : ∃ κ₁ l, number_field_zeta_condition.IndependentSumAdditivity ζ κ κ₁ l
  normal : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a,
    siegel_uniformization_1 (fun ω α => E α ω) → RelatedMatrixImages (ζ E a)
  blocks : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → characteristic_locus → ZMod (p ^ n)),
    (∀ β, j β < n) → siegel_uniformization_1 (fun ω α => E α ω) → Nonempty (ResidueMeasureFamily ζ κ j E)

end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101
