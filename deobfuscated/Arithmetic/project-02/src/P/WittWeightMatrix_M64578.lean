import P.ConjugateTorusForms_M84160

open Filter Topology
open scoped NNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition Ari_102.Pri_101.PolynomialElimination_2 w_arith.E.ConstantFamily_1 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (prime_measure_space_2)

section ObservableFiltrationHypotheses
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def witt_weight_matrix (dep : ι → ℕ) (y : ι → witt_vector_ring p) : Matrix (G.NormalizedWeightCoordinates dep) (G.NormalizedWeightCoordinates dep) (witt_vector_ring p) :=
  Matrix.of (G.exists_fraction_of_adjoin_eq dep y fun a => Pi.single a 1)

def witt_coordinate_pairing (dep : ι → ℕ) : G.NormalizedWeightCoordinates dep → G.NormalizedWeightCoordinates dep → witt_vector_ring p := fun a => Pi.single a 1
end ObservableFiltrationHypotheses

def prime_residue_field_condition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] {ι A : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → witt_vector_ring p) (w : G.NormalizedWeightCoordinates dep → A → witt_vector_ring p),
    IntegralDifferentialBasis (witt_weight_matrix dep y) ∧ Matrix.of (G.exists_fraction_of_adjoin_eq dep y w) = witt_weight_matrix dep y * Matrix.of w

def tendsto_step_eval_valuation : Prop := ∀ {α L : Type} [CompleteValuedLattice L] (x : BoundedLatticePairs α) (f : α → Mri_100 L) (b : α → ℝ),
  Tendsto (fun ε => Con_101.val (x.eval fun a => (f a).step (b a - ε))) (𝓝[>] 0)
    (𝓝 (Con_101.val (x.eval fun a => (f a).step (b a))))

def lattice_eval_val_eq_of_step_comparison : Prop := ∀ {α L : Type} [CompleteValuedLattice L] (x : BoundedLatticePairs α) (f g : α → Mri_100 L) (b : α → ℝ),
  (∀ ε > 0, ∃ Θ : LatticeHom L L, (∀ u, Con_101.val (Θ u) = Con_101.val u) ∧
    x.box_parametrization_principle fun a => ∀ c, Θ ((f a).step c) ≤ (g a).step (c - ε) ∧ (g a).step c ≤ Θ ((f a).step (c - ε))) →
  Con_101.val (x.eval fun a => (f a).step (b a)) = Con_101.val (x.eval fun a => (g a).step (b a))

def weighted_residue_eval_val_eq : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n)
  (ξ : local_measure_index W n) (κ : ℝ) (l : ℝ≥0) {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  (dep : ι → ℕ) (Z : A → characteristic_locus → ZMod (p ^ n)) (w : G.NormalizedWeightCoordinates dep → A → witt_vector_ring p) (σ : ℝ) (x : BoundedLatticePairs (G.WeightedResidueData dep (ι → witt_vector_ring p))),
    ExactFibreBounds ζ ξ κ l → siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis (Matrix.of w) →
    ∃ E : G.NormalizedWeightCoordinates dep → characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 (fun ω α => E α ω) ∧
      Con_101.val (x.eval (weighted_residue_subobject ξ Z w σ)) = Con_101.val (x.eval (weighted_residue_subobject ξ E (witt_coordinate_pairing dep) σ))

def weighted_residue_eval_valuation_eq : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n)
  (ξ : local_measure_index W n) (κ : ℝ) (l : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (E E' : G.NormalizedWeightCoordinates dep → characteristic_locus → ZMod (p ^ n)) (σ : ℝ) (x : BoundedLatticePairs (G.WeightedResidueData dep (ι → witt_vector_ring p))),
    ExactFibreBounds ζ ξ κ l → siegel_uniformization_1 (fun ω α => E α ω) → siegel_uniformization_1 (fun ω α => E' α ω) →
    Con_101.val (x.eval (weighted_residue_subobject ξ E (witt_coordinate_pairing dep) σ)) = Con_101.val (x.eval (weighted_residue_subobject ξ E' (witt_coordinate_pairing dep) σ))

end w_arith.AllDegreesForm_1.CMFieldProperties_1
