import P.PolynomialAtlasHypotheses_M38138
import P.EventualResidueModel_M46456

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.G
open Ari_102 Ari_102.number_field_zeta_condition
open Ari_102.Pri_101 (BoundedLatticePairs determinant_product_equations RationalUltrascale)

def determinant_product_condition_3 (X : determinant_product_equations) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) {V : Type}
    (𝒲 : List (BoundedLatticePairs (SevenIndexConstraint ι V) × BoundedLatticePairs (SevenIndexConstraint ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) → (∀ q ∈ 𝒲, q.1.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k) ∧ q.2.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k)) → 0 < η →
    ∃ (s : RationalUltrascale) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p)
      (ζ : number_field_zeta_condition.IndependentSum W n) (σ : ℝ) (E : NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)) (y : V → ι → ℤ),
      X p W n ζ (σ ^ 2) → PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      v₀ ≤ weighted_residue_sum s ζ E σ ∧ ∀ q ∈ 𝒲,
        |Con_101.rel (residue_weighted_subobject s ζ E σ y q.1) (residue_weighted_subobject s ζ E σ y q.2) - weighted_residue_sum s ζ E σ * bounded_complexity_of_uniform_implication p dep (s.N * σ) y q.1 q.2|
          ≤ η * weighted_residue_sum s ζ E σ

def determinant_product_condition_1 (X : determinant_product_equations) : Prop :=
  ∀ (R : UltrafilterScale) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0), Nonempty ι →
    (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) → Nonempty (WeightedResidueLattice dep X R τ)
def determinant_product_condition (X : determinant_product_equations) : Prop := (∀ R : UltrafilterScale, 0 < R.n → Nonempty (Pri_101.EventualResidueModel X R)) → determinant_product_condition_1 X

def determinant_congruence_condition (X : determinant_product_equations) : Prop :=
  ∀ (R : UltrafilterScale) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : WeightedResidueLattice dep X R τ) (k : ℕ)
    {V : Type} (Y : V → ι → prime_measure_index_1) (𝒲 : List (BoundedLatticePairs (SevenIndexConstraint ι V) × BoundedLatticePairs (SevenIndexConstraint ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l) → (∀ v, BoundedAdjointLattice R τ (Y v)) →
    (∀ q ∈ 𝒲, q.1.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k) ∧ q.2.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k)) → 0 < η →
    ∃ s : RationalUltrascale, ∀ᶠ p in R.prime_scale_filter, ∃ ℓ > 0, ∀ q ∈ 𝒲,
      |Con_101.rel (W.eval s Y q.1) (W.eval s Y q.2) - ℓ * bounded_complexity_of_uniform_implication (p.2 : ℕ) dep (s.N * W.σ p) (fun v l => Y v l p.1) q.1 q.2|
        ≤ η * ℓ
def determinant_product_lift_condition (X : determinant_product_equations) : Prop := determinant_product_condition_3 X → determinant_congruence_condition X

def residue_index_sequence {ι V : Type} (Y : V → ι → prime_measure_index_1) (z : V) (ϖ : ι) : ℕ → ℕ := fun i => (Y z ϖ i).toNat

def determinant_system_condition (X : determinant_product_equations) : Prop :=
  ∀ (R : UltrafilterScale) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : WeightedResidueLattice dep X R τ) (s : RationalUltrascale)
    (k : ℕ) {V : Type} (Y : V → ι → prime_measure_index_1) (o : V) (small : Set V) (r : WeightedFiniteSupport ι V),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) →
    (∀ v, BoundedAdjointLattice R τ (Y v)) → Y o = 0 → (∀ v ∈ small, ultrafilter_scale_condition R (Y v)) →
    r.S.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k) → (r.K o).box_parametrization_principle (fun a => a.AffineRelationSystem k ∧ a.GeneratedFunctionAlgebra small) →
    (∀ l, r.ω l = τ l ∨ r.ω l = 0 ∧ Y r.z l = 0) →
    (∀ f ∈ r.pl, dep f.ϖ = 1 ∧ 0 ≤ f.g ∧ (∀ i, 0 < Y r.z f.ϖ i) ∧ (PadicComplexValuation.fin (residue_index_sequence Y r.z f.ϖ)).AffineRelationSystem R ∧
      0 < (PadicComplexValuation.fin (residue_index_sequence Y r.z f.ϖ)).depth R ∧ 2 * (PadicComplexValuation.fin (residue_index_sequence Y r.z f.ϖ)).depth R < τ f.ϖ) →
    r.pl.Pairwise (fun f f' => (PadicComplexValuation.fin (residue_index_sequence Y r.z f.ϖ)).places_coprime R (.fin (residue_index_sequence Y r.z f'.ϖ))) →
    ((r.pl.map fun f => (PadicComplexValuation.fin (residue_index_sequence Y r.z f.ϖ)).depth R * f.g).sum - r.γ) *
        Con_101.rel (W.eval s Y r.S) (W.eval s Y (r.K o)) ≤
      (r.pl.map fun f => (PadicComplexValuation.fin (residue_index_sequence Y r.z f.ϖ)).depth R * f.g *
        (Con_101.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          Con_101.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))).sum

def has_point_coordinates (T : FiniteVariableData) (J : ℝ) (y : T.V → T.ι → ℤ) (M : ℤ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
    T.prime_coordinate_estimate_2 p N y fun v l => derivation_finset_prod (y v l) / J
def modular_variable_condition (T : FiniteVariableData) : Prop :=
  ∀ (J : ℕ → ℝ) (y : ℕ → T.V → T.ι → ℤ) (M : ℕ → ℤ),
    (∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i) ∧ M i ≠ 0 ∧ derivation_finset_prod (M i) ≤ T.k * J i) → ∃ i, has_point_coordinates T (J i) (y i) (M i)

def determinant_product_residue_condition_1 (X : determinant_product_equations) : Prop := determinant_product_condition_1 X → determinant_congruence_condition X → determinant_system_condition X → ∀ T : FiniteVariableData, T.AdmissibleHeightParameters → modular_variable_condition T

end w_arith.G
