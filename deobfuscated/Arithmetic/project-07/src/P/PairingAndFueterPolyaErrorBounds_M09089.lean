import P.UniformLocalApproximationCondition_M62012
import P.ConstantH_M44363
import P.FilteredSpanBound_M60705

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.ConstantFamily_1
open Ari_102 Ari_102.number_field_zeta_condition
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)

def rational_ultrascale_bound {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) (s : RationalUltrascale) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (ζ : IndependentSum W n) (σ : ℝ)
    (E : G.NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
    Pri_101.BlockNormalForm ζ (σ ^ 2) → PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ G.weighted_residue_sum s ζ E σ ∧ ∀ x x' : BoundedLatticePairs (SevenIndexConstraint ι V), x.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k) → x'.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k) →
      Pri_101.prime_power_bound_condition.matrix_list_prod_bound x + Pri_101.prime_power_bound_condition.matrix_list_prod_bound x' ≤ k →
      |Con_101.rel (G.residue_weighted_subobject s ζ E σ y x) (G.residue_weighted_subobject s ζ E σ y x') - G.weighted_residue_sum s ζ E σ * bounded_complexity_of_uniform_implication p dep (s.N * σ) y x x'| ≤
        1 / k * G.weighted_residue_sum s ζ E σ

def prime_measure_condition_3 : Prop := G.PrimeResiduePrinciples → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (C ε : ℝ) (hε : 0 < ε), 0 ≤ C → dependency_measure_bound dep C 1 → ε ≤ 1 → 100 * ((o097893 dep : ℝ) + 1) * ε ≤ 1 →
  C * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : Pri_101.prime_power_bound_condition.HomogeneousEliminationData, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧
    P.AffineRelationSystem (Pri_101.prime_power_bound_condition.transform_germ_unique dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (Pri_101.prime_power_bound_condition.bounded_real_vectors (Pri_101.PolynomialElimination_2.RelationTerm dep) P.N)) →
  rational_ultrascale_bound dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

def prime_measure_condition_2 : Prop :=
  (∀ b : ℕ, 1 ≤ b → 0 ≤ pairing_bound_1 b ∧ pairing_bound_1 b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b) ∧
  ∀ b k : ℕ, 1 ≤ k → 0 < packing_coefficient_bound_1 b k ∧ packing_coefficient_bound_1 b k ≤ 1 ∧ 100 * ((b : ℝ) + 1) * packing_coefficient_bound_1 b k ≤ 1 ∧
    pairing_bound_1 b * k * packing_coefficient_bound_1 b k ≤ 1 / k

def pairing_and_fueter_polya_error_bounds : Prop := ∀ b n k : ℕ, 1 ≤ b → 1 ≤ n → 1 ≤ k →
  1 ≤ pairing_error_bound b n (packing_coefficient_bound_1 b k) ∧
  1 ≤ (comparisonConstant_1 b n k : ℝ) * (packing_coefficient_bound_1 b k / pairing_error_bound b n (packing_coefficient_bound_1 b k)) ∧
  pairing_error_bound b n (packing_coefficient_bound_1 b k) ≤ comparisonConstant_1 b n k ∧
  1 ≤ (comparisonConstant_1 b n k : ℝ) * (fueter_polya_error_1 b n (packing_coefficient_bound_1 b k) / 2) ∧
  max (fueter_polya_error_2 b n (packing_coefficient_bound_1 b k)) (fueter_polya_error b n (packing_coefficient_bound_1 b k)) ≤ comparisonConstant_1 b n k
def local_measure_bound_2 : Prop := prime_measure_condition_2 → pairing_and_fueter_polya_error_bounds

def prime_measure_convergence : Prop := ∀ b b' n n' k k' : ℕ, b ≤ b' → n ≤ n' → k ≤ k' → comparisonConstant_1 b n k ≤ comparisonConstant_1 b' n' k'
def computable_comparison_constant_diagonal : Prop := Computable comparisonConstantDiagonal_1

end w_arith.E.ConstantFamily_1
