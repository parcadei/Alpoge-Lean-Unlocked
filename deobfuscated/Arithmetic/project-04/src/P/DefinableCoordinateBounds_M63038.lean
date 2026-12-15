import P.ExistsSubstHomPreservingConstant_M19671
import P.WeightedSequenceRelations_M45545
import P.SubgroupGrowthCondition_M36075
import P.ProjectiveSpecializationBound_M89480

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.S
open MvPolynomial IntermediateField Set GT Module
open UniformBounds_1 (uniform_hypersurface_condition lie_valuation_induction valuative_chart_principle extension_valuation_condition IndependentTriple)
open UniformBounds_1.GeneralPosition_1 (CutOutInWeight_1)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing)
open Fintype (card)
def intermediate_polynomial_principle : Prop := lie_valuation_induction fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] (x : ι → K) (g : ι → MvPolynomial ι k) δ, adjoin k (range x) = ⊤ → (∀ i, (g i).totalDegree ≤ δ) →
  (AlgebraicIndependent k fun i => aeval x (g i)) → finrank (adjoin k (range fun i => aeval x (g i))) K ≤ (δ + 1) ^ card ι
def square_corner_polynomial_hypothesis : Prop := uniform_hypersurface_condition fun k _ => ∀ (ι : Type) [Fintype ι] δ (T : Set (MvPolynomial ι k)), (∀ A ∈ T, A.totalDegree ≤ δ) → let X := {x : ι → k | ∀ A ∈ T, eval x A = 0}
  {x ∈ X | ∃ q, eval x q ≠ 0 ∧ ∀ x' ∈ X, eval x' q ≠ 0 → x' = x}.encard ≤ ((δ + 1) ^ card ι : ℕ)
def bounded_irreducible_cover_of_zero_set : Prop := uniform_hypersurface_condition fun k _ => ∀ (ι : Type) [Fintype ι] δ (T : Set (MvPolynomial ι k)), (∀ A ∈ T, A.totalDegree ≤ δ) → ∃ 𝒵 : Set (Set (ι → k)), 𝒵.encard ≤ ((2 * δ + 4) ^ card ι : ℕ) ∧
  ⋃₀ 𝒵 = {x | ∀ A ∈ T, eval x A = 0} ∧ ∀ Z ∈ 𝒵, DynamicalSetting_1.Irred_1 univ Z
def field_tower_property (p : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (N : ℕ), ℕ → (Fin N → L) → Prop) : Prop := uniform_hypersurface_condition fun k _ => ∀ (L : Type) [Field L] [Algebra k L] N δ (X : Set (Fin N → k)) (ξ : Fin N → L),
  CutOutInWeight_1 δ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (range ξ) = ⊤ → p k L N δ ξ
def definable_total_degree_le (k : Type) {L σ : Type} [Field k] [Field L] [Algebra k L] (w : Option σ → L) : ℕ := (minpoly (adjoin k (range (w ∘ some))) (w none)).natDegree
def principal_relation_ideal_degree_bound : Prop := field_tower_property fun k _ _ _ _ N δ ξ => ∀ c ≥ δ, ∀ (σ : Type) [Fintype σ] (a : Option σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k), let w := fun o => aeval ξ (a o) / aeval ξ b
  (∀ o, (a o).totalDegree ≤ c) → b.totalDegree ≤ c → AlgebraicIndependent k (w ∘ some) → ¬ AlgebraicIndependent k w →
    ∃ R, eval_eq_zero_of_mapped_theta_vanishing k w = Ideal.span {R} ∧ R.degreeOf none = definable_total_degree_le k w ∧ R.totalDegree ≤ (N + 1) * (c + 2) ^ N
def intermediate_polynomial_hypothesis_3 : Prop := ValuedFieldPolynomials_2.weighted_sequence_valuation_extension_condition → field_tower_property fun k L _ _ _ N δ ξ => ∀ (W : Type) [Field W] [Algebra k W], GeneralType_1 k W → Nonempty (W →ₐ[k] L) → ∃ d ≤ N, ∃ w : Option (Fin d) → W,
  IsTranscendenceBasis k (w ∘ some) ∧ adjoin k (range w) = ⊤ ∧ ∀ j : W →ₐ[k] L, ∃ (a : Option (Fin d) → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
    (∀ o, (a o).totalDegree ≤ (δ + 2) ^ 2 ^ (N + 16)) ∧ b.totalDegree ≤ (δ + 2) ^ 2 ^ (N + 16) ∧ aeval ξ b ≠ 0 ∧ ∀ o, j (w o) = aeval ξ (a o) / aeval ξ b
def definable_coordinate_bounds {k L ρ σ : Type} [Field k] [Field L] [Algebra k L] [Fintype ρ] (β : ρ → L) (c : Option σ → ρ → k) (o : σ) : L := (∑ l, c (some o) l • β l) / ∑ l, c none l • β l
def general_type_transfer_of_coordinate_bounds : Prop := valuative_chart_principle fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed k → extension_valuation_condition k K → IndependentTriple F j → ∀ (π ρ σ : Type) [Fintype π] [Fintype ρ] [Fintype σ] (β : ρ → K) (i : Option (Option σ) → ρ → π) (p : π → k) (η : π → F),
  let w := definable_coordinate_bounds β fun o l => p (i o l); let w' : Option σ → L := definable_coordinate_bounds (j ∘ β) fun o l => η (i o l); adjoin k (range η) = ⊤ → eval_eq_zero_of_mapped_theta_vanishing k η ≤ eval_eq_zero_of_mapped_theta_vanishing k p → ∑ l, p (i none l) • β l ≠ 0 → AlgebraicIndependent k (w ∘ some) → ¬ AlgebraicIndependent F w' → definable_total_degree_le F w' ≤ definable_total_degree_le k w →
    GeneralType_1 k (adjoin k (range w)) → GeneralType_1 F (adjoin F (range w'))
def hypersurface_adjoined_field_image_subsingleton : Prop := uniform_hypersurface_condition fun k _ => ∀ (L π ρ σ : Type) [Field L] [Algebra k L] [Fintype π] [Fintype ρ] [Fintype σ] (β : ρ → L) (i : Option (Option σ) → ρ → π) (R : MvPolynomial (Option σ) (MvPolynomial π k))
  (Z : Set (π → k)), let w := fun p : π → k => definable_coordinate_bounds β fun o l => p (i o l); extension_valuation_condition k L → DynamicalSetting_1.Irred_1 univ Z → (∀ p ∈ Z, ∑ l, p (i none l) • β l ≠ 0 → aeval (w p) (map (eval p) R) = 0) →
    ((fun p => adjoin k (range (w p))) '' {p ∈ Z | ∑ l, p (i none l) • β l ≠ 0 ∧ map (eval p) R ≠ 0 ∧ AlgebraicIndependent k (w p ∘ some) ∧ R.degreeOf none ≤ definable_total_degree_le k (w p) ∧
      GeneralType_1 k (adjoin k (range (w p)))}).Subsingleton
def PadicIsometricAction : Prop := ValuedFieldPolynomials_2.weighted_sequence_valuation_extension_condition → field_tower_property fun k L _ _ _ N δ _ => {W : IntermediateField k L | GeneralType_1 k W}.encard ≤ (2 ^ (δ + 2) ^ 2 ^ (2 * N + 24) : ℕ)
def TM : Prop := ValuedFieldPolynomials_2.weighted_sequence_valuation_extension_condition → UniformBounds_1.PrimitiveElementPresentation → PadicIsometricAction → ValuedFieldPolynomials_2.subgroup_growth_polynomial_condition
def fin_110 : Prop := ValuedFieldPolynomials_2.weighted_sequence_valuation_extension_condition → ValuedFieldPolynomials_2.subgroup_growth_polynomial_condition → ValuedFieldPolynomials_2.intermediate_field_polynomial_condition_20
end UniformPoints_1.S
