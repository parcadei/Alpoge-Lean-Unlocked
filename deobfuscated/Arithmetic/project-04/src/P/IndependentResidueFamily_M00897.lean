import P.IterateGrowthBounds_M33989
import P.WeightedSequenceRelations_M45545
import P.IntermediateFieldAlgebraicityCondition_M78811
import P.IntegralMatrixHypotheses_M67406

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.V
open IntermediateField GT ValuedFieldExtensions_6 Submodule Set Filter Module
open UniformBounds_1 hiding IntegralMatrixHypotheses
open UniformPoints_1.W (auxiliary_matrix_minor AdicFiberLiftingHypotheses)
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility)
open ValuedFieldExtensions_3.valuation_tuple_relation (CompatibleLieCongruences CompatibleValuationFamily)
open Fintype (card)
open DynamicalSetting_1 (base_field)
def directional_polynomial_function_condition (d : ℕ) (p : ℕ → ℕ → Prop) : Prop := ∃ C : ℕ → ℕ, (∀ s, C s ≤ AdicFiberLiftingHypotheses 6 (100 ^ d) s) ∧ ∀ s, p s (C s)
abbrev fif_100 {τ α : Type} [Fintype τ] (t : τ → α) : Fin (card τ) → α := t ∘ (Fintype.equivFin τ).symm
section
variable {Ω R τ κ : Type} [Field Ω] [Field R] [Algebra base_field Ω] [Algebra Ω R] [Algebra base_field R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (W : CompatibleLieCongruences base_field) (t : τ → Ω) (y : κ → R) (D : κ → Derivation Ω R R)
def IndependentResidueFamily (s m : ℕ) (F : ℕ → Set R) : Prop := (∀ p, ∀ g ∈ F p, g ∈ ThetaAdditionLaw D m ∧ g ∈ W R p) ∧ ∀ (I : Type) [Fintype I] [DecidableEq I], embedding_family_condition base_field Ω R I fun L _ _ _ _ ι => ∃ M : Submodule base_field L, M.FG ∧
  (∀ g ∈ M, Num_100 base_field t y ι m ((card τ + 1) * m) (fif_100 t) g ∧ g ∈ ∏ i, (ThetaAdditionLaw D m).map (ι i).toLinearMap) ∧ ∀ᶠ p in InseparableResidueComparison, p % s = 1 → finite_index_span_condition W ι p (F p) M
end
def theta_differential_span_certificate_condition : Prop := uniform_local_cover_condition fun Ω R _ _ _ _ _ _ y D => ∀ (ι : Type) [Fintype ι] (z : ι → R), ∀ l > 0, ∀ g ≠ (0 : R), GeneralType_1 Ω R → (∀ a ∈ insert 1 (range z), g * a ∈ ThetaAdditionLaw D l) → ∃ e, ∀ J, ∃ (M : ℕ) (x : Fin M → R) (θ : R) (N : ℕ),
  PadicComplexRealization Ω y (D ·) x θ (e + l * J) N ∧ span Ω (insert 1 (range z)) ^ J ≤ map_aeval_eq_zero_of_ker_le Ω x
def algebraic_ratio_approximation : Prop := UniformBounds_1.derivation_tower_condition base_field fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, CompatibleValuationFamily W → ∀ M (x : Fin M → R) θ e N, PadicComplexRealization Ω y (D ·) x θ e N → let m := e * (card κ + 2) + 1
  ∃ F, IndependentResidueFamily W t y D m m F ∧ ∀ p, ∀ g ∈ span Ω {θ ^ (card κ + 2)} * map_aeval_eq_zero_of_ker_le Ω x, g ∈ W R p → g ∈ F p
def extension_valuation_hypothesis : Prop := UniformBounds_1.derivation_tower_condition base_field fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, CompatibleValuationFamily W → ∀ (z : Option κ → R), ∀ l > 0, ∀ g ≠ (0 : R), IsTranscendenceBasis base_field (Sum.elim (algebraMap Ω R ∘ t) (z ∘ some)) →
  (∀ a ∈ insert 1 (range z), g * a ∈ ThetaAdditionLaw D l) → ∃ s > 1, ∃ F, IndependentResidueFamily W t y D s ((card κ + 2) ^ 2 * (l + 1) + 1) F ∧
    ∀ᶠ p in InseparableResidueComparison, p % s = 1 → ∃ h ∈ F p, derivation_residue_set (W R p) h ≠ 0 ∧ ∀ i, ∃ g ∈ F p, derivation_residue_set (W R p) g = derivation_residue_set _ h * derivation_residue_set _ (z i)
def monodromy_comparison_condition (k : Type) [Field k] (Q : ℕ) : Prop := UniformBounds_1.derivation_tower_condition k fun Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D => ∃ m > 0, m ≤ 2 ^ 2 ^ (card κ + 14) ∧ ∃ (r : ℕ) (ψ : Fin r → R), embedding_family_condition_1 Ω ψ ∧ (∀ i, ψ i ∈ ThetaAdditionLaw D m) ∧
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), embedding_family_condition k Ω R (Λ × Fin r) fun _ _ _ _ _ ι => Num_100 k t y ι m ((Q + card τ + 1) * m) (fif_100 t) (g • exists_integral_commutator_expansion ψ ι)
def monodromy_comparison_of_valuation_extension : Prop := ValuedFieldPolynomials_2.weighted_sequence_valuation_extension_condition → monodromy_comparison_condition base_field 0
def differential_valuation_polynomial_condition : Prop := monodromy_comparison_condition base_field 0 → ∀ (k : Type) [Field k] [Algebra base_field k] (Q : ℕ), extension_valuation_condition base_field k → Algebra.trdeg base_field k ≤ Q → monodromy_comparison_condition k Q
def PolynomialExpressionBound (k : Type) {K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] (s : ℕ) (z : σ → K) : Prop := card σ ≤ s ∧ IsTranscendenceBasis k z ∧ finrank (adjoin k (range z)) K ≤ s ∧
  ∃ θ : K, adjoin k (insert θ (range z)) = ⊤ ∧ auxiliary_matrix_minor k z s ![θ]
def valued_field_tower_condition_1 : Prop := directional_polynomial_function_condition 1 fun s C => uniform_local_cover_condition fun k K _ _ _ _ _ _ z D => PolynomialExpressionBound k s z → ∀ m ≤ s, finrank k (ThetaAdditionLaw D m) ≤ C ∧ ∀ g g', PairedRepresentationBounds D m (fun O => ht z O ^ s) g → PairedRepresentationBounds D m (fun O => ht z O ^ s) g' → auxiliary_matrix_minor k z C ![g / g']
def intermediate_field_valuation_principle_3 : Prop := directional_polynomial_function_condition 1 fun s C => lie_valuation_induction fun k K _ _ _ => ∀ (σ : Type) [Fintype σ] (z u : σ → K), PolynomialExpressionBound k s z → IsTranscendenceBasis k u → auxiliary_matrix_minor k z s u → ∃ (p : MvPolynomial σ k) (θ : K) (χ : Polynomial (adjoin k (range u))),
  p ≠ 0 ∧ p.totalDegree ≤ C ∧ adjoin (adjoin k (range u)) {θ} = ⊤ ∧ auxiliary_matrix_minor k u C z ∧ ∀ O : ValuationSubring K, Over k O → (∀ i, u i ∈ O) → O.valuation (MvPolynomial.aeval u p) = 1 → SplitInvariantFrame O θ χ
def modular_matrix_hypothesis_1 : Prop := directional_polynomial_function_condition 1 fun s C => differential_certificate_induction fun k _ => UniformBounds_1.derivation_tower_condition k fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ => PolynomialExpressionBound k s (Sum.elim (algebraMap Ω R ∘ t) y) → PolynomialExpressionBound Ω s y ∧ ∀ (I : Type) [Fintype I] [Nonempty I], card I ≤ s →
  ∀ (A : Set τ) [Fintype ↥Aᶜ], embedding_family_condition (adjoin k (t '' A)) Ω R I fun _ _ _ _ _ ι => PolynomialExpressionBound (adjoin k (t '' A)) C (Z (fun i : ↥Aᶜ => t i) y ι)
def twisted_mul_iterate (k : Type) [Field k] (s : ℕ) : Prop := UniformBounds_1.derivation_tower_condition k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => PolynomialExpressionBound k s (Sum.elim (algebraMap Ω R ∘ t) y) → ∃ n > 0, n ≤ AdicFiberLiftingHypotheses 6 (100 ^ 3 * (s + 1)) s ∧
  embedding_family_condition k Ω R (Fin n) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, GeneralType_1 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
def number_field_polynomial_height_condition_6 : Prop := differential_certificate_induction fun k _ => ∀ s, monodromy_comparison_condition k s → twisted_mul_iterate k s
def rational_trace : Prop := ValuedFieldPolynomials_2.weighted_sequence_valuation_extension_condition → monodromy_comparison_of_valuation_extension → differential_valuation_polynomial_condition → number_field_polynomial_height_condition_6 → intermediate_field_algebraicity_condition
end UniformPoints_1.V
