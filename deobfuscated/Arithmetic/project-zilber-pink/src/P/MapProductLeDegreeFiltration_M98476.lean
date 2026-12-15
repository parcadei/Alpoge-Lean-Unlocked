module
public import P.PeriodUniformization_M74610
public import P.WeightedIncidenceOperator_M91876
public import P.FiniteResidueFamilyBound_M07498
public import P.ExistsFiniteFiberOffExceptionalSet_M49581
public import P.FieldRangeLeOfRatiosGenerate_M75980
public import P.ExistsColumnChoiceForDetProduct_M70893

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def ultrascale_ball_index (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) : ℕ := ceil_sq_mul_sq (g.β * sc.T ^ 2) sc.T

namespace NumberFieldScaleData
variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
  {N : ℕ} [NeZero N] {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (Alg_100 γ)]
  (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100)

def R₀ : ℕ := ⌈2 * integer_index_set.fin_100 * sc.T ^ 4⌉₊ + 4

def IsBoundedIndependentPresentation : ℝ := family_scale sc.n integer_index_set.b

def D₁ : ℝ := profile_comparison_1 sc.n (integer_index_set.b (none, integer_index_set.τ)) (integer_index_set.b (some (.inr integer_index_set.j), integer_index_set.τ))

def map_111 (t : ℝ) (A₀ : Finset (σ₀ ⊕ σ₁)) : ℝ :=
  t * ∑ τ', weight_family_integral sc.n (integer_index_set.b (some (.inr integer_index_set.j), τ')) +
    ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((integer_index_set.b (none, integer_index_set.τ) m μ : ℝ) - integer_index_set.b (some (.inr integer_index_set.j), integer_index_set.τ) m μ) * min t μ / μ) +
    t * ∑ γ ∈ A₀, ∑ τ', weight_family_integral sc.n (integer_index_set.b (some γ, τ'))

end NumberFieldScaleData

structure PairedUltrafilterData {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
    {N : ℕ} [NeZero N] {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (Alg_100 γ)]
    (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100) (F : Finset (𝓞 L)) where
  k : ℕ
  hk : k = ⌈sc.T ^ 60⌉₊
  cN : Fin k → ℤ
  injectivity_proof_eq : Function.Injective cN
  place_bounds : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1
  placewise_bound : ∀ v, ((cN v : 𝓞 L)) ∉ F
  D : weighted_atlas_transform.Data_1 w.W.M k
  hg : ∀ v, D.g v = toF (weighted_incidence_operator ((cN v : 𝓞 L)))
  hR : ∀ v, D.R v = integer_index_set.R₀
  err : ℝ
  error_bound_nonneg : 0 ≤ err
  valuation_derivation_change_le : err ≤ g.β ^ 2 * sc.T ^ 30
  nonzero_proof_eq : ∀ v, (k : ℝ) ^ 2 * isi_100 (D.z v) ^ 2 ≤ (k : ℝ) ^ 2 * integer_index_set.IsBoundedIndependentPresentation + err
  norm_eq_shifted_matrix_norm : (k : ℝ) ^ 2 * integer_index_set.IsBoundedIndependentPresentation - 2 * k * integer_index_set.D₁ - err ≤ isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2
  index_le_of_coeff_not_dvd : D.exi_107.coefficient_bound_of_algebraic_independence ≤ k * integer_index_set.D₁ + err
  card_transporter_mul_card_le : 3 * isi_100 (D.exi_107.exi_113 (0, 1)) ≤ err
  square_proof_eq : Real.sqrt integer_index_set.IsBoundedIndependentPresentation ≤ g.β * sc.T ^ 3
  neg : ∀ matrix_reindex_condition : FilteredNilpotentGenerators, isi_100 (matrix_reindex_condition.top w.W) ^ 2 ≤ 3 * sc.T →
    -(k * sum_weight_family_integrals sc.n integer_index_set.b) - err / (g.β * sc.T ^ 2) ≤ ∑ v, matrix_family_bilinear_form (D.z v) (matrix_reindex_condition.exi_106 w.W)
  galois_compatibility_1 : ∀ u : 𝓞 L, (∀ v, integer_index_set.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ t : ℝ, 1 ≤ t → t ≤ g.β * sc.T ^ 2 →
    ∀ (Θ : Type) [Fintype Θ] [DecidableEq Θ], (Fintype.card Θ : ℝ) ≤ Real.exp (2 * sc.T) →
    ∀ (Z : characteristic_locus → Θ), siegel_uniformization_1 Z → ∀ κ : Θ → 𝓞 L,
      thi_100 (fun o => κ (Z o) ≠ integer_index_set.V none o + u * integer_index_set.V (some (.inr integer_index_set.j)) o) ≤ (sc.T ^ 901)⁻¹ →
    ∀ A₀ : Finset (σ₀ ⊕ σ₁), Sum.inr integer_index_set.j ∉ A₀ → (∀ γ ∈ A₀, observable_relation (integer_index_set.U γ) Z) →
      ∃ y : w.W.M.F, is_bounded_integral_filtration y (ultrascale_ball_index sc g) ∧ dist y (t.toNNReal • witt_lift_matrix_condition w.W Z) ≤ 3 ∧
        k * integer_index_set.map_111 t A₀ - 2 * err ≤ D.exi_107.matrix_action_weight (toF (weighted_incidence_operator (integer_index_set.τ • u))) y (ultrascale_ball_index sc g)
  galois_compatibility_4 : ∀ t : ℝ, 1 ≤ t → t ≤ g.β * sc.T ^ 2 →
    ∀ (Θ : Type) [Fintype Θ] [DecidableEq Θ], (Fintype.card Θ : ℝ) ≤ Real.exp (2 * sc.T) →
    ∀ (Z : characteristic_locus → Θ), siegel_uniformization_1 Z → ∀ κ : Θ → 𝓞 L,
      thi_100 (fun o => κ (Z o) ≠ integer_index_set.V (some (.inr integer_index_set.j)) o) ≤ (sc.T ^ 901)⁻¹ →
    ∀ A₀ : Finset (σ₀ ⊕ σ₁), Sum.inr integer_index_set.j ∉ A₀ → (∀ γ ∈ A₀, observable_relation (integer_index_set.U γ) Z) →
      ∃ y : w.W.M.F, is_bounded_integral_filtration y (ultrascale_ball_index sc g) ∧ dist y (t.toNNReal • witt_lift_matrix_condition w.W Z) ≤ 3 ∧
        k * integer_index_set.map_111 t A₀ - 2 * err ≤ D.exi_107.matrix_action_weight (projective_point_matrix (OnePoint.infty : OnePoint L)) y (ultrascale_ball_index sc g)
  fixed_point_eq : ∀ u : 𝓞 L, (∀ v, integer_index_set.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ V₀ : characteristic_locus → 𝓞 L, Loc V₀ → thi_100 (fun o => V₀ o ≠ integer_index_set.V none o + u * integer_index_set.V (some (.inr integer_index_set.j)) o) ≤ sc.τ / 4 →
    ∀ x : w.W.M.F, w.galois_approximation_condition sc integer_index_set.a (fun α => α.elim V₀ fun γ => w.conjugate_integer_family 1 (integer_index_set.U γ)) x →
      dist (((k : ℝ≥0))⁻¹ • (D.exi_107.exi_113 ((((integer_index_set.τ • u : 𝓞 L)) : L), 1)).exists_maximal_ideal_of_valuation) (integer_index_set.fin_100.toNNReal • x) ≤
        g.β / sc.T ^ 9
  fiber_eq_1 : ∀ x : w.W.M.F,
    w.galois_approximation_condition sc (integer_index_set.a ∘ @Equiv.swap _ (Classical.decEq _) (none, integer_index_set.τ) (some (.inr integer_index_set.j), integer_index_set.τ)) integer_index_set.V x →
      dist (((k : ℝ≥0))⁻¹ • (D.exi_107.exi_113 (1, 0)).exists_maximal_ideal_of_valuation) (integer_index_set.fin_100.toNNReal • x) ≤ g.β / sc.T ^ 9
  mean : ∀ q : L × L, q ≠ 0 → |(D.exi_107.exi_113 q).mul_volume_ball_le_lintegral_of_circle_average| ≤ k * g.β / sc.T ^ 100

end com_125.Field.Quantitative_1
