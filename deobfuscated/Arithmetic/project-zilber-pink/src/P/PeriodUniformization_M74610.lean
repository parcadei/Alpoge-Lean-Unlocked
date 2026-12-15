module
public import P.InvariantPairApproximation_M30483
public import P.GeneratedAlgebraOfIdealBounds_M44901
public import P.FiniteUnionLeSum_M19182
public import P.PeriodUniformization_M53389
public import P.WeightedIncidenceOperator_M91876

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace FlatUltrafilterModel
variable (w : FlatUltrafilterModel L)

def PeriodUniformization {ν : Type} [Fintype ν] (ω : indexed_polynomial_family_parameter_condition) (n : ℕ) (ε e τ : ℝ) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (V : ν → characteristic_locus → 𝓞 L) (x : w.W.M.F) : Prop :=
  ω.hol_101 ε fun P => ∀ E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_approximation_1 P n τ E V →
    dist (w.dist_le_of_rare_residue_error P x) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n a E) ≤ e

end FlatUltrafilterModel

structure NumberFieldScaleData (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (c : ℕ) (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (h_arg_11094 h_arg_10458 : Type) [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
    (N : ℕ) [NeZero N] (Alg_100 : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (Alg_100 γ)] where
  j : σ₁
  τ : L ≃ₐ[ℚ] L
  card : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T
  a : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0
  concatenate_intervals : ∀ i, nonnegative_function_family_bound sc.n (a i)
  scaled_pair_bound : ∀ i, g.is_ball_bound (a i)
  le_one : ∀ i m μ, a i m μ ≤ 1
  fin_100 : ℝ
  beta_le_mul : g.β ≤ fin_100
  le_scaled_bound : fin_100 ≤ g.β * sc.T ^ 2
  int : ∀ m μ, a (some (.inr j), τ) m μ ≤ a (none, τ) m μ ∧ a (none, τ) (m + 1) μ ≤ a (some (.inr j), τ) m μ
  field_tower_derivation_property_of_uniformity : ∀ m μ, (a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ ≠ 0 →
    g.β / sc.T ^ 2 ≤ fin_100 * ((a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ) ∧
    fin_100 * ((a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ) ≤ μ
  eq : ∀ τ', τ' ≠ τ → a (none, τ') = a (some (.inr j), τ')
  X : characteristic_locus → mem_of_coordinate_extension w.D N
  T₀ : characteristic_locus → h_arg_11094
  T₁ : characteristic_locus → h_arg_10458
  mem_family : (Fintype.card h_arg_11094 : ℝ) ≤ Real.exp sc.T
  local_condition_1 : (Fintype.card h_arg_10458 : ℝ) ≤ Real.exp sc.T
  eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 fun o => (X o, T₀ o, T₁ o)
  U : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)
  uniform_comparison : ∀ γ, siegel_uniformization_1 (U γ)
  initial_bound_eq : ∀ a, observable_relation (U (.inl a)) T₀
  random_variable_refl : ∀ b, observable_relation (U (.inr b)) T₁
  uniform_power_bounds : ∀ γ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Alg_100 γ ∧ (Fintype.card w.D : ℝ) * Real.log (Alg_100 γ) ≤ sc.T
  local_galois_condition : ∀ P ∈ sc.ω.S, ∃ E : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
    w.prime_power_approximation_1 P sc.n (sc.τ / 4) E (fun γ => w.conjugate_integer_family 1 (U γ))
  index_bounds : (Alg_100 (.inr j) : ℝ) * sc.T ^ c ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T

namespace NumberFieldScaleData
variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
  {N : ℕ} [NeZero N] {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (Alg_100 γ)]
  (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100)

def V : Option (σ₀ ⊕ σ₁) → characteristic_locus → 𝓞 L := fun α => α.elim (w.conjugate_integer_family 1 integer_index_set.X) fun γ => w.conjugate_integer_family 1 (integer_index_set.U γ)

def b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i m μ => integer_index_set.fin_100.toNNReal * integer_index_set.a i m μ

def NumberFieldApproximationData (lo hi : ℝ) : Prop :=
  ∀ m μ, (integer_index_set.a (none, integer_index_set.τ) m μ : ℝ) - integer_index_set.a (some (.inr integer_index_set.j), integer_index_set.τ) m μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi

end NumberFieldScaleData

def galois_field_bound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), w.ball_scale_condition c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (h_arg_11094 h_arg_10458 : Type) [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
      (N : ℕ) [NeZero N] (Alg_100 : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (Alg_100 γ)] (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100)
      (p : PadicComplexValuation L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → hi / lo ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      integer_index_set.NumberFieldApproximationData lo hi →
    ∀ (u u' : 𝓞 L), p.1.ι (integer_index_set.τ • u) = 0 → p.1.ι (integer_index_set.τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : characteristic_locus → 𝓞 L), Loc V₀ → Loc V₀' →
      thi_100 (fun o => V₀ o ≠ w.conjugate_integer_family 1 integer_index_set.X o + u * w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j)) o) ≤ sc.τ / 4 →
      thi_100 (fun o => V₀' o ≠ w.conjugate_integer_family 1 integer_index_set.X o + u' * w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.galois_approximation_condition sc integer_index_set.a (fun α => α.elim V₀ fun γ => w.conjugate_integer_family 1 (integer_index_set.U γ)) x →
      w.galois_approximation_condition sc integer_index_set.a (fun α => α.elim V₀' fun γ => w.conjugate_integer_family 1 (integer_index_set.U γ)) x' →
      dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (integer_index_set.fin_100.toNNReal • x)) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (integer_index_set.fin_100.toNNReal • x')) ≤ g.β / sc.T

end com_125.Field.Quantitative_1
