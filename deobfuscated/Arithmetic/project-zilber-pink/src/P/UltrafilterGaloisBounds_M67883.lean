module
public import P.GaloisNumberFieldCondition_M71675
public import P.FiniteBallBoundMono_M25350
public import P.DiscretizationIndexSpec_M37013
public import P.InvariantSiegelFamily_M42020

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def ball_scale_1 (g : FiniteSetWithZeroAndFinset) (T : ℝ) : ℝ := (g.β * T) ^ 3

abbrev place_index (p : PadicComplexValuation L) : ℕ := (p.1.P : ℕ)

def polynomial_size_2 (p : PadicComplexValuation L) : ℕ := prime_ideal_index L p.1.P (RingHom.ker p.1.ι)

abbrev local_coordinate_family (κ : Type) (Ps : Finset (PadicComplexValuation L)) (n : ℕ) : Type := κ ⊕ (Ps × κ × Fin (2 * n + 1))

def ball_index_weight {κ : Type} {Ps : Finset (PadicComplexValuation L)} (g : FiniteSetWithZeroAndFinset) (T : ℝ) (n : ℕ) (q : κ → ℕ) : local_coordinate_family κ Ps n → ℕ :=
  Sum.elim q fun x => scale_discretization_index (place_index x.1.1) (ball_scale_1 g T) n (q x.2.1) (x.2.2.1 + 1)

open Classical in
def conjugate_weight_family {κ : Type} {Ps : Finset (PadicComplexValuation L)} (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (n : ℕ) (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) :
    local_coordinate_family κ Ps n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0
  | (Sum.inl α, τ') => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals
  | (Sum.inr x, τ') => if σ = 1 then 0 else
      (truncated_geometric_transform g σ n (iA x.2.1) (is_term_binary_apply x.2.1) (ball_index_bound g (iA x.2.1) (place_index x.1.1)) (S x.2.1) (x.2.2.1 + 1) τ').concatenate_intervals

def place_coordinate_index {κ : Type} {Ps : Finset (PadicComplexValuation L)} {n : ℕ} (p : Ps) (j : ℕ) (α : κ) : local_coordinate_family κ Ps n :=
  if j = 0 then Sum.inl α else Sum.inr (p, α, ⟨(j - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

def finite_ball_data_1 (g : FiniteSetWithZeroAndFinset) (T : ℝ) : FiniteSetWithZeroAndFinset :=
  { g with K := g.K + ⌈Real.log T / g.η⌉₊ }

def ultrascale_ball_condition_1 (w : FlatUltrafilterModel L) (sc sc₂ : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (c₂ cF : ℕ) : Prop :=
  (sc₂.ω = sc.ω ∧ sc₂.n = sc.n ∧ sc₂.lo = sc.lo ∧ sc₂.Y = sc.Y ∧ sc₂.T = sc.T ^ 30) ∧ sc₂.e = (sc₂.T ^ c₂)⁻¹ ∧
    (sc₂.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc₂.τ ∧ sc₂.τ ≤ (sc₂.T ^ (4 * c₂ + 44))⁻¹) ∧
    sc₂.T ^ 10 * sc.G ≤ sc₂.G ∧ (g.β * sc₂.T) ^ cF ≤ sc₂.G ∧ w.ball_scale_condition c₂ sc₂ (finite_ball_data_1 g sc.T)

structure UltrafilterGaloisBounds (w : FlatUltrafilterModel L) (c : ℕ) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, DecidableEq (Θ α)] (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L))
    (s : κ → PadicComplexValuation L → ℝ) : Prop where
  log_terms_le_fractional_powers : w.ball_scale_condition c sc g
  eta : sc.T⁻¹ ≤ g.η
  card : (Fintype.card κ : ℝ) ≤ sc.T
  tiles : ∀ α, iA α ≤ is_term_binary_apply α ∧ is_term_binary_apply α ≤ g.K
  phi : ∀ α i, (S α).φ i = 1
  depth : ∀ α i, (S α).f i ≤ sc.n
  below : ∀ α i, iA α ≤ i → (S α).f i = 0
  side : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ q α
  theta : ∀ α, Real.log (Fintype.card (Θ α)) ≤ sc.T
  eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 (fun o α => (X α o, V α o))
  finite_place_sum_bound : ∀ p ∈ Ps, (∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧
    w.extension_set_of_finset < ((p.1.P : ℕ) : ℝ) ∧ (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ sc.T ∧
    ∀ α, 16 * Real.exp ((is_term_binary_apply α - iA α : ℝ) * g.η) ≤ (p.1.P : ℕ)
  weights : ∀ α p, 0 ≤ s α p ∧ s α p ≤ g.β * sc.T

open Classical in
structure GaloisScaleComparison (w : FlatUltrafilterModel L) (c : ℕ) (sc sc₂ : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α))
    (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) where
  scale_eq_1 : Type
  [h_arg_11157 : Fintype scale_eq_1]
  [h_arg_7338 : DecidableEq scale_eq_1]
  Z : characteristic_locus → scale_eq_1
  eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 (fun o => ((fun α => (X α o, V α o)), Z o))
  Adj_101 : w.W.M.F
  preserved_under_nonneg_shift : mem_polar_cone_1 Adj_101
  fix : bou_100 Z Adj_101
  exists_uniform_weight_power_bound : isi_100 Adj_101 ≤ sc.T ^ 4
  approx : w.WeightedFiberEstimate Adj_101 (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ 20)⁻¹
  [h_arg_7989 : ∀ γ : local_coordinate_family κ Ps sc.n, NeZero (ball_index_weight (Ps := Ps) g sc.T sc.n q γ)]
  normalization_eq : ∀ γ : local_coordinate_family κ Ps sc.n, characteristic_locus → mem_of_coordinate_extension w.D (ball_index_weight (Ps := Ps) g sc.T sc.n q γ)
  left_inclusion_eq : ∀ α, normalization_eq (Sum.inl α) = X α
  local_witness_eq_1 : ∀ x, ∃ f : scale_eq_1 → mem_of_coordinate_extension w.D (ball_index_weight (Ps := Ps) g sc.T sc.n q (Sum.inr x)), ∀ o, normalization_eq (Sum.inr x) o = f (Z o)
  local_measure_condition_8 : siegel_uniformization_1 (fun o => ((fun γ => normalization_eq γ o), (fun α => V α o)))
  Λ : w.Inv_100 sc₂ (local_coordinate_family κ Ps sc.n) (ball_index_weight (Ps := Ps) g sc.T sc.n q) (conjugate_weight_family g σ sc.n iA is_term_binary_apply S) (sc₂.T ^ 5)⁻¹
  integral_generator_mod_prime : Λ.field_range_le_of_ratios_generate normalization_eq = w.joint_coordinate_element J X ⊞₂ Adj_101
  exists_uniform_threshold : ∀ (p : Ps) (α : κ), Λ.part (Sum.inr (p, α, Fin.last (2 * sc.n))) = 0

end com_125.Field.Quantitative_1.subspace_bound_condition
