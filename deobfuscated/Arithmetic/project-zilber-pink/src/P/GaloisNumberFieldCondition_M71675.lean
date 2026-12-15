module
public import P.GaloisFieldMeasureCondition_M09036
public import P.FiniteUnionLeSum_M19182
public import P.PolynomialSumBound_M52273
public import P.GaloisPrimeWeight_M29208
public import P.BasisCoordinatesMod_M45971
public import P.ArithmeticPlaceHypotheses_M66326
public import P.ConcatenateIntervalsBound_M60849

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

def galois_measure_condition_2 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), w.ball_scale_condition c sc g → ∀ (scaled_pair_sum : L ≃ₐ[ℚ] L),
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → ValuativeRankOneBounds g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).rooted_direction_relation (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc scaled_pair_sum (q α) (S α).concatenate_intervals) (R D ε : ℝ), w.uniform_pair_approximation J R D ε → 1 ≤ R → R ≤ sc.G →
      D ≤ sc.G → 0 ≤ ε → ε ≤ 1 →
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (Ps : Finset (PadicComplexValuation L)), (∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ sc.T) →
    ∀ (π : PadicComplexValuation L → 𝓞 L) (𝔫 : PadicComplexValuation L → Ideal (𝓞 L)), (∀ p ∈ Ps, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ sc.T ∧ NumberField.house ((π p : L)⁻¹) ≤ sc.T ∧ 𝔫 p ≠ ⊥ ∧
      𝔫 p ≤ Ideal.span {π p} ∧
      ∀ α, sc.T ^ c * ((Ideal.absNorm (𝔫 p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α) →
    ∀ (s : σ → PadicComplexValuation L → ℝ) (valuation_weight_1 : PadicComplexValuation L → ℝ),
      (∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T) → (∀ α p, s α p ≤ valuation_weight_1 p) →
      (∀ p, 0 ≤ valuation_weight_1 p) →
    ∀ (N : ℕ), sc.T ^ c ≤ N → (N : ℝ) ≤ g.β →
    ∀ (h_loc_1304 : σ → Type) [∀ α, Fintype (h_loc_1304 α)] [∀ α, Nonempty (h_loc_1304 α)] [∀ α, DecidableEq (h_loc_1304 α)],
      (∀ α, Real.log (Fintype.card (h_loc_1304 α)) ≤ z) →
    ∀ (X : ∀ k : σ × Fin N, characteristic_locus → mem_of_coordinate_extension w.D (q k.1)) (Rx : ∀ k : σ × Fin N, characteristic_locus → h_loc_1304 k.1),
      siegel_uniformization_1 (fun o k => (X k o, Rx k o)) →
    ∀ ν : w.LocalDivisorSpaces, ν.supp = Ps →
      (∀ p ∈ Ps, ν.n p = (w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ × Fin N =>
        (s k.1 p).toNNReal • witt_lift_matrix_condition w.W
          (fun o => (Ideal.Quotient.mk (𝔫 p) (w.conjugate_integer_family scaled_pair_sum (X k) o), optional_coordinate_row (Ω k.1) (X k o), Rx k o)))) →
    ∃ y : w.W.M.F, w.IsRat y ((N * R * sc.T) ^ c) (N * D + (N * R * sc.T) ^ c) ∧
      dist y (w.invariant_approximation_element (fun k : σ × Fin N => J k.1) X) ≤
        4 * w.extension_set_of_finset * (ε + 1 / sc.T) * Real.sqrt (Fintype.card σ * N) ∧
      w.local_divisor_weight ν y ≤ N * (D - ∑ p ∈ Ps, w.log_place_weight p * ∑ α, ((S α).local_exponent_sum_sub_correction (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T -
          400 * w.extension_set_of_finset * ε * valuation_weight_1 p * Real.sqrt z)) + (N * R * sc.T * Real.log (g.β * sc.G)) ^ c

def galois_number_field_condition_4 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), w.ball_scale_condition c sc g →
    ∀ (p : PadicComplexValuation L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T →
    ∀ (τ : L ≃ₐ[ℚ] L) (S : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ValuativeRankOneBounds g), (∀ α i, (S α).φ i = 1) →
      (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (l Lw : ℕ), (∀ i, l ≤ i → i < l + Lw → (S (none, τ)).f i = (S (some (.inr j), τ)).f i + 1) →
      (∀ i, (i < l ∨ l + Lw ≤ i) → (S (none, τ)).f i = (S (some (.inr j), τ)).f i) →
      Real.exp (Lw * g.η) ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      (∀ τ', τ' ≠ τ → ∀ i, (S (none, τ')).f i = (S (some (.inr j), τ')).f i) →
    ∀ (N : ℕ) [NeZero N] (h_arg_11094 h_arg_10458 : Type) [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
      (X : characteristic_locus → mem_of_coordinate_extension w.D N) (T₀ : characteristic_locus → h_arg_11094) (T₁ : characteristic_locus → h_arg_10458),
      (Fintype.card h_arg_11094 : ℝ) ≤ Real.exp sc.T → (Fintype.card h_arg_10458 : ℝ) ≤ Real.exp sc.T →
      siegel_uniformization_1 (fun o => (X o, T₀ o, T₁ o)) →
    ∀ (Alg_100 : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (Alg_100 γ)] (U : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)),
      (∀ γ, siegel_uniformization_1 (U γ)) → (∀ a, observable_relation (U (.inl a)) T₀) → (∀ b, observable_relation (U (.inr b)) T₁) →
      (∀ γ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Alg_100 γ ∧ (Fintype.card w.D : ℝ) * Real.log (Alg_100 γ) ≤ sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
        w.prime_power_approximation_1 P sc.n (sc.τ / 4) E (fun γ => w.conjugate_integer_family 1 (U γ))) →
      (Alg_100 (.inr j) : ℝ) * sc.T ^ c ≤ N → (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T →
    ∀ (u u' : 𝓞 L), p.1.ι (τ • u) = 0 → p.1.ι (τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : characteristic_locus → 𝓞 L), Loc V₀ → Loc V₀' →
      thi_100 (fun o => V₀ o ≠ w.conjugate_integer_family 1 X o + u * w.conjugate_integer_family 1 (U (.inr j)) o) ≤ sc.τ / 4 →
      thi_100 (fun o => V₀' o ≠ w.conjugate_integer_family 1 X o + u' * w.conjugate_integer_family 1 (U (.inr j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.galois_approximation_condition sc (fun i => (S i).concatenate_intervals) (fun α => α.elim V₀ fun γ => w.conjugate_integer_family 1 (U γ)) x →
      w.galois_approximation_condition sc (fun i => (S i).concatenate_intervals) (fun α => α.elim V₀' fun γ => w.conjugate_integer_family 1 (U γ)) x' →
      dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x)) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x')) ≤ g.β / sc.T

def galois_number_field_condition_6 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), w.ball_scale_condition c sc g → sc.T⁻¹ ≤ g.η →
    ∀ (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ], (Fintype.card κ : ℝ) ≤ sc.T →
    ∀ (iA is_term_binary_apply : κ → ℕ), (∀ α, iA α ≤ is_term_binary_apply α ∧ is_term_binary_apply α ≤ g.K) →
    ∀ (S : κ → ValuativeRankOneBounds g), (∀ α i, (S α).φ i = 1) → (∀ α i, (S α).f i ≤ sc.n) →
      (∀ α i, iA α ≤ i → (S α).f i = 0) →
    ∀ (q : κ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ q α) →
    ∀ (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals)),
    ∀ (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)],
      (∀ α, Real.log (Fintype.card (Θ α)) ≤ sc.T) →
    ∀ (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α), siegel_uniformization_1 (fun o α => (X α o, V α o)) →
    ∀ (Ps : Finset (PadicComplexValuation L)), (∀ p ∈ Ps, (∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧
      w.extension_set_of_finset < ((p.1.P : ℕ) : ℝ) ∧ (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ sc.T ∧
      ∀ α, 16 * Real.exp ((is_term_binary_apply α - iA α : ℝ) * g.η) ≤ (p.1.P : ℕ)) →
    ∀ (s : κ → PadicComplexValuation L → ℝ), (∀ α p, 0 ≤ s α p ∧ s α p ≤ g.β * sc.T) →
    ∃ (scale_eq_1 : Type) (_ : Fintype scale_eq_1) (_ : DecidableEq scale_eq_1) (Z : characteristic_locus → scale_eq_1) (Adj_101 : w.W.M.F),
      siegel_uniformization_1 (fun o => ((fun α => (X α o, V α o)), Z o)) ∧ mem_polar_cone_1 Adj_101 ∧ bou_100 Z Adj_101 ∧ isi_100 Adj_101 ≤ sc.T ^ 4 ∧
      w.WeightedFiberEstimate Adj_101 (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ 20)⁻¹ ∧
      ∀ p ∈ Ps, (w.exists_alg_closed_valuation_extension p).b ((w.joint_coordinate_element J X ⊞₂ Adj_101) ⊞₂ witt_lift_matrix_condition w.W (fun o α => V α o))
          ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (exists_iterate_close_to_constant w.W (fun α o => (p.1.ι (w.conjugate_integer_family 1 (X α) o), V α o))
            (fun α => (s α p).toNNReal))) ≤
        ∑ α, (s α p * (Real.log (p.1.P : ℕ) + Real.log (Fintype.card (Θ α)) + 3 * g.η) +
          200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) + g.β / sc.T

def galois_field_estimate (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  galois_number_field_condition_1 L → galois_field_measure_condition L → galois_number_field_condition_7 L → galois_measure_condition_2 L → galois_number_field_condition_4 L → galois_number_field_condition_6 L →
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → shift_set_condition (galois_prime_weight L) (exceptional_primes L) δ

end com_125.Field.Quantitative_1
