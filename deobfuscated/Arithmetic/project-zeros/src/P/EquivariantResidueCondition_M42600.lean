module
public import P.DistLeOfRareResidueError_M97387
public import P.PeriodUniformization_M74610
public import P.GaloisNumberFieldCondition_M71675

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def residue_model_condition (c : ℕ) (w : FlatUltrafilterModel L) {cp : LocallyPermutationInducedMap w.toExt} {p : PadicComplexValuation L} (S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p) : Prop :=
  ∀ (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), w.ball_scale_condition c sc g → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (h_arg_11094 h_arg_10458 : Type) [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
      (N : ℕ) [NeZero N] (Alg_100 : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (Alg_100 γ)] (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100),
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
      dist (S.exists_fixed_tripotent_of_idempotent (integer_index_set.fin_100.toNNReal • x)) (S.exists_fixed_tripotent_of_idempotent (integer_index_set.fin_100.toNNReal • x')) ≤ g.β / sc.T

def equivariant_residue_condition_2 (c : ℕ) (w : FlatUltrafilterModel L) {cp : LocallyPermutationInducedMap w.toExt} {p : PadicComplexValuation L} (S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p) : Prop :=
  ∀ (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), w.ball_scale_condition c sc g → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T →
    ∀ (τ : L ≃ₐ[ℚ] L) (HomogeneousMonomialCircuit : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ValuativeRankOneBounds g), (∀ α i, (HomogeneousMonomialCircuit α).φ i = 1) →
      (∀ α i, (HomogeneousMonomialCircuit α).f i ≤ sc.n) →
    ∀ (l Lw : ℕ), (∀ i, l ≤ i → i < l + Lw → (HomogeneousMonomialCircuit (none, τ)).f i = (HomogeneousMonomialCircuit (some (.inr j), τ)).f i + 1) →
      (∀ i, (i < l ∨ l + Lw ≤ i) → (HomogeneousMonomialCircuit (none, τ)).f i = (HomogeneousMonomialCircuit (some (.inr j), τ)).f i) →
      Real.exp (Lw * g.η) ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      (∀ τ', τ' ≠ τ → ∀ i, (HomogeneousMonomialCircuit (none, τ')).f i = (HomogeneousMonomialCircuit (some (.inr j), τ')).f i) →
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
      w.galois_approximation_condition sc (fun i => (HomogeneousMonomialCircuit i).concatenate_intervals) (fun α => α.elim V₀ fun γ => w.conjugate_integer_family 1 (U γ)) x →
      w.galois_approximation_condition sc (fun i => (HomogeneousMonomialCircuit i).concatenate_intervals) (fun α => α.elim V₀' fun γ => w.conjugate_integer_family 1 (U γ)) x' →
      dist (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x)) (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x')) ≤ g.β / sc.T

end ExtendedRiemannHypothesis_1.GaloisAction
