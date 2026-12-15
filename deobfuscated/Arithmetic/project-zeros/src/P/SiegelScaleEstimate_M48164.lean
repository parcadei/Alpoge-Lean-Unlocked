module
public import P.Eval2PderivSumSmulMap_M00513
public import P.NegMulErrorBound_M48366
public import P.DistLeOfObservableFamilyClose_M80661

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

variable {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

def siegel_scale_estimate (sc : RationalUltrascale) (τ' : ℝ) (y : Inv_100 w (∀ α, ZMod (q α)))
    (yp : ∀ P : Nat.Primes, (characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F) (e : ℝ) : Prop :=
  ∀ X : characteristic_locus → ∀ α, ZMod (q α), siegel_uniformization_1 X → sc.ω.hol_101 e fun P =>
    ∀ E : characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 E →
      (∀ α, thi_100 (fun o => E o α ≠ derivation_residue_set _ (fun o' => ((X o' α).val : ℤ)) o) ≤ τ') →
      dist (w.A.map_105 P (y.Y X)) ((w.core P).exi_102 (yp P E)) ≤ e

def ball_weight_sequence (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.range g.K, if j < f i then (g.tendsto_centered_value_log i).indicator 1 μ else 0

def finite_ball_weight_2 (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (r : ℕ) (l : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.range g.K, if j < f i then
    (((5 * r + (r - (l + j)) - (l + j + 1 - f i) : ℕ) : ℝ≥0) / (10 * r : ℝ≥0)) • (g.tendsto_centered_value_log i).indicator 1 μ
    else 0

def finite_ball_weight_1 (g : FiniteSetWithZeroAndFinset) (U : Finset ℕ) (r : ℕ) (l : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ U.filter (· < g.K), ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) • (g.tendsto_centered_value_log i).indicator 1 μ

end ExtendedRiemannHypothesis_1.Full_1
