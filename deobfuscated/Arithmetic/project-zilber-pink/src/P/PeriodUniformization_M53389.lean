module

public import P.LocalExponentSumSubCorrection_M52190
public import P.LocalComponentLifting_M51577
public import P.PairedIntegralsEqDiagonal_M44762
public import P.ExistsUniformWeightPowerBound_M38826

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

def galois_field_bound : Prop :=
  ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T →
    ∀ (a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0), (∀ α, nonnegative_function_family_bound sc.n (a α)) → (∀ α, g.is_ball_bound (a α)) →
      (∀ α m μ, a α m μ ≤ 1) →
    ∀ (fin_100 lo hi : ℝ), g.β ≤ fin_100 → fin_100 ≤ g.β * sc.T ^ 2 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 →
      hi / lo ≤ q₀ * (1 - 1 / sc.T) →
      (∀ m μ, a (some (.inr j)) m μ ≤ a none m μ ∧ a none (m + 1) μ ≤ a (some (.inr j)) m μ) →
      (∀ m μ, (a none m μ : ℝ) - a (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
        g.β / sc.T ^ 2 ≤ fin_100 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ∧
        fin_100 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ≤ μ) →
    ∀ (N : ℕ) [NeZero N] (h_arg_11094 h_arg_10458 : Type) [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
      (X : characteristic_locus → ZMod N) (T₀ : characteristic_locus → h_arg_11094) (T₁ : characteristic_locus → h_arg_10458),
      (Fintype.card h_arg_11094 : ℝ) ≤ Real.exp sc.T → (Fintype.card h_arg_10458 : ℝ) ≤ Real.exp sc.T →
      siegel_uniformization_1 (fun ω => (X ω, T₀ ω, T₁ ω)) →
    ∀ (Alg_100 : σ₀ ⊕ σ₁ → ℕ) [∀ β, NeZero (Alg_100 β)] (U : ∀ β, characteristic_locus → ZMod (Alg_100 β)),
      (∀ β, siegel_uniformization_1 (U β)) → (∀ a, observable_relation (U (.inl a)) T₀) → (∀ b, observable_relation (U (.inr b)) T₁) →
      (∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Alg_100 β ∧ (Alg_100 β : ℝ) ≤ Real.exp sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 (fun ω β => E β ω) ∧
        ∀ β, thi_100 (fun ω => E β ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (U β)) ω) ≤ sc.τ / 4) →
      (Alg_100 (.inr j) : ℝ) * sc.T ^ c ≤ N → (N : ℝ) ≤ Real.exp sc.T →
    ∀ (u u' : ℤ), u ≡ u' [ZMOD (q₀ : ℕ)] → Real.log (1 + |u|) ≤ sc.T → Real.log (1 + |u'|) ≤ sc.T →
    ∀ (V₀ V₀' : characteristic_locus → ℤ), Loc V₀ → Loc V₀' →
      thi_100 (fun ω => V₀ ω ≠ exists_uniform_adjoint_residual_bound X ω + u * exists_uniform_adjoint_residual_bound (U (.inr j)) ω) ≤ sc.τ / 4 →
      thi_100 (fun ω => V₀' ω ≠ exists_uniform_adjoint_residual_bound X ω + u' * exists_uniform_adjoint_residual_bound (U (.inr j)) ω) ≤ sc.τ / 4 →
    ∀ x x' : w.A.M.F,
      w.galois_approximation_condition sc a (fun α => α.elim V₀ fun β => exists_uniform_adjoint_residual_bound (U β)) x →
      w.galois_approximation_condition sc a (fun α => α.elim V₀' fun β => exists_uniform_adjoint_residual_bound (U β)) x' →
      dist ((w.A.pl q₀).exists_fixed_tripotent_of_idempotent (fin_100.toNNReal • x)) ((w.A.pl q₀).exists_fixed_tripotent_of_idempotent (fin_100.toNNReal • x')) ≤ g.β / sc.T

namespace FlatUltrafilterModel
variable (w : FlatUltrafilterModel) {σ : Type} [Fintype σ] [DecidableEq σ]

def PeriodUniformization (ω : indexed_polynomial_family_parameter_condition) (n : ℕ) (ε e τ : ℝ) (a : σ → ℕ → ℝ → ℝ≥0) (V : σ → characteristic_locus → ℤ) (x : w.A.M.F) : Prop :=
  ω.hol_101 ε fun P => ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), siegel_uniformization_1 (fun ω α => E α ω) →
    (∀ α, thi_100 (fun ω => E α ω ≠ derivation_residue_set _ (V α) ω) ≤ τ) → dist (w.A.map_105 P x) (w.homogeneous_mem_span_of_degree_gt P n a E) ≤ e

end FlatUltrafilterModel

def row_transvection {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → characteristic_locus → ZMod m) (i j : σ) (s : ZMod m) :
    σ → characteristic_locus → ZMod m :=
  Function.update E i fun ω => E i ω + s * E j ω

def prime_power_weight_bound (p n : ℕ) [Fact p.Prime] {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ α, Cone.sum_100 p n (b α) (b α)

def prime_family_estimate_2 (p n : ℕ) [Fact p.Prime] {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ α, Cone.paired_integrals_eq_diagonal p n (b α)

def projective_profile_pairing (p n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Ari_102.Pri_101.ima_100 p, ((a m μ : ℝ) - c m μ)

def family_scale (n : ℕ) {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, profile_comparison n (b α) (b α)

def sum_weight_family_integrals (n : ℕ) {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, weight_family_integral n (b α)

def profile_comparison_1 (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), ((a m μ : ℝ) - c m μ)

end com_125
