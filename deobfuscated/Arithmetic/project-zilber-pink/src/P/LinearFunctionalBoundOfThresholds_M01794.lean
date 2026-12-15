module
public import P.LocalComponentLifting_M51577
public import P.DistBoxAddFourLe_M52324
public import P.PrimeWeightScaleBound_M99648
public import P.EvalWeightedHomogeneousScale_M70872
public import P.EventuallyPlaneIntegralEstimate_M47195

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace PrimeMeasure_5

def linear_functional_bound_of_thresholds (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : ℝ≥0 := min t (x - j * t)

theorem encoding_bounds_interpolate {σ τ τ' : Type} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n q Q Q₁ : ℕ} (x : τ) (y : τ')
    (h₁ : EncodingSizeBounds ω S n fun _ : τ => q) (h₂ : EncodingSizeBounds ω S n fun _ : τ' => Q₁) (hq : q ≤ Q) (hQ : Q ≤ Q₁) (h_ne_zero_368 : 0 < Q) :
    EncodingSizeBounds ω S n fun _ : σ => Q := by
  intro _
  refine ⟨le_trans (Real.log_le_log (by exact_mod_cast h_ne_zero_368) (by exact_mod_cast hQ)) (h₂ y).1, fun P hP => ?_⟩
  exact le_trans ((h₁ x).2 P hP) (by exact_mod_cast hq)

theorem base_change_compatibility_mono {σ : Type} [Fintype σ] [DecidableEq σ] {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.BaseChangeCompatibility ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.BaseChangeCompatibility ω S n a q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem prime_weight_estimate_congr {σ : Type} [Fintype σ] [DecidableEq σ] {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → characteristic_locus → ℤ} {B e : ℝ} (h : w.prime_weight_estimate_1 ω S n a V B e)
    (hab : ∀ P ∈ ω.S, a P = b P) : w.prime_weight_estimate_1 ω S n b V B e := by
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

theorem reindex_prime_family {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : FlatUltrafilterModel}
    {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} (eq : σ ≃ σ') {q : σ' → ℕ} [∀ β, NeZero (q β)] {p : σ → ℕ}
    [∀ α, NeZero (p α)] (hp : ∀ α, p α = q (eq α)) {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : prime_family_estimate ω S n a) (idempotent_1 : ∀ P ∈ ω.S, ∀ α, a P α = a' P (eq α))
    {B e : ℝ} (h : w.BaseChangeCompatibility ω S n a p B e) : w.BaseChangeCompatibility ω S n a' q B e := by
  obtain rfl : p = fun α => q (eq α) := funext hp
  intro X hX
  have hX' : siegel_uniformization_1 fun o (α : σ) => X (eq α) o := by
    have := FiniteMeasureModels.siegel_uniformization_comp_equiv hX (Equiv.piCongrLeft (fun β => ZMod (q β)) eq).symm
    convert this using 1
    funext o
    funext α
    simp [Equiv.piCongrLeft_symm_apply]
  have h1 := (h (fun α => X (eq α)) hX').exists_integral_reindexing hst eq
  have key : ∀ β₁ β₂ : σ', β₁ = β₂ → exists_uniform_adjoint_residual_bound (X β₁) = exists_uniform_adjoint_residual_bound (X β₂) := by rintro _ _ rfl; rfl
  have e1 : ((fun α => exists_uniform_adjoint_residual_bound (X (eq α))) ∘ eq.symm) = fun β => exists_uniform_adjoint_residual_bound (X β) := by
    funext β
    exact key _ _ (eq.apply_symm_apply β)
  rw [e1] at h1
  refine prime_weight_estimate_congr h1 fun P hP => ?_
  funext β
  simp [idempotent_1 P hP]

end PrimeMeasure_5

end com_125
