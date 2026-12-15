module
public import P.BaseChangeCompatibility_M95510
public import P.DistBoxAddFourLe_M97616
public import P.PrimeWeightScaleBound_M83547
public import P.EvalWeightedHomogeneousScale_M55214
import P.PrimePowerLiftConditionReindex_M74183

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace PrimeMeasure_5

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem prime_weight_estimate_congr {σ : Type} [Fintype σ] [DecidableEq σ] {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → characteristic_locus → 𝓞 L} {B e : ℝ} (h : w.prime_weight_estimate_1 ω S n a V B e)
    (hab : ∀ P ∈ ω.S, a P = b P) : w.prime_weight_estimate_1 ω S n b V B e := by
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

theorem base_change_compatibility_mono {σ : Type} [Fintype σ] [DecidableEq σ] {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.BaseChangeCompatibility ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.BaseChangeCompatibility ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem reindex_prime_family {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : FlatUltrafilterModel L}
    {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {β : L ≃ₐ[ℚ] L} (eq : σ ≃ σ') {q : σ' → ℕ} [∀ β, NeZero (q β)] {p : σ → ℕ}
    [∀ α, NeZero (p α)] (hp : ∀ α, p α = q (eq α)) {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : prime_family_estimate ω S n a) (idempotent_1 : ∀ P ∈ ω.S, ∀ α, a P α = a' P (eq α))
    {B e : ℝ} (h : w.BaseChangeCompatibility ω S n a β p B e) : w.BaseChangeCompatibility ω S n a' β q B e := by
  obtain rfl : p = fun α => q (eq α) := funext hp
  intro X hX
  have hX' : siegel_uniformization_1 fun o (α : σ) => X (eq α) o := by
    have := FiniteMeasureModels.siegel_uniformization_comp_equiv hX (Equiv.piCongrLeft (fun β => mem_of_coordinate_extension w.D (q β)) eq).symm
    convert this using 1
    funext o
    funext α
    simp [Equiv.piCongrLeft_symm_apply]
  have h1 := (h (fun α => X (eq α)) hX').exists_integral_reindexing hst eq
  have key : ∀ β₁ β₂ : σ', β₁ = β₂ → (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X β₁ o)) = fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X β₂ o) := by
    rintro _ _ rfl; rfl
  have e1 : ((fun α o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X (eq α) o)) ∘ eq.symm) = fun β' o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X β' o) := by
    funext β'
    exact key _ _ (eq.apply_symm_apply β')
  rw [e1] at h1
  refine prime_weight_estimate_congr h1 fun P hP => ?_
  funext β'
  simp [idempotent_1 P hP]

end PrimeMeasure_5

end com_125.Field.Quantitative_1
