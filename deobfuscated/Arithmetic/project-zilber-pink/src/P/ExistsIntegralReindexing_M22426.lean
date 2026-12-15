module
public import P.EvalWeightedHomogeneousScale_M55214
public import P.DistBoxAddFourLe_M97616
public import P.PrimeWeightScaleBound_M83547
public import P.ExistsIntegralReindexing_M40210
public import P.PrimePowerLiftConditionReindex_M74183

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Reindex
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem FlatUltrafilterModel.BaseChangeCompatibility.exists_integral_reindexing {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : prime_family_estimate ω S n a) {σ' : Type} [Fintype σ'] [DecidableEq σ'] {β : L ≃ₐ[ℚ] L} {q' : σ' → ℕ}
    [∀ α, NeZero (q' α)] (eqv : σ ≃ σ') {B e : ℝ} (h : w.BaseChangeCompatibility ω S n a β (fun α => q' (eqv α)) B e) :
    w.BaseChangeCompatibility ω S n (fun P => a P ∘ eqv.symm) β q' B e := by
  intro X hX
  have hX' : siegel_uniformization_1 fun o α => X (eqv α) o := by
    have := FiniteMeasureModels.siegel_uniformization_comp_equiv hX (Equiv.piCongrLeft (fun α => mem_of_coordinate_extension w.D (q' α)) eqv).symm
    convert this using 2
    funext α
    simp
  have h1 := (h (fun α => X (eqv α)) hX').exists_integral_reindexing hst eqv
  have key : ∀ α₁ α₂ : σ', α₁ = α₂ → (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X α₁ o)) = fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X α₂ o) := by
    rintro _ _ rfl
    rfl
  have h2 : ((fun α o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X (eqv α) o)) ∘ eqv.symm) = fun α o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X α o) := by
    funext α
    exact key _ _ (eqv.apply_symm_apply α)
  rw [h2] at h1
  exact h1

theorem uniform_bound_of_special_linear {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n Q : ℕ} (h : w.EncodingSizeBounds ω S n fun _ : Unit => Q)
    (ι : Type) : w.EncodingSizeBounds ω S n fun _ : ι => Q := by
  exact fun _ => h ()

theorem encoding_bounds_interpolate {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n q₀ q₁ Q : ℕ} (h₀ : w.EncodingSizeBounds ω S n fun _ : Unit => q₀)
    (h₁ : w.EncodingSizeBounds ω S n fun _ : Unit => q₁) (hq₀ : 0 < q₀) (hlo : q₀ ≤ Q) (hhi : Q ≤ q₁) :
    w.EncodingSizeBounds ω S n fun _ : Unit => Q := by
  intro _
  have hQ : (0 : ℝ) < Q := by exact_mod_cast hq₀.trans_le hlo
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hQ (by exact_mod_cast hhi))
    (Nat.cast_nonneg _)) (h₁ ()).1, fun P hP => ((h₀ ()).2 P hP).trans (by exact_mod_cast hlo)⟩

theorem encoding_size_bounds_sum {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ'] [DecidableEq σ']
    {q : σ → ℕ} {q' : σ' → ℕ} (h : w.EncodingSizeBounds ω S n q) (h' : w.EncodingSizeBounds ω S n q') : w.EncodingSizeBounds ω S n (Sum.elim q q') := by
  rintro (x | x)
  exacts [h x, h' x]

end Reindex

end com_125.Field.Quantitative_1
