module
public import P.DividedDifferenceBound_M41307
public import P.UltrafilterScaleOfBounds_M44372
public import P.EvalWeightedHomogeneousScale_M55214

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section

namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace LogarithmicBallEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem base_change_congr_modulus {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ} (hq : q = q') (h : w.BaseChangeCompatibility ω S n a β q B e) :
    w.BaseChangeCompatibility ω S n a β q' B e := by
  subst hq
  exact h

theorem base_change_of_prime_family {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n A : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (h_loc_2624 : σ ≃ Fin A × Fin A) {s : Nat.Primes → Fin A × Fin A → ℕ → ℝ → ℝ≥0}
    (hst : prime_family_estimate ω S n s) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ x, NeZero (q x)] {B e : ℝ}
    (h : w.BaseChangeCompatibility ω S n s β (fun p => q (h_loc_2624.symm p)) B e) :
    w.BaseChangeCompatibility ω S n (fun P x => s P (h_loc_2624 x)) β q B e := by
  intro X hX
  have hX' : siegel_uniformization_1 (fun o (p : Fin A × Fin A) => X (h_loc_2624.symm p) o) :=
    com_125.LogarithmicBallEstimates.uniform_comp_equiv hX (Equiv.piCongrLeft' (fun x => mem_of_coordinate_extension w.D (q x)) h_loc_2624)
  have h2 := (h (fun p => X (h_loc_2624.symm p)) hX').exists_integral_reindexing hst h_loc_2624.symm
  have hV : ((fun p o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X (h_loc_2624.symm p) o)) ∘ h_loc_2624.symm.symm) =
      fun x o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X x o) := by
    funext x
    have key : ∀ y, y = x → (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X y o)) = fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X x o) := by
      rintro y rfl; rfl
    exact key _ (h_loc_2624.symm_apply_apply x)
  have ha : (fun P => s P ∘ h_loc_2624.symm.symm) = fun P x => s P (h_loc_2624 x) := by
    funext P x
    simp
  rw [hV, ha] at h2
  exact h2

theorem divided_difference_scale_bounds {w : FlatUltrafilterModel L} {κ : ℕ} {ω : indexed_polynomial_family_parameter_condition} {g : FiniteSetWithZeroAndFinset} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : w.local_ball_estimate κ ω g Lp m h k Y ℓ S G wd) :
    0 ≤ com_125.LogarithmicBallEstimates.divided_difference_bound g Lp m (m * wd) ∧
      com_125.LogarithmicBallEstimates.divided_difference_bound g Lp m (m * wd) ≤ com_125.LogarithmicBallEstimates.divided_difference_bound g Lp m ((m : ℝ) ^ 2 * wd) ∧
      g.ball_scale_bound Lp / 2 * Real.exp (((com_125.LogarithmicBallEstimates.divided_difference_bound g Lp m ((m : ℝ) ^ 2 * wd) : ℝ) +
        log_scale_index (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
  exact com_125.LogarithmicBallEstimates.divided_difference_scale_bounds hR.1

end LogarithmicBallEstimates

end com_125.Field.Quantitative_1
