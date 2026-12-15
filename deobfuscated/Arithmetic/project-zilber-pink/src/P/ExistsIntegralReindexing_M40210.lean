module
public import P.LinearFunctionalBoundOfThresholds_M47838
public import P.EvalWeightedHomogeneousScale_M70872
public import P.EventuallyPlaneIntegralEstimate_M47195
public import P.DistBoxAddFourLe_M52324
public import P.PrimeWeightScaleBound_M99648
public import P.PrimePowerLiftConditionReindex_M74183

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

section Reindex
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem FlatUltrafilterModel.BaseChangeCompatibility.exists_integral_reindexing {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : prime_family_estimate ω S n a) {σ' : Type} [Fintype σ'] [DecidableEq σ'] {q' : σ' → ℕ} [∀ β, NeZero (q' β)]
    (eqv : σ ≃ σ') {B e : ℝ} (h : w.BaseChangeCompatibility ω S n a (fun α => q' (eqv α)) B e) :
    w.BaseChangeCompatibility ω S n (fun P => a P ∘ eqv.symm) q' B e := by
  intro X hX
  have hX' : siegel_uniformization_1 fun o α => X (eqv α) o := by
    have := FiniteMeasureModels.siegel_uniformization_comp_equiv hX (Equiv.piCongrLeft (fun β => ZMod (q' β)) eqv).symm
    convert this using 2
    funext α
    simp
  have h1 := (h (fun α => X (eqv α)) hX').exists_integral_reindexing hst eqv
  have key : ∀ β₁ β₂ : σ', β₁ = β₂ → exists_uniform_adjoint_residual_bound (X β₁) = exists_uniform_adjoint_residual_bound (X β₂) := by
    rintro _ _ rfl
    rfl
  have h2 : ((fun α => exists_uniform_adjoint_residual_bound (X (eqv α))) ∘ eqv.symm) = fun β => exists_uniform_adjoint_residual_bound (X β) := by
    funext β
    exact key _ _ (eqv.apply_symm_apply β)
  rw [h2] at h1
  exact h1

theorem uniform_bound_of_special_linear {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n Q : ℕ} (h : EncodingSizeBounds ω S n fun _ : Unit => Q) (ι : Type) :
    EncodingSizeBounds ω S n fun _ : ι => Q := fun _ => h ()

theorem encoding_bounds_interpolate {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n q₀ q₁ Q : ℕ} (h₀ : EncodingSizeBounds ω S n fun _ : Unit => q₀)
    (h₁ : EncodingSizeBounds ω S n fun _ : Unit => q₁) (hq₀ : 0 < q₀) (hlo : q₀ ≤ Q) (hhi : Q ≤ q₁) :
    EncodingSizeBounds ω S n fun _ : Unit => Q := by
  intro _
  refine ⟨(Real.log_le_log (by exact_mod_cast hq₀.trans_le hlo) (by exact_mod_cast hhi)).trans (h₁ ()).1,
    fun P hP => ((h₀ ()).2 P hP).trans (by exact_mod_cast hlo)⟩

omit [Fintype σ] [DecidableEq σ] in
theorem encoding_size_bounds_sum {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {σ' : Type} {q : σ → ℕ} {q' : σ' → ℕ} (h : EncodingSizeBounds ω S n q)
    (h' : EncodingSizeBounds ω S n q') : EncodingSizeBounds ω S n (Sum.elim q q') := by
  rintro (x | x)
  exacts [h x, h' x]

end Reindex

def dyadic_sum_equiv (r : ℕ) : Fin (2 ^ r) ⊕ Fin (2 ^ r) ≃ Fin (2 ^ (r + 1)) :=
  Equiv.ofBijective
    (Sum.elim (fun β => ⟨2 * β, by have := β.2; rw [pow_succ]; omega⟩)
      (fun β => ⟨2 * β + 1, by have := β.2; rw [pow_succ]; omega⟩))
    (by
      constructor
      · rintro (x | x) (y | y) hxy <;> simp [Fin.ext_iff] at hxy
        · exact congrArg Sum.inl (Fin.ext hxy)
        · omega
        · omega
        · exact congrArg Sum.inr (Fin.ext hxy)
      · intro k
        have hk : (k : ℕ) < 2 ^ r * 2 := lt_of_lt_of_eq k.2 (pow_succ 2 r)
        rcases Nat.even_or_odd' k with ⟨j, hj | hj⟩
        · exact ⟨Sum.inl ⟨j, by omega⟩, Fin.ext (by simp [hj])⟩
        · exact ⟨Sum.inr ⟨j, by omega⟩, Fin.ext (by simp [hj])⟩)

theorem dyadic_inl_val (r : ℕ) (β : Fin (2 ^ r)) : ((dyadic_sum_equiv r (Sum.inl β) : Fin (2 ^ (r + 1))) : ℕ) = 2 * β :=
  rfl

theorem dyadic_inr_val (r : ℕ) (β : Fin (2 ^ r)) :
    ((dyadic_sum_equiv r (Sum.inr β) : Fin (2 ^ (r + 1))) : ℕ) = 2 * β + 1 :=
  rfl

end com_125
