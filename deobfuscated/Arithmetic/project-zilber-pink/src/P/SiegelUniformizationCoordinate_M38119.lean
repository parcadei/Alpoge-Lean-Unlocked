module
public import P.NonnegativeFamilyBoundZero_M90666
public import P.BoundedMultiplierOfCellBounds_M65344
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

def point_compl_equiv {σ : Type} [DecidableEq σ] (α : σ) : Unit ⊕ {β : σ // β ≠ α} ≃ σ where
  toFun := Sum.elim (fun _ => α) Subtype.val
  invFun β := if h : β = α then Sum.inl () else Sum.inr ⟨β, h⟩
  left_inv y := by
    rcases y with u | ⟨β, hβ⟩
    · simp
    · simp [hβ]
  right_inv β := by
    by_cases h : β = α
    · subst h
      simp
    · simp [h]

theorem siegel_uniformization_coordinate_1 {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ β, NeZero (Q β)]
    {X : (β : σ) → characteristic_locus → ZMod (Q β)} (hX : siegel_uniformization_1 fun o β => X β o) (α : σ) :
    siegel_uniformization_1 fun o (_ : Unit) => X α o := by
  let f : ((β : σ) → ZMod (Q β)) →+ (Unit → ZMod (Q α)) :=
    { toFun := fun g _ => g α, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro c
    refine ⟨Function.update (0 : (β : σ) → ZMod (Q β)) α (c ()), ?_⟩
    funext u
    simp [f]
  exact siegel_uniformization_1.comp hX (prime_condition_of_surjective f hf)

theorem FlatUltrafilterModel.BaseChangeCompatibility.prime_family_scale_bound {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : UltrafilterScale ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ S) {s : σ → Nat.Primes → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : σ → ℝ} (hB : ∀ α, B α ≤ G) (hBs : ∑ α, B α ≤ G)
    (he : ∀ α, e α ≤ 1) (hst : ∀ α, ∀ P ∈ ω.S, nonnegative_function_family_bound n (s α P)) (hle : ∀ α P m μ, (s α P m μ : ℝ) ≤ 1)
    (h_loc_15316 : EncodingSizeBounds ω S n q) (h : ∀ α, w.BaseChangeCompatibility ω S n (fun P (_ : Unit) => s α P) (fun _ => q α) (B α) (e α)) :
    w.BaseChangeCompatibility ω S n (fun P α => s α P) q (∑ α, B α + S ^ 31) (∑ α, e α + 1 / S) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have ten_101 : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ hS1 (by norm_num)
  have house_zero_2 : nonnegative_function_family_bound n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  rcases isEmpty_or_nonempty σ with h_loc_19962 | ⟨⟨α₀⟩⟩
  · intro X _
    have h0 : (fun P (α : σ) => s α P) = 0 := by
      funext P α
      exact (IsEmpty.false α).elim
    rw [h0]
    refine (w.prime_weight_estimate_zero ω hS0 n _).mono ?_ ?_
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
  have h_le_6114 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
    intro P hP
    obtain ⟨exh_100, hq⟩ := h_loc_15316 α₀
    have h4 := hq P hP
    have hpos : (0 : ℝ) < (P : ℝ) ^ n := by
      have : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.2.pos
      positivity
    have h_le_6587 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have hle' : (P : ℝ) ^ n ≤ (q α₀ : ℝ) := by nlinarith
    calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
      _ ≤ Real.log (q α₀ : ℝ) := Real.log_le_log hpos hle'
      _ ≤ S := exh_100
  set t : σ → Nat.Primes → σ → ℕ → ℝ → ℝ≥0 :=
    fun α P β => if β = α then s α P else 0 with ht
  have h_loc_18008 : ∀ α, prime_family_estimate ω S n (t α) := by
    intro α
    refine ⟨fun P hP => ⟨fun β => ?_, fun β m μ => ?_⟩, hσ, h_le_6114⟩
    · by_cases hβ : β = α
      · simp only [ht, hβ, if_true]
        exact hst α P hP
      · simp only [ht, hβ, if_false]
        exact house_zero_2
    · by_cases hβ : β = α
      · simp only [ht, hβ, if_true]
        exact (hle α P m μ).trans hS1
      · simp only [ht, hβ, if_false, Pi.zero_apply, NNReal.coe_zero]
        exact hS0
  have hsum : ∑ α, t α = fun P (β : σ) => s β P := by
    funext P β
    simp [ht, Finset.sum_apply]
  have h_loc_934 : prime_family_estimate ω S n (fun P (α : σ) => s α P) :=
    ⟨fun P hP => ⟨fun α => hst α P hP, fun α m μ => (hle α P m μ).trans hS1⟩, hσ, h_le_6114⟩
  have h_loc_9611 : ∀ α, w.BaseChangeCompatibility ω S n (t α) q (B α) (e α) := by
    intro α X hX
    have h1 := h α (fun _ => X α) (siegel_uniformization_coordinate_1 hX α)
    have hsa : prime_family_estimate ω S n (fun P (_ : Unit) => s α P) :=
      ⟨fun P hP => ⟨fun _ => hst α P hP, fun _ m μ => (hle α P m μ).trans hS1⟩, by simpa using hS1, h_le_6114⟩
    have h2 := h1.transfer_prime_estimate hsa (fun y : {β : σ // β ≠ α} => exists_uniform_adjoint_residual_bound (X y.1))
    have lie_weight_generator : prime_family_estimate ω S n
        (fun P => Sum.elim (fun _ : Unit => s α P) (0 : {β : σ // β ≠ α} → ℕ → ℝ → ℝ≥0)) := by
      refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, h_le_6114⟩
      · rintro (u | y)
        · exact hst α P hP
        · exact house_zero_2
      · rintro (u | y) m μ
        · exact (hle α P m μ).trans hS1
        · simpa using hS0
      · rw [Fintype.card_congr (point_compl_equiv α)]
        exact hσ
    have h3 := h2.exists_integral_reindexing lie_weight_generator (point_compl_equiv α)
    have e1 : t α = fun P => Sum.elim (fun _ : Unit => s α P) (0 : {β : σ // β ≠ α} → ℕ → ℝ → ℝ≥0) ∘
        (point_compl_equiv α).symm := by
      funext P β
      by_cases hβ : β = α
      · subst hβ
        simp [ht, point_compl_equiv]
      · simp [ht, point_compl_equiv, hβ]
    have e2 : (fun β : σ => exists_uniform_adjoint_residual_bound (X β)) = Sum.elim (fun _ : Unit => exists_uniform_adjoint_residual_bound (X α))
        (fun y : {β : σ // β ≠ α} => exists_uniform_adjoint_residual_bound (X y.1)) ∘ (point_compl_equiv α).symm := by
      funext β
      by_cases hβ : β = α
      · subst hβ
        simp [point_compl_equiv]
      · simp [point_compl_equiv, hβ]
    rw [e1, e2]
    exact h3
  have hS := FlatUltrafilterModel.BaseChangeCompatibility.pol_100 hreg Finset.univ (by simpa using hσ) (fun α _ => h_loc_18008 α) (by rw [hsum]; exact h_loc_934)
    h_loc_15316 (fun α _ => hB α) hBs (fun α _ => he α) (fun α _ => h_loc_9611 α)
  rw [hsum] at hS
  intro X hX
  exact (hS X hX).mono (by linarith) le_rfl

end com_125
