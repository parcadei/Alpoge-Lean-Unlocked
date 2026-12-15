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

def split_column_equiv (A : ℕ) (a : Fin A) : Fin A ⊕ {x : Fin A × Fin A // x.2 ≠ a} ≃ Fin A × Fin A where
  toFun := Sum.elim (fun α => (α, a)) Subtype.val
  invFun x := if h : x.2 = a then Sum.inl x.1 else Sum.inr ⟨x, h⟩
  left_inv y := by
    rcases y with α | ⟨x, hx⟩
    · simp
    · simp [hx]
  right_inv x := by
    by_cases h : x.2 = a
    · obtain ⟨α, b⟩ := x
      simp only at h
      subst h
      simp
    · simp [h]

theorem uniformization_column {A : ℕ} {Q : Fin A × Fin A → ℕ} [∀ x, NeZero (Q x)]
    {X : (x : Fin A × Fin A) → characteristic_locus → ZMod (Q x)} (hX : siegel_uniformization_1 fun o x => X x o) (a : Fin A) :
    siegel_uniformization_1 fun o (α : Fin A) => X (α, a) o := by
  let f : ((x : Fin A × Fin A) → ZMod (Q x)) →+ ((α : Fin A) → ZMod (Q (α, a))) :=
    { toFun := fun g α => g (α, a), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro c
    refine ⟨fun x => if h : x.2 = a then cast (congrArg (fun b => ZMod (Q (x.1, b))) h.symm) (c x.1) else 0, ?_⟩
    funext α
    simp [f]
  exact siegel_uniformization_1.comp hX (prime_condition_of_surjective f hf)

theorem FlatUltrafilterModel.BaseChangeCompatibility.witt_filtration_finset_prod {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : UltrafilterScale ω S G) {n A : ℕ}
    (hA : (A : ℝ) ^ 2 ≤ S) {s : Fin A → Nat.Primes → Fin A → ℕ → ℝ → ℝ≥0} {q : Fin A → Fin A → ℕ}
    [∀ a α, NeZero (q a α)] {B e : Fin A → ℝ} (hB : ∀ a, B a ≤ G) (hBs : ∑ a, B a ≤ G)
    (he : ∀ a, e a ≤ 1) (hst : ∀ a, ∀ P ∈ ω.S, ∀ α, nonnegative_function_family_bound n (s a P α))
    (hle : ∀ a P α m μ, (s a P α m μ : ℝ) ≤ 1) (h_loc_15316 : EncodingSizeBounds ω S n fun x : Fin A × Fin A => q x.2 x.1)
    (h : ∀ a, w.BaseChangeCompatibility ω S n (s a) (q a) (B a) (e a)) :
    w.BaseChangeCompatibility ω S n (fun P (x : Fin A × Fin A) => s x.2 P x.1) (fun x : Fin A × Fin A => q x.2 x.1) (∑ a, B a + S ^ 31) (∑ a, e a + 1 / S) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have ten_101 : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ hS1 (by norm_num)
  have house_zero_2 : nonnegative_function_family_bound n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  rcases Nat.eq_zero_or_pos A with rfl | h_ne_zero_1198
  · intro X _
    have h0 : (fun P (x : Fin 0 × Fin 0) => s x.2 P x.1) = 0 := by
      funext P x
      exact x.1.elim0
    rw [h0]
    refine (w.prime_weight_estimate_zero ω hS0 n _).mono ?_ ?_
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
  have h_le_6114 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
    intro P hP
    obtain ⟨exh_100, hq⟩ := h_loc_15316 (⟨0, h_ne_zero_1198⟩, ⟨0, h_ne_zero_1198⟩)
    have h4 := hq P hP
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.2.one_lt.le
    have hpos : (0 : ℝ) < (P : ℝ) ^ n := by positivity
    have h_le_6587 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have hle' : (P : ℝ) ^ n ≤ (q ⟨0, h_ne_zero_1198⟩ ⟨0, h_ne_zero_1198⟩ : ℝ) := by nlinarith
    calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
      _ ≤ Real.log (q ⟨0, h_ne_zero_1198⟩ ⟨0, h_ne_zero_1198⟩ : ℝ) := Real.log_le_log hpos hle'
      _ ≤ S := exh_100
  have h_le_13 : (A : ℝ) ≤ S := by
    have h1 : (1 : ℝ) ≤ A := by exact_mod_cast h_ne_zero_1198
    nlinarith
  have hcard : ((Fintype.card (Fin A × Fin A) : ℕ) : ℝ) ≤ S := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  set t : Fin A → Nat.Primes → Fin A × Fin A → ℕ → ℝ → ℝ≥0 :=
    fun a P x => if x.2 = a then s a P x.1 else 0 with ht
  have h_loc_18008 : ∀ a, prime_family_estimate ω S n (t a) := by
    intro a
    refine ⟨fun P hP => ⟨fun x => ?_, fun x m μ => ?_⟩, hcard, h_le_6114⟩
    · by_cases hx : x.2 = a
      · simp only [ht, hx, if_true]
        exact hst a P hP x.1
      · simp only [ht, hx, if_false]
        exact house_zero_2
    · by_cases hx : x.2 = a
      · simp only [ht, hx, if_true]
        exact (hle a P x.1 m μ).trans hS1
      · simp only [ht, hx, if_false, Pi.zero_apply, NNReal.coe_zero]
        exact hS0
  have hsum : ∑ a, t a = fun P (x : Fin A × Fin A) => s x.2 P x.1 := by
    funext P x
    simp [ht, Finset.sum_apply]
  have h_loc_934 : prime_family_estimate ω S n (fun P (x : Fin A × Fin A) => s x.2 P x.1) :=
    ⟨fun P hP => ⟨fun x => hst x.2 P hP x.1, fun x m μ => (hle x.2 P x.1 m μ).trans hS1⟩, hcard, h_le_6114⟩
  have h_loc_9611 : ∀ a, w.BaseChangeCompatibility ω S n (t a) (fun x : Fin A × Fin A => q x.2 x.1) (B a) (e a) := by
    intro a X hX
    have h1 := h a (fun α => X (α, a)) (uniformization_column hX a)
    have hsa : prime_family_estimate ω S n (s a) :=
      ⟨fun P hP => ⟨hst a P hP, fun α m μ => (hle a P α m μ).trans hS1⟩, by simpa using h_le_13, h_le_6114⟩
    have h2 := h1.transfer_prime_estimate hsa (fun y : {x : Fin A × Fin A // x.2 ≠ a} => exists_uniform_adjoint_residual_bound (X y.1))
    have lie_weight_generator : prime_family_estimate ω S n (fun P => Sum.elim (s a P) (0 : {x : Fin A × Fin A // x.2 ≠ a} → ℕ → ℝ → ℝ≥0)) := by
      refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, h_le_6114⟩
      · rintro (α | y)
        · exact hst a P hP α
        · exact house_zero_2
      · rintro (α | y) m μ
        · exact (hle a P α m μ).trans hS1
        · simpa using hS0
      · rw [Fintype.card_congr (split_column_equiv A a)]
        exact hcard
    have h3 := h2.exists_integral_reindexing lie_weight_generator (split_column_equiv A a)
    have e1 : t a = fun P => Sum.elim (s a P) (0 : {x : Fin A × Fin A // x.2 ≠ a} → ℕ → ℝ → ℝ≥0) ∘
        (split_column_equiv A a).symm := by
      funext P x
      by_cases hx : x.2 = a
      · obtain ⟨α, b⟩ := x
        simp only at hx
        subst hx
        simp [ht, split_column_equiv]
      · simp [ht, split_column_equiv, hx]
    have e2 : (fun x : Fin A × Fin A => exists_uniform_adjoint_residual_bound (X x)) = Sum.elim (fun α => exists_uniform_adjoint_residual_bound (X (α, a)))
        (fun y : {x : Fin A × Fin A // x.2 ≠ a} => exists_uniform_adjoint_residual_bound (X y.1)) ∘ (split_column_equiv A a).symm := by
      funext x
      by_cases hx : x.2 = a
      · obtain ⟨α, b⟩ := x
        simp only at hx
        subst hx
        simp [split_column_equiv]
      · simp [split_column_equiv, hx]
    rw [e1, e2]
    exact h3
  have hS := FlatUltrafilterModel.BaseChangeCompatibility.pol_100 hreg Finset.univ (by simpa using h_le_13) (fun a _ => h_loc_18008 a) (by rw [hsum]; exact h_loc_934)
    h_loc_15316 (fun a _ => hB a) hBs (fun a _ => he a) (fun a _ => h_loc_9611 a)
  rw [hsum] at hS
  intro X hX
  exact (hS X hX).mono (by linarith) le_rfl

end com_125
