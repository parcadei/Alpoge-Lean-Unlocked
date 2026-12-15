module
public import P.NonnegativeFamilyBoundZero_M75994
public import P.BoundedMultiplierOfCellBounds_M46026
public import P.EvalWeightedHomogeneousScale_M55214
public import P.DistLeOfRareResidueError_M62434
public import P.ExistsDerivationOverAlgebraicExtension_M42796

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

private def singleton_sum_compl_equiv {σ : Type} [DecidableEq σ] (α : σ) : Unit ⊕ {γ : σ // γ ≠ α} ≃ σ where
  toFun := Sum.elim (fun _ => α) Subtype.val
  invFun γ := if h : γ = α then Sum.inl () else Sum.inr ⟨γ, h⟩
  left_inv y := by
    rcases y with u | ⟨γ, hγ⟩
    · simp
    · simp [hγ]
  right_inv γ := by
    by_cases h : γ = α
    · subst h
      simp
    · simp [h]

private theorem uniformization_single_coordinate {D : Type} [Fintype D] [DecidableEq D] {σ : Type} [Fintype σ] [DecidableEq σ]
    {Q : σ → ℕ} [∀ γ, NeZero (Q γ)] {X : (γ : σ) → characteristic_locus → mem_of_coordinate_extension D (Q γ)} (hX : siegel_uniformization_1 fun o γ => X γ o) (α : σ) :
    siegel_uniformization_1 fun o (_ : Unit) => X α o := by
  let f : ((γ : σ) → mem_of_coordinate_extension D (Q γ)) →+ (Unit → mem_of_coordinate_extension D (Q α)) :=
    { toFun := fun g _ => g α, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro c
    refine ⟨Function.update (0 : (γ : σ) → mem_of_coordinate_extension D (Q γ)) α (c ()), ?_⟩
    funext u
    simp [f]
  exact siegel_uniformization_1.comp hX (prime_condition_of_surjective f hf)

theorem FlatUltrafilterModel.BaseChangeCompatibility.prime_family_scale_bound {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ S) {s : σ → Nat.Primes → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : σ → ℝ} (hB : ∀ α, B α ≤ G) (hBs : ∑ α, B α ≤ G)
    (he : ∀ α, e α ≤ 1) (hst : ∀ α, ∀ P ∈ ω.S, nonnegative_function_family_bound n (s α P)) (hle : ∀ α P m μ, (s α P m μ : ℝ) ≤ 1)
    (h_loc_15316 : w.EncodingSizeBounds ω S n q) (h : ∀ α, w.BaseChangeCompatibility ω S n (fun P (_ : Unit) => s α P) β (fun _ => q α) (B α) (e α)) :
    w.BaseChangeCompatibility ω S n (fun P α => s α P) β q (∑ α, B α + S ^ 31) (∑ α, e α + 1 / S) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hS0 : (0 : ℝ) ≤ S := by linarith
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
    obtain ⟨exh_100, hq⟩ := FlatUltrafilterModel.EncodingSizeBounds.exists_derivation_over_algebraic_extension w h_loc_15316 α₀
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
    fun α P γ => if γ = α then s α P else 0 with ht
  have h_loc_18008 : ∀ α, prime_family_estimate ω S n (t α) := by
    intro α
    refine ⟨fun P hP => ⟨fun γ => ?_, fun γ m μ => ?_⟩, hσ, h_le_6114⟩
    · by_cases hγ : γ = α
      · simp only [ht, hγ, if_true]
        exact hst α P hP
      · simp only [ht, hγ, if_false]
        exact house_zero_2
    · by_cases hγ : γ = α
      · simp only [ht, hγ, if_true]
        exact (hle α P m μ).trans hS1
      · simp only [ht, hγ, if_false, Pi.zero_apply, NNReal.coe_zero]
        exact hS0
  have hsum : ∑ α, t α = fun P (γ : σ) => s γ P := by
    funext P γ
    simp [ht, Finset.sum_apply]
  have h_loc_934 : prime_family_estimate ω S n (fun P (α : σ) => s α P) :=
    ⟨fun P hP => ⟨fun α => hst α P hP, fun α m μ => (hle α P m μ).trans hS1⟩, hσ, h_le_6114⟩
  have h_loc_9611 : ∀ α, w.BaseChangeCompatibility ω S n (t α) β q (B α) (e α) := by
    intro α X hX
    have h1 := h α (fun _ => X α) (uniformization_single_coordinate hX α)
    have hsa : prime_family_estimate ω S n (fun P (_ : Unit) => s α P) :=
      ⟨fun P hP => ⟨fun _ => hst α P hP, fun _ m μ => (hle α P m μ).trans hS1⟩, by simpa using hS1, h_le_6114⟩
    have h2 := h1.transfer_prime_estimate hsa (fun (y : {γ : σ // γ ≠ α}) o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X y.1 o))
    have lie_weight_generator : prime_family_estimate ω S n
        (fun P => Sum.elim (fun _ : Unit => s α P) (0 : {γ : σ // γ ≠ α} → ℕ → ℝ → ℝ≥0)) := by
      refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, h_le_6114⟩
      · rintro (u | y)
        · exact hst α P hP
        · exact house_zero_2
      · rintro (u | y) m μ
        · exact (hle α P m μ).trans hS1
        · simpa using hS0
      · rw [Fintype.card_congr (singleton_sum_compl_equiv α)]
        exact hσ
    have h3 := h2.exists_integral_reindexing lie_weight_generator (singleton_sum_compl_equiv α)
    have e1 : t α = fun P => Sum.elim (fun _ : Unit => s α P) (0 : {γ : σ // γ ≠ α} → ℕ → ℝ → ℝ≥0) ∘
        (singleton_sum_compl_equiv α).symm := by
      funext P γ
      by_cases hγ : γ = α
      · subst hγ
        simp [ht, singleton_sum_compl_equiv]
      · simp [ht, singleton_sum_compl_equiv, hγ]
    have e2 : (fun (γ : σ) o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X γ o)) = Sum.elim (fun (_ : Unit) o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X α o))
        (fun (y : {γ : σ // γ ≠ α}) o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X y.1 o)) ∘ (singleton_sum_compl_equiv α).symm := by
      funext γ
      by_cases hγ : γ = α
      · subst hγ
        simp [singleton_sum_compl_equiv]
      · simp [singleton_sum_compl_equiv, hγ]
    rw [e1, e2]
    exact h3
  have hS := FlatUltrafilterModel.BaseChangeCompatibility.pol_100 hreg Finset.univ (by simpa using hσ) (fun α _ => h_loc_18008 α) (by rw [hsum]; exact h_loc_934)
    h_loc_15316 (fun α _ => hB α) hBs (fun α _ => he α) (fun α _ => h_loc_9611 α)
  rw [hsum] at hS
  intro X hX
  exact (hS X hX).mono (by linarith [pow_le_pow_right₀ hS1 (show 30 ≤ 31 by norm_num)]) le_rfl

end com_125.Field.Quantitative_1
