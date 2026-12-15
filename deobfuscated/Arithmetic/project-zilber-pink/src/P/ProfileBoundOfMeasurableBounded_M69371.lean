module
public import P.BoundedMultiplierOfCellBounds_M65344
public import P.EvalWeightedHomogeneousScale_M70872
public import P.EventuallyPlaneIntegralEstimate_M47195
public import P.ProfileSequenceBound_M29175
public import P.ScaleProfileNonneg_M29798

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem FlatUltrafilterModel.BaseChangeCompatibility.base_change_compatibility_transport {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hab : ∀ P ∈ ω.S, a P = b P) {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ} (h : w.BaseChangeCompatibility ω S n a q B e) :
    w.BaseChangeCompatibility ω S n b q B e := by
  intro X hX
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h X hX
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

theorem FlatUltrafilterModel.BaseChangeCompatibility.mono' {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.BaseChangeCompatibility ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') :
    w.BaseChangeCompatibility ω S n a q B' e' := fun X hX => (h X hX).mono hB he

theorem profile_sequence_sub_const (g : ℝ → ℝ≥0) (θ : ℝ≥0) :
    (fun i μ => profile_sequence g i μ - θ) = profile_sequence fun μ => g μ - θ := by
  funext i μ
  by_cases h : i = 0 <;> simp [profile_sequence, h]

theorem smul_profile_sequence (c : ℝ≥0) (g : ℝ → ℝ≥0) : c • profile_sequence g = profile_sequence (c • g) := by
  funext i μ
  by_cases h : i = 0 <;> simp [profile_sequence, h]

theorem inv_mul_scaled_profile {η : ℝ} (hη : 0 < η) (x : ℝ) :
    (1 / η).toNNReal * (η * scale_profile_1 η x).toNNReal = (scale_profile_1 η x).toNNReal := by
  rw [← Real.toNNReal_mul (by positivity)]
  congr 1
  field_simp

private theorem profile_bound_of_measurable_bounded {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} (hS : 1 ≤ S) (exh_100 : ∀ P ∈ ω.S, Real.log P ≤ S)
    {g : Nat.Primes → ℝ → ℝ≥0} (hgm : ∀ P ∈ ω.S, Measurable (g P)) (hgb : ∀ P ∈ ω.S, ∀ μ, (g P μ : ℝ) ≤ S) :
    prime_family_estimate ω S 1 (fun P (_ : Unit) => profile_sequence (g P)) := by
  refine ⟨fun P hP => ⟨fun _ => profile_sequence_bound (hgm P hP) ⟨S.toNNReal, fun μ => ?_⟩, fun _ m μ => ?_⟩,
    ?_, fun P hP => ?_⟩
  · exact (Real.le_toNNReal_iff_coe_le (by linarith)).2 (hgb P hP μ)
  · show ((profile_sequence (g P) m μ : ℝ≥0) : ℝ) ≤ S
    by_cases h : m = 0
    · simp only [profile_sequence, h, if_true]
      exact hgb P hP μ
    · simp only [profile_sequence, h, if_false, Pi.zero_apply, NNReal.coe_zero]
      linarith
  · simp only [Fintype.card_unit, Nat.cast_one]
    exact hS
  · simpa using exh_100 P hP

theorem FlatUltrafilterModel.galois_modulus_comparison {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S G η l : ℝ} (hreg : UltrafilterScale ω S G) (hη : 0 < η)
    (h_le_7212 : η ≤ 1 / 5) (h_mem_2507 : 1 / η ≤ S) (exh_100 : ∀ P ∈ ω.S, Real.log P ≤ S) {q q₁ : ℕ} [NeZero q] [NeZero q₁] (hq : EncodingSizeBounds ω S 1 (fun _ : Unit => q))
    (hq₁ : EncodingSizeBounds ω S 1 (fun _ : Unit => q₁)) (hlo_172 : (q : ℝ) * S ^ 20 ≤ q₁) {f : Nat.Primes → ℝ → ℝ≥0}
    (hfm : ∀ P, Measurable (f P)) (hfb : ∀ P μ, (f P μ : ℝ) ≤ 3)
    (hf : ∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * scale_profile_1 η (μ / l)).toNNReal)
    {B e : ℝ} (hB : B ≤ G) (hB' : B + 2 * S ^ 30 ≤ G) (he : e ≤ 1) (lie_bracket_eq_zero_of_ne : e + 2 / S ≤ 1)
    (hce : (1 / η) * (e + 2 / S) ≤ 1)
    (h : w.BaseChangeCompatibility ω S 1 (fun P (_ : Unit) => profile_sequence (f P)) (fun _ => q₁) B e) :
    w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => (scale_profile_1 η (μ / l)).toNNReal)
      (fun _ => q) ((1 / η) * (B + 2 * S ^ 30)) ((1 / η) * (e + 2 / S) + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1
  set θ : ℝ≥0 := (2 - η / 2).toNNReal with hθ
  have h_mem_1539 : (θ : ℝ) ≤ S := by
    rw [hθ, Real.coe_toNNReal _ (by linarith)]
    linarith
  have hst : prime_family_estimate ω S 1 (fun P (_ : Unit) => profile_sequence (f P)) :=
    profile_bound_of_measurable_bounded (by linarith) exh_100 (fun P _ => hfm P) (fun P _ μ => (hfb P μ).trans (by linarith))
  have hσ : 2 * (Fintype.card Unit : ℝ) ≤ S := by simp; linarith
  have h1 := h.mat_100 hreg hst hσ hq₁ hq (fun _ => hlo_172) h_mem_1539 hB he
  have extended_function_family : (fun (P : Nat.Primes) (α : Unit) (i : ℕ) (μ : ℝ) => profile_sequence (f P) i μ - θ) =
      fun P (_ : Unit) => profile_sequence fun μ => f P μ - θ := by
    funext P α
    exact profile_sequence_sub_const (f P) θ
  rw [extended_function_family] at h1
  have hgt : ∀ P ∈ ω.S, ∀ μ, ((f P μ - θ : ℝ≥0) : ℝ) ≤ η / 2 := by
    intro P hP μ
    rw [hf P hP μ, Real.coe_toNNReal _ (mul_nonneg hη.le (scale_profile_nonneg hη _))]
    have := scale_profile_le_half hη (μ / l)
    nlinarith
  have hst' : prime_family_estimate ω S 1 (fun P (_ : Unit) => profile_sequence fun μ => f P μ - θ) :=
    profile_bound_of_measurable_bounded (by linarith) exh_100 (fun P _ => (hfm P).sub measurable_const)
      (fun P hP μ => (hgt P hP μ).trans (by linarith))
  set c : ℝ≥0 := (1 / η).toNNReal with hc
  have h_ne_zero_737 : (c : ℝ) = 1 / η := by rw [hc, Real.coe_toNNReal _ (by positivity)]
  have h_mem_621 : (c : ℝ) ≤ S := by rw [h_ne_zero_737]; exact h_mem_2507
  have eval2_smul_of_is_homogeneous : (c • fun (P : Nat.Primes) (_ : Unit) => profile_sequence fun μ => f P μ - θ) =
      fun P (_ : Unit) => profile_sequence (c • fun μ => f P μ - θ) := by
    funext P α
    simp only [Pi.smul_apply]
    exact smul_profile_sequence c _
  have h_loc_154 : prime_family_estimate ω S 1 (c • fun (P : Nat.Primes) (_ : Unit) => profile_sequence fun μ => f P μ - θ) := by
    rw [eval2_smul_of_is_homogeneous]
    refine profile_bound_of_measurable_bounded (by linarith) exh_100 (fun P _ => ((hfm P).sub measurable_const).const_smul c) ?_
    intro P hP μ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    rw [h_ne_zero_737]
    have := hgt P hP μ
    have h0 : (0 : ℝ) ≤ ((f P μ - θ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    calc 1 / η * ((f P μ - θ : ℝ≥0) : ℝ) ≤ 1 / η * (η / 2) := by gcongr
      _ = 1 / 2 := by field_simp
      _ ≤ S := by linarith
  have h2 := h1.smul hreg hst' h_mem_621 h_loc_154 hq hB' lie_bracket_eq_zero_of_ne (by rw [h_ne_zero_737]; exact hce)
  rw [h_ne_zero_737] at h2
  refine FlatUltrafilterModel.BaseChangeCompatibility.base_change_compatibility_transport (fun P hP => ?_) h2
  funext α
  simp only [Pi.smul_apply]
  rw [smul_profile_sequence]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hf P hP μ, hc]
  exact inv_mul_scaled_profile hη _

end com_125
