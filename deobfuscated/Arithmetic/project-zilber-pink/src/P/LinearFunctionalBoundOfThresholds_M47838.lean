module
public import P.LocalComponentLifting_M51577
public import P.PrimeFamilyEstimate_M49943

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

def linear_functional_bound_of_thresholds (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : ℝ≥0 := min t (x - j * t)

theorem threshold_double_even (θ : ℝ≥0) (j : ℕ) (x : ℝ≥0) : min (linear_functional_bound_of_thresholds (2 * θ) j x) θ = linear_functional_bound_of_thresholds θ (2 * j) x := by
  unfold linear_functional_bound_of_thresholds
  apply NNReal.eq
  have := θ.2
  have := x.2
  simp only [NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat, Nat.cast_mul,
    Nat.cast_ofNat]
  simp only [min_def, max_def]
  split_ifs <;> nlinarith

theorem threshold_double_odd (θ : ℝ≥0) (j : ℕ) (x : ℝ≥0) : linear_functional_bound_of_thresholds (2 * θ) j x - θ = linear_functional_bound_of_thresholds θ (2 * j + 1) x := by
  unfold linear_functional_bound_of_thresholds
  apply NNReal.eq
  have := θ.2
  have := x.2
  simp only [NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one]
  simp only [min_def, max_def]
  split_ifs <;> nlinarith

theorem threshold_functional_eq_min {Θ : ℝ} (hΘ : 0 < Θ) (h β : ℕ) (x : ℝ≥0) :
    ((2 : ℝ) ^ h / Θ).toNNReal * linear_functional_bound_of_thresholds (Θ.toNNReal / 2 ^ h) β x =
      min 1 (Real.toNNReal ((2 : ℝ) ^ h * x / Θ - β)) := by
  unfold linear_functional_bound_of_thresholds
  apply NNReal.eq
  simp only [NNReal.coe_mul, NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast, NNReal.coe_one, Real.coe_toNNReal']
  have h2 : (0 : ℝ) < 2 ^ h := by positivity
  rw [max_eq_left hΘ.le, max_eq_left (by positivity : (0 : ℝ) ≤ 2 ^ h / Θ),
    mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ h / Θ),
    mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ h / Θ)]
  congr 1
  · field_simp
  · congr 1
    · field_simp
    · simp

theorem normalized_intersection_le_map (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : linear_functional_bound_of_thresholds t j x ≤ t := min_le_left _ _

theorem step_valuation_difference_mono (t : ℝ≥0) (j : ℕ) : Monotone (linear_functional_bound_of_thresholds t j) := fun _ _ hxy =>
  min_le_min le_rfl (tsub_le_tsub_right hxy _)

theorem threshold_function_zero (t : ℝ≥0) (j : ℕ) : linear_functional_bound_of_thresholds t j 0 = 0 := by simp [linear_functional_bound_of_thresholds]

theorem measurable_threshold_function (t : ℝ≥0) (j : ℕ) : Measurable (linear_functional_bound_of_thresholds t j) := by
  unfold linear_functional_bound_of_thresholds
  exact (measurable_const.min ((continuous_id.sub continuous_const).measurable))

theorem nonnegative_function_family_bound.comp {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) {g : ℝ≥0 → ℝ≥0} (hg : Monotone g)
    (hgm : Measurable g) (hg0 : g 0 = 0) : nonnegative_function_family_bound n fun m μ => g (a m μ) := by
  obtain ⟨hm, ⟨B, hB⟩, h_mem_1416, hz⟩ := ha
  refine ⟨fun m => hgm.comp (hm m), ⟨g B, fun m μ => hg (hB m μ)⟩, fun m μ => hg (h_mem_1416 m μ), fun m hm' => ?_⟩
  funext μ
  simp [hz m hm', hg0]

theorem nonnegative_function_family_bound.nonnegative_bound_min {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (θ : ℝ≥0) :
    nonnegative_function_family_bound n fun m μ => min (a m μ) θ :=
  ha.comp (g := fun x => min x θ) (fun _ _ h => min_le_min h le_rfl) (measurable_id.min measurable_const)
    (by simp)

theorem nonnegative_function_family_bound.expansion_sub_const {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (θ : ℝ≥0) :
    nonnegative_function_family_bound n fun m μ => a m μ - θ :=
  ha.comp (g := fun x => x - θ) (fun _ _ h => tsub_le_tsub_right h _)
    ((continuous_id.sub continuous_const).measurable) (by simp)

theorem nonnegative_function_family_bound.linear_functional_bound_of_thresholds {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (t : ℝ≥0) (j : ℕ) :
    nonnegative_function_family_bound n fun m μ => linear_functional_bound_of_thresholds t j (a m μ) :=
  ha.comp (step_valuation_difference_mono t j) (measurable_threshold_function t j) (threshold_function_zero t j)

theorem nonnegative_function_family_bound.expansion_const_mul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (c : ℝ≥0) :
    nonnegative_function_family_bound n fun m μ => c * a m μ :=
  ha.comp (g := fun x => c * x) (fun _ _ h => by dsimp only; gcongr) (measurable_const.mul measurable_id)
    (by simp)

section IndexedClassPresentation
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem FlatUltrafilterModel.BaseChangeCompatibility.base_change_compatibility_congr {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ} (h : w.BaseChangeCompatibility ω S n a q B e) (hab : ∀ P ∈ ω.S, a P = b P) :
    w.BaseChangeCompatibility ω S n b q B e := by
  intro X hX
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, hfe, hf⟩ := h X hX
  refine ⟨y, f, hy, eq_zero_of_rat_mul_integral, hfe, fun P hP E hE => ?_⟩
  rw [← hab P hP]
  exact hf P hP E hE

theorem FlatUltrafilterModel.BaseChangeCompatibility.mono {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.BaseChangeCompatibility ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') :
    w.BaseChangeCompatibility ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, eq_zero_of_rat_mul_integral, hfe.trans he, hf⟩

theorem FlatUltrafilterModel.BaseChangeCompatibility.base_change_compatibility {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ} (h : w.BaseChangeCompatibility ω S n a q B e) (hq : q = q') :
    w.BaseChangeCompatibility ω S n a q' B e := by
  subst hq
  exact h

end IndexedClassPresentation

end com_125
