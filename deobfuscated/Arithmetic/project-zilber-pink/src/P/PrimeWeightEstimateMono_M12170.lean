module
public import P.NumberFieldCoordinateConditions_M90321
public import P.AuxiliaryParametersSucc_M57924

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

private theorem prime_weight_zero (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) {S : ℝ} (hS : 0 ≤ S) (n : ℕ) (V : Fin 2 → characteristic_locus → 𝓞 L) :
    w.prime_weight_estimate_1 ω S n 0 V 0 0 := by
  refine ⟨0, fun _ => 0, (Ext.IsRat.exists_bounded_local_ideal_expansion).mono (pow_nonneg hS 3) le_rfl, fun _ => le_rfl, by simp, ?_⟩
  intro P hP E hE
  have h7 : 7 ≤ (P : ℕ) := ω.seven_le_mem P hP
  have hz : w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ((0 : Nat.Primes → Fin 2 → ℕ → ℝ → ℝ≥0) P) E = 0 := w.exists_derivation_over_algebraic_extension.cone_bound_zero P h7 hE.1
  rw [hz]
  change isi_100 (w.dist_le_of_rare_residue_error P 0) ≤ 0
  unfold FlatUltrafilterModel.dist_le_of_rare_residue_error
  split_ifs
  · rw [(MaskedCoefficientBounds.residue_map_preserves_invariants _ _ 0).2, prime_local_map_zero]
  · rw [prime_local_map_zero]

private theorem prime_weight_estimate_mono {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a : Nat.Primes → Fin 2 → ℕ → ℝ → ℝ≥0}
    {V : Fin 2 → characteristic_locus → 𝓞 L} {B B' e e' : ℝ} (h : w.prime_weight_estimate_1 ω S n a V B e) (hB : B ≤ B') (he : e ≤ e') :
    w.prime_weight_estimate_1 ω S n a V B' e' := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  exact ⟨y, f, hy.mono le_rfl hB, hf, hs.trans he, hd⟩

theorem FlatUltrafilterModel.measurable_weight_cutoff_bound (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ}
    {V : Fin 2 → characteristic_locus → 𝓞 L} {γ : ℝ → ℝ} (h_le_3720 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he₀ : 0 ≤ e)
    (he : e ≤ 1) {N i₀ : ℕ} (hi₀ : i₀ + 1 ≤ n) (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, exists_uniform_auxiliary_parameters γ e r i μ = 0)
    (hN : 4 * (N : ℝ) + 2 ≤ S) {h : ℝ} (hh : 0 ≤ h) (hG : N * (h + S ^ 30) ≤ G) (hswap : w.admissible_observable_pair ω S G n V)
    (exists_square_parameter_configuration : ∀ r < N, ∀ B e', 0 ≤ B → B ≤ G → e' ≤ 4 * r / S →
      w.prime_weight_estimate_1 ω S n (fun _ => ![exists_uniform_auxiliary_parameters γ e r, exists_uniform_auxiliary_parameters γ e r]) V B e' →
        w.prime_weight_estimate_1 ω S n (fun _ => ![function_adjusted_bound γ e (exists_uniform_auxiliary_parameters γ e r), adjusted_scale_bound e (exists_uniform_auxiliary_parameters γ e r)]) V (B + h) (e' + 2 / S)) :
    w.prime_weight_estimate_1 ω S n (fun _ => ![exists_uniform_auxiliary_parameters γ e N, exists_uniform_auxiliary_parameters γ e N]) V (N * (h + S ^ 30)) (4 * N / S) := by
  have hS : (0 : ℝ) < S := by linarith [hreg.1.1]
  have hT : 0 ≤ h + S ^ 30 := add_nonneg hh (pow_nonneg hS.le 30)
  have key : ∀ r, r ≤ N →
      w.prime_weight_estimate_1 ω S n (fun _ => ![exists_uniform_auxiliary_parameters γ e r, exists_uniform_auxiliary_parameters γ e r]) V (r * (h + S ^ 30)) (4 * r / S) := by
    intro r
    induction r with
    | zero =>
      intro _
      have h0 : (fun _ : Nat.Primes => ![exists_uniform_auxiliary_parameters γ e 0, exists_uniform_auxiliary_parameters γ e 0]) = 0 := by
        rw [auxiliary_parameter_zero]
        funext P k
        fin_cases k <;> rfl
      rw [h0]
      exact prime_weight_estimate_mono (prime_weight_zero w ω hS.le n V) (by simp) (by simp)
    | succ r ih =>
      intro hr
      have hrN : r < N := by omega
      have hr1 : (r : ℝ) + 1 ≤ N := by exact_mod_cast hrN
      have hB0 : 0 ≤ (r : ℝ) * (h + S ^ 30) := mul_nonneg (Nat.cast_nonneg r) hT
      have hBN : (r : ℝ) * (h + S ^ 30) + h + S ^ 30 ≤ N * (h + S ^ 30) := by
        have := mul_le_mul_of_nonneg_right hr1 hT
        linarith
      have h_loc_23704 : 0 ≤ S ^ 30 := pow_nonneg hS.le 30
      have h1 := ih (by omega)
      have h2 := exists_square_parameter_configuration r hrN _ _ hB0 (by linarith) le_rfl h1
      have hzr := hz r hrN
      have noe_100 : ∀ i μ, ((function_adjusted_bound γ e (exists_uniform_auxiliary_parameters γ e r) i μ : ℝ≥0) : ℝ) ≤ S := by
        intro i μ
        rw [adjusted_parameter_bound]
        refine (RealMeasure_1.adjusted_bound_le (fun j => RealMeasure_1.auxiliary_parameter_le_quarter_1 (hγ μ) he₀ r j) (hγ μ) he₀ (by positivity) i).trans ?_
        linarith
      have he1 : 4 * (r : ℝ) / S + 2 / S ≤ 1 := by
        rw [← add_div, div_le_one hS]
        linarith
      have h3 := hswap _ _ _ _ (adjusted_function_nonnegative h_le_3720 hγ he₀ hi₀ hzr) (adjusted_scale_nonnegative h_le_3720 hγ he₀ hi₀ hzr) noe_100
        (adjusted_scale_le_function he₀ r) (by linarith) he1 h2
      rw [auxiliary_parameters_succ_eq_average] at h3
      exact prime_weight_estimate_mono h3 (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
  exact key N le_rfl

theorem FlatUltrafilterModel.bounded_weight_index_estimate (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ}
    {V : Fin 2 → characteristic_locus → 𝓞 L} {γ : ℝ → ℝ} (h_le_3720 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he₀ : 0 ≤ e)
    (he : e ≤ 1) {N i₀ : ℕ} (hi₀ : i₀ + 1 ≤ n) (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, exists_uniform_auxiliary_parameters γ e r i μ = 0)
    (hN : 4 * (N : ℝ) + 2 ≤ S) {h : ℝ} (hh : 0 ≤ h) (hG : N * (h + S ^ 30) ≤ G) (hswap : w.admissible_observable_pair ω S G n V)
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (h_loc_9104 : w.parameter_pair_condition_1 ω S G n V β q)
    (exists_square_parameter_configuration : ∀ r < N, ∀ B e', 0 ≤ B → B ≤ G → e' ≤ 4 * r / S →
      w.prime_weight_estimate_1 ω S n (fun _ => ![exists_uniform_auxiliary_parameters γ e r, exists_uniform_auxiliary_parameters γ e r]) V B e' →
        w.prime_weight_estimate_1 ω S n (fun _ => ![function_adjusted_bound γ e (exists_uniform_auxiliary_parameters γ e r), adjusted_scale_bound e (exists_uniform_auxiliary_parameters γ e r)]) V (B + h) (e' + 2 / S)) :
    w.BaseChangeCompatibility ω S n (fun _ (_ : Unit) => exists_uniform_auxiliary_parameters γ e N) β (fun _ : Unit => q) (N * (h + S ^ 30) + S ^ 30)
      ((4 * N + 1) / S) := by
  have hS : (0 : ℝ) < S := by linarith [hreg.1.1]
  have hA := w.measurable_weight_cutoff_bound hreg h_le_3720 hγ he₀ he hi₀ hz hN hh hG hswap exists_square_parameter_configuration
  have hst : nonnegative_function_family_bound n (exists_uniform_auxiliary_parameters γ e N) := auxiliary_parameters_nonnegative h_le_3720 hγ he₀ hi₀ (auxiliary_parameters_tail_zero he₀ hz)
  have noe_100 : ∀ i μ, ((exists_uniform_auxiliary_parameters γ e N i μ : ℝ≥0) : ℝ) ≤ S := by
    intro i μ
    rw [coe_auxiliary_weight]
    have := RealMeasure_1.auxiliary_parameter_le_quarter_1 (hγ μ) he₀ N i
    linarith
  have he1 : 4 * (N : ℝ) / S ≤ 1 := by
    rw [div_le_one hS]
    linarith
  have hx := h_loc_9104 _ _ _ _ hst hst noe_100 le_rfl hG he1 hA
  rw [add_div]
  exact hx

end com_125.Field.Quantitative_1
