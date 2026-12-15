module
public import P.EventuallyNormSubFderivLeSecondVariabl_M23836
public import P.PreservedUnderNonnegShift_M89056
public import P.ExistsIterateCloseToConstant_M47972
public import P.ModularEstimateOfDomination_M58996

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable (w : FlatUltrafilterModel)

theorem FlatUltrafilterModel.uniformization_error_bound (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a)
    (harnack_imaginary_part : ∀ m μ, a m μ ≤ 1) {E E' : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) (hle_121 : siegel_uniformization_1 E') {τ₀ T : ℝ}
    (hτ : thi_100 (fun ω => E ω ≠ E' ω) ≤ τ₀) (h_loc_6163 : τ₀ ≤ 1 / 2) (hT : n * Real.log P ≤ T) :
    dist (w.con_100 P n a E) (w.con_100 P n a E') ≤ 4 * exists_uniform_approximation_exponent τ₀ T := by
  unfold FlatUltrafilterModel.con_100
  split_ifs with h7
  · rw [(w.core P).coordinate_map_isometry.dist_eq]
    have hm := Cone.filtration_increment_dist_le (w.sys P h7) ha (ϱ := 1) (fun μ _ => harnack_imaginary_part 0 μ) hE hle_121
    have h_loc_20694 : Loc fun ω => E ω - E' ω := by
      obtain ⟨I, hI⟩ := hE.1
      obtain ⟨I', hI'⟩ := hle_121.1
      refine ⟨I ∪ I', fun x y hxy => ?_⟩
      have h1 := hI fun i hi => hxy i (by simp [hi])
      have h2 := hI' fun i hi => hxy i (by simp [hi])
      show E x - E' x = E y - E' y
      rw [h1, h2]
    have hpr : (thi_100 fun ω => E ω - E' ω ≠ 0) = thi_100 fun ω => E ω ≠ E' ω := by
      congr 1
      funext ω
      exact propext sub_ne_zero
    have hF := entropy_le_bin_entropy_add_mul_log h_loc_20694 (0 : ZMod ((P : ℕ) ^ n))
    rw [hpr, ZMod.card, Nat.cast_pow, Real.log_pow] at hF
    have uniformizer_ne_zero_1 : 0 ≤ thi_100 fun ω => E ω ≠ E' ω := measureReal_nonneg
    have hb : Real.binEntropy (thi_100 fun ω => E ω ≠ E' ω) ≤ Real.binEntropy τ₀ :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨uniformizer_ne_zero_1, by linarith⟩ ⟨uniformizer_ne_zero_1.trans hτ, by linarith⟩ hτ
    have exh_100 : 0 ≤ (n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    have hmul : (thi_100 fun ω => E ω ≠ E' ω) * (n * Real.log P) ≤ τ₀ * T :=
      mul_le_mul hτ hT exh_100 (uniformizer_ne_zero_1.trans hτ)
    calc dist (sum_filtration_increments (w.sys P h7) n a E) (sum_filtration_increments (w.sys P h7) n a E')
        ≤ 4 * ((1 : ℝ≥0) : ℝ) * √(H fun ω => E ω - E' ω) := hm
      _ ≤ 4 * exists_uniform_approximation_exponent τ₀ T := by
        rw [NNReal.coe_one, mul_one, exists_uniform_approximation_exponent]
        gcongr
        linarith
  · rw [dist_self]
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem FlatUltrafilterModel.IndexedClassPresentation.indexed_presentation_estimate {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (harnack_imaginary_part : ∀ m μ, a m μ ≤ 1)
    {q : ℕ} [NeZero q] {X : characteristic_locus → ZMod q} {x : w.A.M.F} {e τ τ' ε T : ℝ} (h : w.IndexedClassPresentation ω n a X x e τ ε)
    (hex : ∀ P ∈ ω.S, ∃ E : characteristic_locus → ZMod ((P : ℕ) ^ n), modular_event_bound τ E (exists_uniform_adjoint_residual_bound X))
    (hT : ∀ P ∈ ω.S, n * Real.log P ≤ T) (hτ : τ + τ' ≤ 1 / 2) :
    w.IndexedClassPresentation ω n a X x (e + 4 * exists_uniform_approximation_exponent (τ + τ') T) τ' ε := by
  unfold FlatUltrafilterModel.IndexedClassPresentation at h ⊢
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω h le_rfl fun P hP hQ E' hle_121 => ?_
  obtain ⟨E, hE⟩ := hex P hP
  have hd := w.uniformization_error_bound P ha harnack_imaginary_part hE.eventually_norm_sub_fderiv_le_second_variable hle_121.eventually_norm_sub_fderiv_le_second_variable (hE.approximation_disagreement_bound hle_121) hτ (hT P hP)
  calc dist (w.A.map_105 P x) (w.con_100 P n a E')
      ≤ dist (w.A.map_105 P x) (w.con_100 P n a E) + dist (w.con_100 P n a E) (w.con_100 P n a E') := dist_triangle _ _ _
    _ ≤ e + 4 * exists_uniform_approximation_exponent (τ + τ') T := add_le_add (hQ E hE) hd

end com_125
